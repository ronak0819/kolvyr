# Kolvyr Compiler Architecture

## Compiler Architecture Overview

Kolvyr v0.3.0 is a standalone, zero-external-crate Rust compiler targeting native C11 (GCC/AVX2/OpenMP/BLAS) and CUDA/cuBLAS (`.cu`):

| Stage | Module(s) (`src/`) | Responsibility |
|---|---|---|
| Lexing & Parsing | `lexer.rs`, `parser.rs`, `ast.rs`, `span.rs` | Tokenization, Pratt expression parser, interpolated strings, diagnostics |
| Modules & Generics | `loader.rs`, `mono.rs` | Recursive `import` resolution, cycle detection (`E0701`), compile-time monomorphization |
| Semantic Analysis | `sema.rs` | Type checking, effects (`needs`/`provide`, `pure`/`E0405`), move semantics (`E0301`), contracts |
| Formal Verification | `verify.rs`, `smt.rs` | WP VC generation, zero-dep symbolic/DBM/FM prover, SMT-LIB2 emitter & Z3 fallback (`E0801`–`E0804`) |
| SoA Optimizer | `soa_opt.rs` | Column liveness & hot-column pruning, branchless SIMD eligibility, adjacent sweep fusion |
| Codegen & Backend | `codegen.rs`, `cuda_gen.rs`, `toolchain.rs` | 64B-aligned SoA C11 + AVX2 + OpenMP + BLAS + RAII + verified elision, CUDA/cuBLAS `.cu` emitter |

Core design strengths:
- First-class `soa struct`, `Table<T>`, and auto-fused `sweep` / `sweep parallel` / `reduce`
- Compile-time formal verification (`kolvyr verify`) with exact counterexamples and `--verified-elide-checks`
- Algebraic effects (`needs` / `provide` / `service` / `layer`) and strict `pure` modifiers
- Recursive RAII destructors and strict move-on-assign without a GC
- Built-in deterministic `test "..."` blocks

---

## How Kolvyr's SoA + Auto-Fused SIMD Engine Works

### 1. Memory Layout: AoS vs. 64-Byte Aligned SoA

In a conventional language (Rust, C++, Go), `Vec<Particle>` stores records contiguously as **Array of Structures (AoS)**:

```
[ x y z vx vy vz mass charge id kind alive age r g b a ] [ x y z vx ... ]
  <-------------------- 128 bytes/row ------------------>
```

Updating just 4 fields (`x`, `vx`, `mass`, `alive`) still pulls **100% of every 128-byte record** across the memory bus into L1/L2 cache lines — wasting **75% of RAM bandwidth** on unused fields (`y`, `z`, `vy`, `vz`, `charge`, `id`, `kind`, `age`, `color_*`).

In Kolvyr, declaring `soa struct Particle` and storing it in `Table<Particle>` instructs the compiler to emit **separate, 64-byte aligned column buffers**:

```
x:     [ x0 | x1 | x2 | x3 | ... ]   (64-byte aligned, AVX2 ready)
vx:    [ vx0 | vx1 | vx2 | vx3 | ... ]
mass:  [ m0 | m1 | m2 | m3 | ... ]
alive: [ a0 | a1 | a2 | a3 | ... ]
... (cold columns stay completely untouched in DRAM — 0 cache lines fetched!)
```

### 2. Column-Liveness & Hot-Column Pruning (`src/soa_opt.rs`)

For every `sweep`, `FusedSweep`, and `SweepReduce`, `soa_opt.rs`:
1. Walks the AST of both the `where` predicate and the loop body to compute exact `read_cols` and `write_cols` sets.
2. Computes `hot_cols = read_cols ∪ write_cols` and `cold_cols = all_cols \ hot_cols`.
3. Reports exact per-row bandwidth savings in `kolvyr inspect`.
4. Hoists **only hot columns** into local `T* __restrict col_x = (T*)__builtin_assume_aligned(tbl.x, 64);` pointers outside the loop.

### 3. Adjacent Sweep Fusion (`src/soa_opt.rs`)

Consecutive `sweep` statements targeting the same `Table<T>` with identical parallel mode and compatible predicates are automatically fused into a single `Stmt::FusedSweep`:
- Eliminates redundant loop overhead and repeated DRAM reads/writes of intermediate columns.
- Unifies hot-column sets across stages so GCC can keep values in AVX2 registers (`ymm0`–`ymm15`).

### 4. Branchless Predication & AVX2 / OpenMP Emission (`src/codegen.rs`)

When a `sweep ... where pred { ... }` contains only pure columnar assignments, Kolvyr emits branchless predicated arithmetic:

```c
#pragma GCC ivdep
for (size_t _i = 0; _i < _n; _i++) {
    const int _mask = (pred);
    col_vx[_i] = _mask ? (col_vx[_i] + ...) : col_vx[_i];
    col_x[_i]  = _mask ? (col_x[_i] + col_vx[_i] * dt) : col_x[_i];
}
```

With `-O3 -march=native -ftree-vectorize -fno-trapping-math -ffp-contract=fast`, GCC 16 vectorizes these loops directly into **256-bit AVX2 SIMD instructions** (`vcmppd`, `vblendvpd`, `vfmadd*`). Adding the `parallel` keyword switches the pragma to `#pragma omp parallel for schedule(static)` (or `reduction(+:acc)` / `min` / `max` for reductions), statically linked with `libgomp` on Windows so compiled `.exe` binaries run standalone.

---

## Compiler Pass Pipeline

```
  source.kvr
      │
      ▼
  loader.rs ──► lexer.rs ──► parser.rs ──► mono.rs
                                              │
                                              ▼
                                           sema.rs
                                 (types, effects E0401/E0405,
                                  ownership move E0301,
                                  contracts E0501–E0506)
                                              │
                                              ▼
                                          soa_opt.rs
                               (column liveness & pruning,
                                branchless SIMD analysis,
                                adjacent sweep fusion)
                                              │
                          ┌───────────────────┼───────────────────┐
                          ▼                   ▼                   ▼
                    kolvyr inspect      verify.rs / smt.rs    cuda_gen.rs
                                      (symbolic + Z3 prover,   (.cu kernels,
                                       E0801–E0804, elision)    cublasDgemm)
                                              │
                                              ▼
                                         codegen.rs
                                      (C11 + 64B SoA +
                                       AVX2 + OpenMP + BLAS +
                                       recursive RAII)
                                              │
                                              ▼
                                        toolchain.rs
                                     (GCC 16 -O3 native,
                                      static libgomp)
                                              │
                                              ▼
                                      native .exe binary
```
