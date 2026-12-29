# Kolvyr Architecture & Comparison with Blood

## Why Kolvyr Exists

After cloning and inspecting [`anomalyco/blood`](../blood) (`proglang/blood`), we examined its self-hosted compiler pipeline (`compiler/`):

| Stage | Blood (`proglang/blood/compiler/`) | Kolvyr (`proglang/kolvyr/src/`) |
|---|---|---|
| Lexing & Parsing | `syntax/` (66 `.blood` files) | `lexer.rs`, `parser.rs`, `ast.rs`, `span.rs` |
| Name & Type Checking | `resolve/` (62 files), `check/` (269 files) | `sema.rs` (types, `needs`/`provide`, `requires`/`ensures`) |
| Ownership Checking | `own/` (143 files) | `sema.rs` (move tracking, `E0301` use-after-move) |
| IR & Verification | `cfg/` (55), `bir/` (28), `ir/` (39), `prove/` (44) | `soa_opt.rs` (column liveness, SIMD purity, sweep fusion) |
| Codegen & Backend | `codegen/` (35), `emit/` (171), `llvm/` (203), `link/` (76) | `codegen.rs` (64B-aligned SoA C11 + AVX2 + OpenMP), `toolchain.rs` |

A search across `blood/compiler/syntax/` confirmed Blood has **no** native `soa` columnar layout keyword, **no** compiler-managed hot-column liveness pruning, and **no** automatic adjacent loop/sweep fusion.

Blood excels at:
- Algebraic effects (`needs` / `provide` / `service` / `layer`)
- Ownership and move safety without a GC
- Runtime contracts (`requires` / `ensures`)
- Built-in deterministic `test "..."` blocks

Kolvyr keeps those strengths and adds a genuinely novel **data-oriented compiler backend** centered around `soa struct`, `Table<T>`, and `sweep` / `sweep parallel` / `reduce`.

---

## How Kolvyr's SoA + Auto-Fused SIMD Engine Works

### 1. Memory Layout: AoS vs. 64-Byte Aligned SoA

In a conventional language (Blood, Rust, C++), `Vec<Particle>` stores records contiguously as **Array of Structures (AoS)**:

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
  lexer.rs ──► parser.rs ──► ast.rs
                                │
                                ▼
                             sema.rs
                   (types, effects E0401,
                    ownership move E0301,
                    contracts E0501/E0502)
                                │
                                ▼
                            soa_opt.rs
                 (column liveness & pruning,
                  branchless SIMD analysis,
                  adjacent sweep fusion)
                                │
                    ┌───────────┴───────────┐
                    ▼                       ▼
              kolvyr inspect           codegen.rs
                                   (C11 + 64B SoA +
                                    AVX2 + OpenMP +
                                    RAII auto-free)
                                            │
                                            ▼
                                      toolchain.rs
                                   (GCC 16 -O3 native,
                                    static libgomp)
                                            │
                                            ▼
                                    native .exe binary
```
