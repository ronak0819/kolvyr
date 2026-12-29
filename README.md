# Kolvyr v0.3.0 (`.kvr`)

### **Write structs once. Prove them safe at compile time. Run them at AVX2, OpenMP & CUDA speed.**

**Kolvyr** is a standalone, native-compiled systems & data-oriented programming language built from scratch in Rust (zero external crate dependencies) and engineered around two compiler-level hooks:

> **1. First-Class Structure-of-Arrays (`soa struct`) Tables** + column-liveness-pruned, auto-fused, branchless AVX2 SIMD, OpenMP, BLAS & CUDA/cuBLAS pipelines.
>
> **2. Compile-Time Formal Verification (`kolvyr verify`)** with a built-in zero-dependency symbolic prover + Z3 SMT-LIB2 fallback that proves contracts, bounds, div-by-zero, and math domains — or emits exact counterexamples.

---

## What's New in v0.3.0 (Phase 1 — Formal Verification)

- **Multi-clause contracts:** multiple `requires { ... }` and `ensures { r => ... }` (or binderless `ensures { ... }`) clauses per function.
- **Loop invariants:** `invariant { ... }` clauses on `for`, `while`, and `sweep` loops (`E0506` if non-`bool`, `E0804` if not established or preserved).
- **`old(expr)` inside `ensures`:** snapshot entry-state values of `mut` parameters and struct fields (e.g., `ensures { _ => account.balance == old(account.balance) - amount }`).
- **`forall` table contracts:** `requires { forall p in tbl: p.mass > 0.0 }` proves zero division-by-zero and zero NaN inside AVX2/OpenMP/CUDA sweeps, with loop-`push` soundness tracking.
- **`pure` modifier:** enforces zero `needs`, zero `provide`, zero I/O / PRNG / clock / CLI side effects, and zero transitive calls to impure functions (`E0405`).
- **Dual-engine prover (`src/verify.rs` + `src/smt.rs`):**
  - Fast zero-dependency Rust symbolic prover (DNF splitting, equality substitution, Floyd-Warshall DBM, Fourier-Motzkin elimination, interval/sign analysis, and verified concrete counterexample search).
  - Full SMT-LIB2 (`QF_LIA` / `QF_LIRA` / `QF_NIRA`) emitter and Z3 (`z3 -smt2 -in`) fallback for nonlinear identities (`x*x - 2*x*y + y*y >= 0.0`).
- **Verification diagnostics:** `E0801` (postcondition disproved), `E0802` (call-site precondition not guaranteed), `E0803` (division/modulo by zero, bounds, `sqrt`/`log` domain, or critical integer overflow), `E0804` (loop invariant failure).
- **Verified check elision (`--verified-elide-checks`):** strips runtime contract and bounds checks for functions statically proved by `kolvyr verify`.

## What's New in v0.3.0 (Phase 2 — Zero-Trust Agent Sandboxing & Python FFI)

- **Capability policy sandboxing (`E0406`):** `--deny-effect <Service>` (repeatable, e.g. `--deny-effect Net --deny-effect FileSystem`) and `--require-pure` on `check`, `verify`, and `build` reject direct and transitive forbidden capabilities at compile time.
- **Unified agent repair JSON (`src/agent_json.rs`):** `--json` on `check`, `verify`, and `build` outputs `"ok"`, `"capabilities": { "pure", "needs", ... }`, `"counterexample"`, and tailored `"repair_hint"` strings for closed-loop AI self-repair.
- **Drop-in shared library & Python FFI (`src/ffi_gen.rs`):** `export fn` (validated FFI-safe ABI, `E0901`) with `kolvyr build <file.kvr> --shared --release --verified --emit-python`:
  - Proof-gated compilation (refuses to compile unless `kolvyr verify --strict` passes 100%).
  - Emits standalone `.dll` / `.so` (zero DLL PATH setup on Windows via static `libgcc`/`libgomp`/`libwinpthread`), `<name>.h` C ABI header, and zero-dependency `<name>_kolvyr.py` (`ctypes`) wrapper.

## v0.2.0 Highlights

1. **Recursive RAII destructors & strict move-on-assign:** structs containing `Vec`, `Table`, `Map`, `str`, `Result`, or nested owned structs automatically emit recursive `S_<Name>_free()` destructors (`E0301` on reuse after move; `.clone()` for explicit copies).
2. **Multi-file `import` module system:** `import "math_mod.kvr"` and `import "math_mod.kvr" as m`, with relative path resolution, missing-module errors (`E0702`), and cycle detection (`E0701`).
3. **User generics, `Map<K, V>`, closures, and `Result<T, E>` / `?`:**
   - Compile-time monomorphization (`src/mono.rs`) for generic structs & functions.
   - Open-addressing hash map `Map<K, V>` (`set`, `get`, `get_or`, `contains`, `remove`, `clear`, `len`).
   - Inline 64-byte capture closures `|x: i64| -> i64 { x + bonus }` and `|| expr` (zero heap allocation).
   - `Result<T, E>` (`.Ok(v)`, `.Err(e)`, `.is_ok()`, `.is_err()`, `.unwrap_or(d)`) and postfix `?` early-return propagation with RAII cleanup.
4. **Native BLAS & CUDA/cuBLAS Backend:**
   - CPU BLAS builtins: `blas_dot`, `blas_axpy`, `blas_gemv`, `blas_gemm` (64×64 cache-blocked AVX2+OpenMP), `blas_gemm_nt`, `blas_gemm_tn` (auto-dispatches to `cblas_dgemm` when OpenBLAS is installed).
   - Standalone CUDA/cuBLAS generator (`src/cuda_gen.rs`): `kolvyr emit-cuda <file.kvr> [-o out.cu]` emits `cublasDgemm` + `__global__` SoA kernels copying **only hot columns** over PCIe.

---

## Verified Benchmarks

Hardware: Windows 11 laptop, Intel Core Ultra 5 125H, GCC 16.1.0 (`-O3 -march=native -ftree-vectorize -fopenmp`, static `libgomp`), Z3 5.5.0 (64-bit).

### 1. AoS `Vec<T>` vs. Kolvyr SoA Columnar Sweeps (`2M particles × 16 fields × 25 steps`)

| Mode | Time | Throughput | Speedup | Bandwidth |
|---|---:|---:|---:|---|
| AoS `Vec<Particle>` (baseline) | 268.25 ms | 186.4 M elem/s | **1.00×** | 128 B/row |
| Kolvyr `soa` `sweep` (1T AVX2 fused) | 108.92 ms | 459.0 M elem/s | **2.46×** | **32 B/row (75.0% saved)** |
| Kolvyr `soa` `sweep parallel` (MT OpenMP + AVX2) | 65.54 ms | 762.9 M elem/s | **4.09×** | **32 B/row (75.0% saved)** |

### 2. Native BLAS `512×512` DGEMM ([`examples/blas_gemm_bench.kvr`](examples/blas_gemm_bench.kvr))
- **Elapsed:** `7.17 ms`
- **Throughput:** **`37.46 GFLOP/s`** (CPU tiled AVX2 + OpenMP)

### 3. Market Ticks ([`examples/financial_ticks.kvr`](examples/financial_ticks.kvr))
- **1M ticks:** **`5.31 ms` (`188.3 M ticks/sec`)**

### 4. Formal Verification ([`examples/verified_physics.kvr`](examples/verified_physics.kvr))
- **`kolvyr verify --strict`:** **18/18 obligations proved** (`withdraw`, `kinetic_term`, `speed_from_vel`, `integrate_particles`, `sum_prefix`, `main`) in **~2.3–4.4 ms**
- **Nonlinear SMT fallback (`x*x - 2*x*y + y*y >= 0.0`):** proved via live **Z3 5.5.0** (`109 ms`)
- **Test suite:** `cargo test` → **43 passed, 0 failed**

### 5. Verified Python 3.13 FFI Drop-In ([`examples/python_ffi_kernel.kvr`](examples/python_ffi_kernel.kvr) + [`examples/bench_python_ffi.py`](examples/bench_python_ffi.py))
`1,000,000` bodies × `10` steps (`10,000,000` updates), Python `3.13.17`:
- **Pure Python:** `2244.66 ms`
- **Kolvyr AVX2+OpenMP verified `.dll` (checks elided):** **`18.79 ms`** (**`119.5× faster`**, checksum `1742400.00` matches Python)

---

## CLI Commands

| Command | Description |
|---|---|
| `kolvyr new <dir>` | Scaffold a starter `main.kvr` project |
| `kolvyr check <file.kvr> [--deny-effect S] [--require-pure] [--json]` | Type, module, generic, effect (`E0401`/`E0405`), capability (`E0406`), ownership (`E0301`), and FFI (`E0901`) check |
| `kolvyr verify <file.kvr> [--strict] [--deny-effect S] [--require-pure] [--json]` | Prove contracts, bounds, div-by-zero, math domains & loop invariants (`E0801`–`E0804`) with `repair_hint` JSON |
| `kolvyr inspect <file.kvr>` | Report SoA layouts, hot/cold columns, bandwidth savings, SIMD & fusion |
| `kolvyr emit-c <file.kvr> [--verified-elide-checks]` | Print generated C11 / AVX2 / BLAS / OpenMP source |
| `kolvyr emit-cuda <file.kvr> [-o out.cu]` | Generate standalone CUDA/cuBLAS `.cu` kernels |
| `kolvyr build <file.kvr> [-o out] [flags]` | Build native binary or shared lib (`--release`, `--vec-report`, `--cuda`, `--verified-elide-checks`, `--shared`, `--verified`, `--emit-python`, `--deny-effect S`, `--require-pure`, `--json`) |
| `kolvyr run <file.kvr> [--release] [--verified-elide-checks]` | Compile and execute a Kolvyr program |
| `kolvyr test <file.kvr>` | Compile and run all `test "..."` blocks |
| `kolvyr bench <file.kvr> [--verified-elide-checks]` | Compile with `--release` and execute benchmark |

## Quick Start

```bash
# Build the compiler (zero external Rust crates)
cargo build --release

# Run compiler test suite (includes live Z3 test when Z3 is available)
cargo test

# Verify contracts, loop invariants, bounds & sweep safety
./target/release/kolvyr verify examples/verified_physics.kvr --strict
./target/release/kolvyr verify examples/verified_physics.kvr --json

# Run with verified runtime check elision
./target/release/kolvyr run --release --verified-elide-checks examples/verified_physics.kvr

# Other showcases & benchmarks
./target/release/kolvyr run examples/v02_showcase.kvr
./target/release/kolvyr bench examples/blas_gemm_bench.kvr
./target/release/kolvyr bench benchmarks/aos_vs_soa.kvr
./target/release/kolvyr emit-cuda examples/blas_gemm_bench.kvr
./target/release/kolvyr test examples/effects_test.kvr
```

*(Note: `nvcc` is not required to generate `.cu` files; compile generated CUDA kernels on any NVIDIA GPU host with `nvcc -O3 -lcublas out.cu -o out`.)*
