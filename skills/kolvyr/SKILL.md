---
name: kolvyr
description: >-
  Write, check, verify, certify, inspect, test, benchmark, and extend code in the Kolvyr
  programming language (`.kvr` files, `kolvyr` CLI). Use when building programs or verified
  acceleration kernels in Kolvyr, using `soa struct` / `Table<T>` / `sweep` columnar
  AVX2/OpenMP/CUDA pipelines, formal verification (`kolvyr verify`), SHA-256 proof certificates
  (`kolvyr certify`), zero-trust capability sandboxing (`--deny-effect`, `--require-pure`),
  proof-gated Python FFI shared libraries (`export fn`, `--shared --verified --emit-python`),
  algebraic effects (`service`/`layer`/`needs`/`provide`), or contracts
  (`requires`/`ensures`/`invariant`/`old`/`forall`).
---

# Kolvyr Programming Language (v0.6.0)

**Kolvyr** (`.kvr`) is a standalone, native-compiled, zero-GC data-oriented programming language built in pure Rust (zero external crate dependencies). It combines:

- **First-class Structure-of-Arrays (`soa struct`)** columnar tables with hot-column liveness pruning, adjacent sweep fusion, branchless AVX2 SIMD, OpenMP parallelism, native BLAS, and CUDA/cuBLAS (`.cu`) emission.
- **Automated compile-time formal verification (`kolvyr verify`)** using a built-in symbolic prover + Z3 SMT-LIB2 fallback (`QF_LIA`/`QF_LIRA`/`QF_NIRA`) with multi-clause `requires`/`ensures`, `invariant`, `old(...)`, `pure`, and `forall` table contracts, plus `--verified-elide-checks`.
- **Compile-time capability sandboxing (`--deny-effect`, `--require-pure`)** enforced transitively across the call graph (`E0406`), plus `--json` counterexamples and `repair_hint` strings for closed-loop AI-agent self-repair.
- **Proof-gated Python FFI (`export fn`, `--shared --verified --emit-python`)** generating standalone `.so`/`.dll` + `.h` + zero-dependency Python `ctypes` wrappers with untrusted boundary precondition guards.
- **SHA-256 proof certificates (`kolvyr certify`)** emitting `kolvyr.proof.cert.v1` JSON manifests.

## Toolchain Setup

- **Build:** `cargo build --release` (produces `./target/release/kolvyr` or `target\release\kolvyr.exe` on Windows; zero external Rust crates).
- **Test:** `cargo test` (compiler, symbolic prover, live Z3 when available, capability policy, proof cert, and Python FFI).
- **Native C backend:** GCC with C11 + `-O3 -march=native -ftree-vectorize -fno-trapping-math -ffp-contract=fast -fopenmp` (auto-detects OpenBLAS; links `libgomp` statically on Windows).
- **SMT backend (Z3):** Discovered automatically via `KOLVYR_Z3` env var → `PATH` → common MSYS2 / Homebrew / Unix install paths.
- **CUDA backend:** `kolvyr emit-cuda <file.kvr> [-o out.cu]` (compile generated `.cu` on any NVIDIA GPU host with `nvcc -O3 -lcublas out.cu -o out`).

*(Examples below use `kolvyr` as shorthand for `./target/release/kolvyr` or `.\target\release\kolvyr.exe`.)*

## CLI Commands

| Command | Purpose |
|---|---|
| `kolvyr new <dir>` | Scaffold a starter `main.kvr` project |
| `kolvyr check <file.kvr> [--deny-effect S] [--require-pure] [--json]` | Type, module, generic, effect (`E0401`/`E0405`), capability policy (`E0406`), ownership (`E0301`), and FFI (`E0901`) check |
| `kolvyr verify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [--json]` | Prove contracts, bounds, div-by-zero, math domains & loop invariants (`E0801`–`E0804`) |
| `kolvyr certify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [-o out.proof.json] [--artifact bin]` | Emit SHA-256 verifiable `kolvyr.proof.cert.v1` proof certificate |
| `kolvyr spec <file.kvr> [--rule "..."] [--apply] [-o out.kvr] [--json]` | Synthesize contracts/invariants from code & plain-English rules and re-verify |
| `kolvyr explain <file.kvr\|proof.json> [--strict] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]` | Emit 5-line Proof Receipt or Shields.io Markdown PR verification badge |
| `kolvyr lock <paths...> [--lockfile kolvyr.lock.json] [--check] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]` | Generate or verify AI regression proof-lock manifest (`kolvyr.lock.v1`) |
| `kolvyr serve [--host 127.0.0.1] [--port 8080]` | Start zero-dependency Cloud Compile & Proof API HTTP/1.1 server |
| `kolvyr inspect <file.kvr>` | Print SoA layouts, hot/cold columns, bandwidth saved vs. AoS, SIMD & fusion report |
| `kolvyr emit-c <file.kvr> [--verified-elide-checks]` | Emit generated C11 / AVX2 / BLAS / OpenMP source |
| `kolvyr emit-cuda <file.kvr> [-o out.cu]` | Emit standalone CUDA/cuBLAS `.cu` kernels (hot-column-only PCIe transfers + `cublasDgemm`) |
| `kolvyr build <file.kvr> [-o out] [flags]` | Build native binary, shared library, or WebAssembly module (`--release`, `--vec-report`, `--cuda`, `--verified-elide-checks`, `--shared`, `--wasm`, `--emit-ts`, `--emit-wat`, `--verified`, `--fp-strict`, `--cloud URL`, `--emit-python`, `--deny-effect S`, `--require-pure`, `--json`) |
| `kolvyr run <file.kvr> [--release] [--verified-elide-checks]` | Compile and run a `.kvr` program |
| `kolvyr test <file.kvr>` | Compile and run all `test "..."` blocks |
| `kolvyr bench <file.kvr> [--verified-elide-checks]` | Compile with `--release` and execute benchmark |
| `kolvyr mcp` | Start zero-dependency MCP JSON-RPC 2.0 stdio server (9 tools incl. `spec`, `explain`, `build_wasm`, `lock`) |

## Zero-Syntax Python & MCP Quick Start

- **Python `@kolvyr.shield` (`python/kolvyr/`, zero pip deps):**
  ```python
  import math, kolvyr

  @kolvyr.shield(
      requires=["x <= max_x", "sum_exp >= 1.0", "eps > 0.0"],
      ensures=["r >= 0.0 and r <= 1.0"],
      deny=["Net", "FileSystem"],
  )
  def stable_softmax_prob(x: float, max_x: float, sum_exp: float, eps: float) -> float:
      return math.exp(x - max_x) / (sum_exp + eps)
  ```
- **MCP Server config:** `{ "mcpServers": { "kolvyr": { "command": "/path/to/kolvyr", "args": ["mcp"] } } }`

## Core Syntax & Idioms

- **SoA columnar tables & fused SIMD sweeps:**
  ```kolvyr
  soa struct Particle {
      x: f64
      vx: f64
      mass: f64
      tag: i64
  }

  fn main() {
      let ps = Table.with_capacity<Particle>(100_000)
      for i in 0..100_000 {
          ps.push(Particle { x: 0.0, vx: 1.0, mass: 2.0, tag: i })
      }

      // Adjacent compatible sweeps auto-fuse into one branchless AVX2 loop
      sweep parallel p in ps where p.mass > 1.5 {
          p.vx += (9.81 / p.mass) * 0.016
      }
      sweep parallel p in ps where p.mass > 1.5 {
          p.x += p.vx * 0.016
      }

      let sum_x = sweep parallel p in ps reduce sum { p.x }
      let heavy = sweep parallel p in ps where p.mass > 1.5 reduce count { 1 }
      println("sum_x=${fmt_f64(sum_x, 2)} heavy=${heavy}")
  }
  ```

- **Verified pure kernel exported to Python (`export pure fn`):**
  ```kolvyr
  soa struct Body { x: f64, vx: f64, fx: f64, mass: f64 }

  export pure fn integrate_bodies(mut tbl: Table<Body>, dt: f64)
      requires { dt > 0.0 }
      requires { forall b in tbl: b.mass > 0.0 }
  {
      sweep parallel b in tbl {
          b.vx += (b.fx / b.mass) * dt
          b.x += b.vx * dt
      }
  }
  ```

- **Algebraic effects (dependency injection & capability sandboxing):**
  - Declare `service Name { fn op(...) -> T }` and `layer Name.Variant: Name { fn op(...) -> T { ... } }`.
  - Functions calling service methods must declare `needs { Name }` or run inside `provide { Name.Variant } { ... }` (else `E0401`).
  - Pass `--deny-effect Net --deny-effect FileSystem` or `--require-pure` to block forbidden capabilities transitively (`E0406`).

- **Ownership, RAII & contracts:**
  - Owned types: `Vec<T>`, `Table<T>`, `Map<K, V>`, `str`, and structs containing them (auto-generate recursive `S_*_free` destructors).
  - Pass with `move x` to `move param: T` parameters; reusing `x` after move fails with `E0301` (use `.clone()` for explicit copies on `Vec<T>` / `str`).
  - Use `mut` on struct/value params and call sites for in-place mutation (`fn Stats.add(mut s: Stats, v: f64)`).
  - Contracts: `pure fn`, multiple `requires { ... }` and `ensures { r => ... }` / `ensures { _ => ... }`, `old(expr)` inside `ensures`, `forall p in tbl: pred`, and `invariant { ... }` on `for`/`while`/`sweep` loops.

- **Data types, stdlib & control flow:**
  - Primitives: `i64`, `u64`, `i32`, `u32`, `f64`, `f32`, `bool`, `str`, `void`.
  - Containers: `Vec.new<T>()` / `vec_zeros_f64(n)` / `vec_zeros_i64(n)` / `vec_fill_f64(mut v, val)`, `Table.new<S>()` / `Table.with_capacity<S>(n)` (`tbl[i].col` zero-copy access), `Map.new<K, V>()`, `Option<T>`, `Result<T, E>` (with `?` early return).
  - Modules, generics & closures: `import "path.kvr" [as alias]`, `struct Pair<A, B>`, `fn max_of<T>(...)`, closures `|x: i64| -> i64 { x + cap }` (64B inline capture buffer).
  - Math, PRNG & BLAS: `exp`, `log`, `log2`, `log10`, `tanh`, `tan`, `pow`, `sqrt`, `sin`, `cos`, `abs_f64`, `floor`, `ceil`, `min_f64`, `max_f64`, `clamp_f64`, `rng_seed`, `rand_u64`, `rand_int`, `rand_f64`, `rand_normal`, `blas_dot`, `blas_axpy`, `blas_gemv`, `blas_gemm`, `blas_gemm_nt`, `blas_gemm_tn`.
  - I/O, CLI & checkpoints: `read_file`, `write_file`, `str_byte_at`, `char_from_byte`, `args_len`, `arg_at`, `read_line`, `str_eq`, `str_starts_with`, `str_concat`, `parse_i64`, `parse_f64`, `write_f64_file`, `read_f64_file`.
  - Enums & match: leading-dot `.Variant` / `.Variant(x)` and `match x { .A => ..., .B(v) => ... }`.
  - Methods: `fn Type.method(param: Type, ...) -> Ret { ... }`.
  - Interpolation & tests: `"x = ${expr}"`, `//` comments, `test "description" { assert cond, "msg" }`.

## Standard AI-Agent Verification & Python FFI Loop

1. Write pure, contract-annotated kernels using `export pure fn`, multi-clause `requires` / `ensures`, `old(...)`, loop `invariant`, and `forall p in tbl: pred`.
2. Verify under zero-trust capability policy in JSON mode:
   ```bash
   kolvyr verify kernel.kvr --strict --require-pure --deny-effect Net --deny-effect FileSystem --json
   ```
   If `"ok": false`, read `"counterexample"` and `"repair_hint"` from each diagnostic and patch until `"ok": true` (`0` disproved, `0` unknown, `capabilities.pure: true`).
3. Proof-gate compile a standalone shared library + C header + zero-dependency Python `ctypes` wrapper:
   ```bash
   kolvyr build kernel.kvr --shared --release --verified --emit-python -o libkernel.so
   ```
   (Use `-o kernel.dll` on Windows. Refuses to compile unless `kolvyr verify --strict` passes 100%, elides proved inner-loop checks, and re-checks scalar `requires` + `math.isfinite` at the untrusted Python/C FFI boundary — raising `ValueError` in Python on invalid inputs.)
4. Emit a SHA-256 `kolvyr.proof.cert.v1` proof certificate:
   ```bash
   kolvyr certify kernel.kvr --strict --require-pure --deny-effect Net -o kernel.proof.json --artifact libkernel.so
   ```
5. Inspect SoA layout & confirm AVX2 vectorization: `kolvyr inspect kernel.kvr` and `kolvyr build kernel.kvr --release --vec-report`.

## Key Diagnostic Codes

| Code | Meaning |
|---|---|
| `E0301` | Ownership error: use of moved value |
| `E0401` | Effect error: missing `needs` or unprovided `service` |
| `E0405` | Purity violation: `pure` function uses `needs`, `provide`, or impure builtin/callee |
| `E0406` | Capability policy violation: `--deny-effect` or `--require-pure` breached (direct or transitive) |
| `E0501`–`E0506` | Contract / `invariant` type error (non-`bool`, invalid `old(...)` or `forall`) |
| `E0601`–`E0603` | SoA errors (`Table<T>` on non-`soa struct`, `sweep` on non-`Table`, non-`bool` `where`) |
| `E0701`–`E0702` | Module import cycle / missing file |
| `E0801` | Postcondition (`ensures`) disproved / unproved (with counterexample) |
| `E0802` | Call-site precondition (`requires`) not guaranteed |
| `E0803` | Possible div-by-zero, bounds violation, `sqrt`/`log` domain error, or integer overflow |
| `E0804` | Loop `invariant` not established on entry or not preserved |
| `E0901` | Non-FFI-safe parameter/return type on `export fn` |

## Verification Trust Boundaries

- **Floating-point model:** By default, `f64`/`f32` proofs use **Real arithmetic** (`QF_LIRA`/`QF_NIRA`) with domain axioms (`abs_f64 >= 0`, `exp(x) > 0`, `x <= 0 => exp(x) <= 1`, `sqrt(x) >= 0`, `min_f64`/`max_f64`/`clamp_f64`). Pass `--fp-strict` to bit-blast eligible `f64` obligations via Z3 IEEE-754 `QF_FP` (`RNE`, finite inputs, overflow-to-`Inf` and `NaN` checked); transcendental functions (`exp`/`log`/`sin`/`cos`/`tan`/`tanh`/`pow`) fall back to Real arithmetic (`QF_NIRA`).
- **Integer overflow:** Checked via interval-triggered `Int` arithmetic obligations for concrete or near-limit bounds.
- **FFI trust boundary:** Verified inner loops elide redundant checks. Scalar `requires` clauses (and `math.isfinite` for referenced float params) are re-checked at Python/C FFI entrypoints; `forall` invariants over raw caller-supplied column pointers remain caller obligations.
- **Codegen & CUDA:** Proofs operate on the Kolvyr IR/AST and trust GCC C11 codegen. `kolvyr emit-cuda` output is verified structurally (hot-column-only PCIe transfers, `cublasDgemm`).

## Reference Examples

- `examples/verified_physics.kvr` — multi-clause `requires`/`ensures`, `old(...)`, `forall` sweep, loop `invariant`
- `examples/python_ffi_kernel.kvr` & `examples/bench_python_ffi.py` — verified Python `ctypes` drop-in
- `benchmarks/yc_demo/run_all_demos.py` — runs all 3 end-to-end demos (`demo1` guardrails, `demo2` Z3-proved SSM/softmax, `demo3` 2M-particle verified SoA + CUDA `.cu`)
- `benchmarks/aos_vs_soa.kvr` & `examples/blas_gemm_bench.kvr` — AoS vs. SoA and native DGEMM benchmarks
- `BENCHMARKS_V03.md` — full measured methodology, results, and trust boundaries
