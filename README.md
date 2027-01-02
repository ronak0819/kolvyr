# Kolvyr v0.6.0 (`.kvr`)

[![CI](https://github.com/ronak0819/kolvyr/actions/workflows/ci.yml/badge.svg)](https://github.com/ronak0819/kolvyr/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

### **The Zero-Syntax Verification, Sandboxing & 100× Speed Shield for AI Agents & Vibe Coders.**
*(Powered under the hood by `.kvr` — zero-dep Rust compiler, Z3 formal prover, AVX2/OpenMP/CUDA & Python FFI.)*

| Capability | **Kolvyr v0.3** | Anthropic Rattle | Rust | Mojo | Python |
|---|:---:|:---:|:---:|:---:|:---:|
| Formal `requires`/`ensures` + Z3 | **Yes (built-in + Z3)** | Yes | Plugins only | No | No |
| Compile-Time Capability Sandboxing (`--deny-effect Net`) | **Yes (`E0406` + JSON)** | No | No | No | No |
| Auto-Fused SoA AVX2 + OpenMP + CUDA | **Yes (75% BW pruned)** | No | Manual | Manual / MAX | No (needs C/NumPy) |
| 1-Line Verified Python FFI Drop-In | **Yes (`--emit-python`)** | No | Manual (PyO3) | Partial | Native |
| Cross-Platform / Zero Crate Deps | **Yes (0 deps, MIT)** | Unmaintained / Linux-only | Large toolchain | Proprietary | Runtime VM |

### See It Work in 10 Seconds (`python benchmarks/yc_demo/run_all_demos.py`)

```text
[BLOCKED] E0406: capability policy violation (--deny-effect Net): `withdraw_and_leak` requires forbidden service `Net`
[CAUGHT]  E0801: ensures `account.balance == old(account.balance) - amount` violated | counterexample: account.balance=0, amount=0
[PASSED]  Certified demo1_agent_guardrails.kvr -> demo1.proof.json (11/11 proved, pure=true, 1.57 ms)

DEMO 2 (NaN-proof Selective-SSM + Z3 Softmax in [0,1]):  626.44 ms Python -> 11.01 ms Kolvyr .dll  (56.9x faster)
DEMO 3 (2M-particle verified SoA, 75% cols pruned):      73.71 ms Kolvyr .dll (678.3M updates/s, 123.8x faster) + pruned CUDA .cu
```

**Kolvyr** is a standalone, native-compiled systems & data-oriented programming language built from scratch in Rust (zero external crate dependencies) and engineered around two compiler-level hooks:

> **1. First-Class Structure-of-Arrays (`soa struct`) Tables** + column-liveness-pruned, auto-fused, branchless AVX2 SIMD, OpenMP, BLAS & CUDA/cuBLAS pipelines.
>
> **2. Compile-Time Formal Verification (`kolvyr verify`)** with a built-in zero-dependency symbolic prover + Z3 SMT-LIB2 fallback that proves contracts, bounds, div-by-zero, and math domains — or emits exact counterexamples.

---

## What's New in v0.6.0 (Upgrades 4 & 5 — AI Regression Proof-Lock PR Gate, Cloud API & IEEE-754 `QF_FP`)

- **AI Regression Proof-Lock & GitHub PR Gate (`kolvyr lock` in [`src/lock.rs`](src/lock.rs) + [`.github/actions/kolvyr-gate/action.yml`](.github/actions/kolvyr-gate/action.yml)):** Generates a canonical `kolvyr.lock.json` (`kolvyr.lock.v1`) pinning verified contracts and capability surfaces. In CI, `kolvyr lock --check --markdown` blocks `ENSURES_REMOVED`, `REQUIRES_DRIFT`, `CAPABILITY_ESCALATION`, `FUNCTION_REMOVED`, `MISSING_FILE`, and `VERIFICATION_FAILED` — while allowing safe body refactors that re-prove cleanly!
- **Zero-Dependency Cloud Compile & Proof API (`kolvyr serve` & `--cloud <url>` in [`src/cloud.rs`](src/cloud.rs)):** Pure-Rust HTTP/1.1 server exposing `GET /health`, `POST /v1/verify`, `POST /v1/certify`, `POST /v1/spec`, `POST /v1/explain`, and `POST /v1/compile/wasm` (returning base64 `.wasm`, `.ts`, `.mjs`, `proof_cert`, and 5-line `receipt_lines`). Use `@kolvyr.shield(cloud="https://...")` with zero local compiler, GCC, or Z3 required.
- **Optional IEEE-754 `QF_FP` Verification (`--fp-strict`):** Upgrades eligible `f64` obligations from Real arithmetic to Z3 IEEE-754 `Float64` (`RNE`, finite inputs, overflow-to-`Inf` and `NaN` checks).
- **MCP Server (9 tools):** Adds `kolvyr_lock` and `fp_strict` support across verification, certification, explanation, and build tools.

## What's New in v0.5.0 (Upgrades 2 & 3 — Spec Synthesizer, 5-Line Proof Receipt & WebAssembly/TypeScript)

- **Plain-English Spec Synthesizer (`kolvyr spec` in [`src/spec.rs`](src/spec.rs)):** Auto-generates missing `requires`, `ensures`, loop `invariant`, and `forall` clauses from unannotated code (div/mod, `sqrt`/`log`, indexing bounds, balance mutations, softmax) plus plain-English rules (`--rule "eps must be positive" --rule "result between 0 and 1" --rule "no network"`), patches `.kvr` source (`--apply` / `-o`), and re-verifies before → after.
- **5-Line Proof Receipt & GitHub PR Badge (`kolvyr explain`):** Accepts any `.kvr` or `*.proof.json` file and emits an exact 5-line Proof Receipt (default), Shields.io Markdown PR badge (`--markdown` / `--pr-badge`), or structured JSON (`--json`).
- **Zero-Dependency WebAssembly 1.0 + TypeScript Target (`kolvyr build --wasm --verified --emit-ts --emit-wat` in [`src/wasm_gen.rs`](src/wasm_gen.rs)):** Pure-Rust WebAssembly binary encoder (no `clang`/`emcc`/`wasm-ld`) emitting standalone `.wasm`, typed `.ts`, zero-build ESM `.mjs`, and optional `.wat` wrappers for Node.js, Browsers, Deno, Bun, and Cloudflare Workers — with proof-gated compilation, bounds-check elision, and `RangeError` scalar FFI boundary guards. Run `KOLVYR_BIN=./target/release/kolvyr node examples/wasm_edge_demo.mjs`.
- **Upgraded `@kolvyr.shield` & MCP Server (8 tools):** Supports `rules=[...]`, `auto_spec=True`, `.receipt`, `.pr_badge`, and `kolvyr.explain(fn, markdown=...)`, plus MCP tools `kolvyr_spec`, `kolvyr_explain`, and `kolvyr_build_wasm`.

## What's New in v0.4.0 (Upgrade 1 — Zero-Syntax Vibe-Coder Interface)

Never write a single line of `.kvr` yourself — use Kolvyr straight from Python or your AI IDE:

- **1-line Python decorator (`@kolvyr.shield` in [`python/kolvyr/`](python/kolvyr/)):** Transpiles pure Python AST → Kolvyr, proves contracts with Z3 + capability sandboxing (`deny=["Net", "FileSystem"]`), compiles a cached native AVX2/OpenMP library, emits a SHA-256 `*.proof.json` certificate, and supports zero-copy `array.array` and plain `list` buffers.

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

- **Built-in Zero-Dependency MCP Server (`kolvyr mcp` in [`src/mcp.rs`](src/mcp.rs)):** Plug Kolvyr directly into Claude Code, Cursor, Windsurf, Codex, or Antigravity with 5 tools (`kolvyr_verify`, `kolvyr_certify`, `kolvyr_inspect`, `kolvyr_emit_cuda`, `kolvyr_build_shared`):

  ```json
  { "mcpServers": { "kolvyr": { "command": "/path/to/kolvyr", "args": ["mcp"] } } }
  ```

- **Pure-Python Vibe-Coder Demo:** `PYTHONPATH=python python examples/vibe_coder_shield_demo.py` (catches `E0801` off-by-one bug, blocks `requests.post` with `E0406`, Z3-proves softmax ∈ `[0, 1]`, and accelerates a 1M-float Python loop).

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
  - Compiles standalone `.dll` / `.so` (zero DLL PATH setup on Windows via static `libgcc`/`libgomp`/`libwinpthread`), `<name>.h` C ABI header, and zero-dependency `<name>_kolvyr.py` (`ctypes`) wrapper.
  - **Untrusted boundary guards:** scalar `requires` clauses are re-checked at Python/C FFI entrypoints (`math.isfinite` + condition, raising `ValueError` in Python) while inner loops stay 100% check-elided.

## What's New in v0.3.0 (Phase 3 — Proof Certificates, YC Demo Suites & CI)

- **SHA-256 Proof Certificates (`src/cert.rs`):** `kolvyr certify <file.kvr> [--strict] [--deny-effect S] [--require-pure] [-o out.proof.json] [--artifact bin]` emits a zero-dependency `kolvyr.proof.cert.v1` JSON certificate with FIPS 180-4 SHA-256 hashes (source, C, CUDA, optional binary, and canonical certificate body), every proven obligation & solver engine (`symbolic` vs `z3`), capability surface, SoA SIMD/bandwidth metrics, and explicit trust-boundary disclosures.
- **3 YC Demo Suites (`benchmarks/yc_demo/`):** agent guardrails (`demo1`), NaN-proof selective-SSM + stable softmax/Sinkhorn (`demo2`), and 2M-particle verified SoA sweep + pruned CUDA `.cu` (`demo3`).
- **MIT License & Linux CI:** [`LICENSE`](LICENSE) and [`.github/workflows/ci.yml`](.github/workflows/ci.yml) (installs GCC, Z3, Python 3, runs full `cargo test`, verifies & certifies all 3 demo suites).

---

## Verification Trust Boundaries (Honest Scope)

Kolvyr's `kolvyr verify` and `kolvyr certify` explicitly disclose what is and is **not** modeled:
1. **Floating-point arithmetic model:** By default, `f64`/`f32` proofs use **Real arithmetic** (`QF_LIRA`/`QF_NIRA`) with domain axioms (`abs_f64 >= 0`, `exp(x) > 0`, `x <= 0 => exp(x) <= 1`, `sqrt(x) >= 0`, `min_f64`/`max_f64`/`clamp_f64`). Pass **`--fp-strict`** to bit-blast eligible `f64` obligations with Z3 **IEEE-754 `QF_FP`** (`RNE`, finite inputs, overflow-to-`Inf` and `NaN` checked); transcendental functions (`exp`/`log`/`sin`/`cos`/`tan`/`tanh`/`pow`) still fall back to Real arithmetic (`QF_NIRA`).
2. **Integer overflow:** Checked with exact `Int` arithmetic and interval-triggered overflow obligations (`i32`/`i64`/`u32`/`u64`) when operands are concrete or near limits; unconstrained integer sums are not flagged noisily.
3. **FFI trust boundary:** Verified inner loops elide redundant checks. Scalar `requires` clauses (and finiteness of referenced float params) are re-checked at Python/C FFI entrypoints, while `forall` invariants over raw caller-supplied column pointers remain caller obligations.
4. **CUDA execution:** `kolvyr emit-cuda` output is verified structurally (hot-column-only PCIe transfers, `cublasDgemm`), but `nvcc` is not installed on the development laptop.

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

### 5. Verified Python 3.13 FFI Drop-In Benchmarks
See [`BENCHMARKS_V03.md`](BENCHMARKS_V03.md) for full methodology, checksums, and trust boundaries:
- [`examples/python_ffi_kernel.kvr`](examples/python_ffi_kernel.kvr) (`1M bodies × 10 steps`): Python `2244.66 ms` → Kolvyr `.dll` **`18.79 ms`** (**`119.5× faster`**)
- [`benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr`](benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr) (`500k SSM slots × 5 steps`, Z3-proved softmax ∈ `[0, 1]`): Python `987.55 ms` → Kolvyr `.dll` **`15.00 ms`** (**`65.9× faster`**)
- [`benchmarks/yc_demo/demo3_verified_particles.kvr`](benchmarks/yc_demo/demo3_verified_particles.kvr) (`2M × 16-field particles × 25 steps`, 75% cols pruned): Kolvyr `.dll` **`104.25–116.57 ms` (`428.9–479.6 M updates/s`)**, ~**`93.8×–101.4× faster`** than scaled pure Python
- **Test suite:** `cargo test` → **49 passed, 0 failed**

---

## CLI Commands

| Command | Description |
|---|---|
| `kolvyr new <dir>` | Scaffold a starter `main.kvr` project |
| `kolvyr check <file.kvr> [--deny-effect S] [--require-pure] [--json]` | Type, module, generic, effect (`E0401`/`E0405`), capability (`E0406`), ownership (`E0301`), and FFI (`E0901`) check |
| `kolvyr verify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [--json]` | Prove contracts, bounds, div-by-zero, math domains & loop invariants (`E0801`–`E0804`) |
| `kolvyr certify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [-o out.proof.json] [--artifact bin]` | Emit SHA-256 verifiable `kolvyr.proof.cert.v1` proof certificate |
| `kolvyr spec <file.kvr> [--rule "..."] [--apply] [-o out.kvr] [--json]` | Synthesize contracts/invariants from code & plain-English rules and re-verify |
| `kolvyr explain <file.kvr\|proof.json> [--strict] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]` | Emit 5-line Proof Receipt or Shields.io Markdown PR verification badge |
| `kolvyr lock <paths...> [--lockfile kolvyr.lock.json] [--check] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]` | Generate or verify AI regression proof-lock manifest (`kolvyr.lock.v1`) |
| `kolvyr serve [--host 127.0.0.1] [--port 8080]` | Start zero-dependency Cloud Compile & Proof API HTTP/1.1 server |
| `kolvyr inspect <file.kvr>` | Report SoA layouts, hot/cold columns, bandwidth savings, SIMD & fusion |
| `kolvyr emit-c <file.kvr> [--verified-elide-checks]` | Print generated C11 / AVX2 / BLAS / OpenMP source |
| `kolvyr emit-cuda <file.kvr> [-o out.cu]` | Generate standalone CUDA/cuBLAS `.cu` kernels |
| `kolvyr build <file.kvr> [-o out] [flags]` | Build native binary, shared lib, or WebAssembly module (`--release`, `--vec-report`, `--cuda`, `--verified-elide-checks`, `--shared`, `--wasm`, `--emit-ts`, `--emit-wat`, `--verified`, `--fp-strict`, `--cloud URL`, `--emit-python`, `--deny-effect S`, `--require-pure`, `--json`) |
| `kolvyr run <file.kvr> [--release] [--verified-elide-checks]` | Compile and execute a Kolvyr program |
| `kolvyr test <file.kvr>` | Compile and run all `test "..."` blocks |
| `kolvyr bench <file.kvr> [--verified-elide-checks]` | Compile with `--release` and execute benchmark |
| `kolvyr mcp` | Start zero-dependency MCP JSON-RPC 2.0 stdio server (9 tools incl. `spec`, `explain`, `build_wasm`, `lock`) |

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

## AI Coding Agent Support

Kolvyr ships ready-to-use instructions for **Claude Code**, **Codex**, **Cursor**, **Antigravity**, and other `AGENTS.md` / `SKILL.md`-compatible coding agents:

- [`AGENTS.md`](AGENTS.md) — repository guide, compiler source map, invariants, and closed-loop verification workflow.
- [`skills/kolvyr/SKILL.md`](skills/kolvyr/SKILL.md) — portable `SKILL.md` teaching agents Kolvyr v0.3 syntax, contracts, capability sandboxing (`--deny-effect`), Python FFI (`--shared --verified --emit-python`), and `kolvyr certify`.
