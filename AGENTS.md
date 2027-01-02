# AGENTS.md — Kolvyr Compiler & Language Guide for AI Coding Agents

Kolvyr (`.kvr`) is a standalone, native-compiled, zero-GC data-oriented language built in **pure Rust with zero external crate dependencies**. It combines first-class Structure-of-Arrays (`soa struct`) AVX2/OpenMP/CUDA pipelines with automated formal verification (symbolic prover + Z3 SMT-LIB2 fallback), compile-time algebraic-effect capability sandboxing, SHA-256 proof certificates, and proof-gated Python FFI.

For writing Kolvyr programs, contracts, effects, and Python FFI kernels, read **[skills/kolvyr/SKILL.md](skills/kolvyr/SKILL.md)**.

## Build, Test & Demo Commands

```bash
# Build release compiler (zero external Rust crates)
cargo build --release

# Run full compiler, proof, Z3, capability-policy & Python FFI test suite
cargo test

# Run all 3 end-to-end verification + Python FFI + CUDA demo suites
python3 benchmarks/yc_demo/run_all_demos.py

# Run zero-syntax Python @kolvyr.shield tests & demo
KOLVYR_BIN=./target/release/kolvyr PYTHONPATH=python python3 python/tests/test_shield.py
KOLVYR_BIN=./target/release/kolvyr PYTHONPATH=python python3 examples/vibe_coder_shield_demo.py
```

## MCP Server (`kolvyr mcp`)

Register Kolvyr directly in Claude Code, Cursor, Windsurf, Codex, or Antigravity:

```json
{ "mcpServers": { "kolvyr": { "command": "/path/to/kolvyr", "args": ["mcp"] } } }
```

Tools exposed (9): `kolvyr_verify`, `kolvyr_certify`, `kolvyr_inspect`, `kolvyr_emit_cuda`, `kolvyr_build_shared`, `kolvyr_spec`, `kolvyr_explain`, `kolvyr_build_wasm`, `kolvyr_lock`.

Binary location after build: `./target/release/kolvyr` (`target\release\kolvyr.exe` on Windows).

**Z3 discovery:** `src/smt.rs` checks `KOLVYR_Z3`, `PATH`, and common MSYS2 / Homebrew / Unix install paths. Set `KOLVYR_Z3=/path/to/z3` if Z3 lives elsewhere.

## Closed-Loop Agent Verification & Python FFI Workflow

When authoring Kolvyr kernels for a user or downstream Python codebase:

1. Write pure, contract-annotated functions using `export pure fn`, multi-clause `requires` / `ensures`, `old(...)`, loop `invariant`, and `forall p in tbl: pred`.
2. Verify under explicit zero-trust capability policy in JSON mode:
   ```bash
   ./target/release/kolvyr verify kernel.kvr --strict --require-pure --deny-effect Net --deny-effect FileSystem --json
   ```
   If `"ok": false`, read `"counterexample"` and `"repair_hint"` from each diagnostic, fix the kernel or strengthen preconditions, and re-run until `"ok": true` (0 `disproved`, 0 `unknown`, `capabilities.pure: true`).
3. Proof-gate compile a drop-in shared library (`.so` / `.dll`), C ABI header (`.h`), and zero-dependency Python `ctypes` wrapper:
   ```bash
   ./target/release/kolvyr build kernel.kvr --shared --release --verified --emit-python -o libkernel.so
   ```
4. Emit a SHA-256 `kolvyr.proof.cert.v1` certificate binding the source, generated C/CUDA, compiled binary, proven obligations, solver engine, capability surface, and SoA report:
   ```bash
   ./target/release/kolvyr certify kernel.kvr --strict --require-pure --deny-effect Net -o kernel.proof.json --artifact libkernel.so
   ```

## Compiler Source Map

| File | Responsibility |
|---|---|
| `src/span.rs` | `Span`, `LineIndex`, diagnostic rendering |
| `src/lexer.rs` | Tokenizer including `${expr}` string interpolation |
| `src/ast.rs` | AST nodes (`soa struct`, `sweep`, contracts, `invariant`, `old`, `forall`, `export`) |
| `src/parser.rs` | Recursive-descent + Pratt parser |
| `src/loader.rs` | Multi-file `import` module resolver & cycle detection (`E0701` / `E0702`) |
| `src/mono.rs` | Compile-time monomorphization for generic structs & functions |
| `src/sema.rs` | Type checking, algebraic effects (`E0401`/`E0405`), capability policy (`E0406`), move tracking (`E0301`), FFI safety (`E0901`) |
| `src/verify.rs` | Path-sensitive VC generator & built-in symbolic prover (`E0801`–`E0804`) |
| `src/smt.rs` | SMT-LIB2 (`QF_LIA`/`QF_LIRA`/`QF_NIRA`) emitter & Z3 runner + model parser |
| `src/soa_opt.rs` | Hot-column liveness analysis, branchless SIMD check, adjacent sweep fusion |
| `src/codegen.rs` | C11 emitter (64B-aligned SoA, AVX2/OpenMP, BLAS, RAII destructors, verified check elision) |
| `src/cuda_gen.rs` | Standalone CUDA/cuBLAS (`.cu`) emitter (hot-column-only PCIe transfers) |
| `src/ffi_gen.rs` | C ABI `KOLVYR_EXPORT` wrappers, `.h` header, Python `ctypes` wrapper + scalar boundary guards |
| `src/agent_json.rs` | Machine-readable `--json` diagnostics, `capabilities`, and `repair_hint` output |
| `src/mcp.rs` | Zero-dependency MCP JSON-RPC 2.0 stdio server (`kolvyr mcp`, 9 tools) |
| `src/cert.rs` | Pure-Rust FIPS 180-4 SHA-256 & `kolvyr.proof.cert.v1` emitter |
| `src/spec.rs` | Static spec synthesizer, plain-English rule parser, 5-line Proof Receipt & PR badge |
| `src/lock.rs` | AI regression proof-lock (`kolvyr.lock.v1`) & PR gate checker |
| `src/cloud.rs` | Zero-dependency HTTP/1.1 Cloud Compile & Proof API server (`kolvyr serve`) + client (`--cloud`) |
| `src/wasm_gen.rs` | Zero-dependency WebAssembly 1.0 binary encoder, WAT & TypeScript/ESM wrapper emitter |
| `python/kolvyr/` | Zero-dependency `@kolvyr.shield` Python decorator (`rules`, `auto_spec`, `fp_strict`, `cloud`) |
| `src/toolchain.rs` | Cross-platform GCC/OpenMP/OpenBLAS/`nvcc` invocation |
| `src/main.rs` | CLI driver (`new`, `check`, `verify`, `certify`, `inspect`, `emit-c`, `emit-cuda`, `build`, `run`, `test`, `bench`) |
| `src/tests.rs` | Unit + end-to-end native, Z3, capability-policy, cert & Python FFI tests |

## Project Invariants

- **Zero external Rust crate dependencies:** Keep `[dependencies]` empty in `Cargo.toml` (std-only Rust).
- **Cross-platform & portable:** Support both Linux and Windows cleanly (GCC + OpenMP + Python 3 + optional Z3). Never hardcode user-specific absolute paths in source, tests, or docs.
- **Honest trust boundaries:** Never claim bit-exact IEEE-754 `QF_FP` soundness or formal machine-code verification. Document explicitly that `f64`/`f32` proofs use Real arithmetic (`QF_LIRA`/`QF_NIRA`) with domain axioms, codegen trusts GCC C11, and FFI boundary guards re-check scalar `requires` + `isfinite` while `forall` invariants over raw caller-supplied pointers remain caller obligations.
- **Do not weaken verification or tests:** Run `cargo test` and confirm 0 failures before finishing compiler changes.
