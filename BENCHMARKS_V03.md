# Kolvyr v0.3 Benchmarks & Verification Results

All numbers below were measured directly on this laptop with zero mocked or synthetic timings.

## Test Environment
- **OS:** Windows 11 Home (build 26200)
- **CPU:** Intel Core Ultra 5 125H (18 threads)
- **RAM:** 23 GB
- **C Compiler:** MSYS2 GCC 16.1.0 (`-std=c11 -O3 -march=native -ftree-vectorize -fno-trapping-math -ffp-contract=fast -fopenmp`, static `libgcc`/`libgomp`/`libwinpthread` for `.dll`)
- **SMT Solver:** Z3 5.5.0 (64-bit)
- **Python:** CPython 3.13.17 (`array.array` + zero-dependency `ctypes` wrapper)

---

## 1. Compiler & Proof Suite (`cargo test`)
- **Result:** **49 passed, 0 failed** (17 v0.2 + 17 Phase 1 verification + 8 Phase 2 sandboxing/FFI + 6 Phase 3 cert/guard/YC demos + 1 live Z3 nonlinear test)
- **Release build:** `cargo build --release` → 0 warnings

---

## 2. Native Kolvyr Benchmarks (Standalone Binary)

| Benchmark | Workload | Baseline | Kolvyr Result | Speedup / Rate |
|---|---|---:|---:|---|
| [`benchmarks/aos_vs_soa.kvr`](benchmarks/aos_vs_soa.kvr) | 2M × 16-field particles × 25 steps | AoS `268.25 ms` (128 B/row) | SoA 1T AVX2: `108.92 ms` / `parallel`: **`65.54 ms`** (32 B/row, **75.0% saved**) | **2.46×** (1T) / **4.09×** (MT), **762.9 M elem/s** |
| [`examples/blas_gemm_bench.kvr`](examples/blas_gemm_bench.kvr) | `512 × 512` DGEMM | — | **`7.17 ms`** | **`37.46 GFLOP/s`** (CPU tiled AVX2 + OpenMP) |
| [`examples/financial_ticks.kvr`](examples/financial_ticks.kvr) | 1M market ticks | — | **`5.31 ms`** | **`188.3 M ticks/sec`** |

---

## 3. Verified Python 3.13 FFI Drop-In Benchmarks (Proof-Gated `.dll`)

All Python kernels below were compiled with `--shared --release --verified --emit-python`:
- Refuses to compile unless `kolvyr verify --strict` passes 100%.
- Inner-loop bounds/contract checks are elided.
- Untrusted Python/C FFI boundary guards re-check scalar `requires` clauses (`math.isfinite` + condition), raising `ValueError` on invalid inputs.

| Demo | Workload (Python 3.13.17) | Pure Python | Kolvyr Verified `.dll` | Speedup | Verification Time |
|---|---|---:|---:|---:|---:|
| [`examples/python_ffi_kernel.kvr`](examples/python_ffi_kernel.kvr) | 1M bodies × 10 steps (`10M` updates) | `2244.66 ms` | **`18.79 ms`** | **119.5×** | `7.43 ms` (7/7 proved) |
| [`benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr`](benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr) | 500k SSM slots × 5 steps (`2.5M` updates) | `987.55 ms` | **`15.00 ms`** | **65.9×** | `52.04 ms` (9/9 proved, Z3 proved `stable_softmax_prob` ∈ `[0, 1]`) |
| [`benchmarks/yc_demo/demo3_verified_particles.kvr`](benchmarks/yc_demo/demo3_verified_particles.kvr) | 2M × 16-field particles × 25 steps (`50M` updates, 75% cols pruned) | `11822.84 ms`* (`9775.38 ms`–`11822.84 ms`) | **`104.25 ms`–`116.57 ms`** | **93.8×–101.4×** | `3.91 ms` (1/1 proved) |

*\*Demo 3 pure Python time was measured on a 500,000-update subset (`100k × 5`, `97.75 ms`–`118.23 ms`) and scaled linearly to `50,000,000` updates for apples-to-apples rate comparison.*

### Demo 1 — AI-Agent Guardrails ([`benchmarks/yc_demo/demo1_agent_guardrails_broken.kvr`](benchmarks/yc_demo/demo1_agent_guardrails_broken.kvr) vs [`demo1_agent_guardrails.kvr`](benchmarks/yc_demo/demo1_agent_guardrails.kvr))
- **Broken agent code:** Rejected by `kolvyr verify --strict --deny-effect Net --json` with **`E0406`** (exit `1`, `repair_hint` emitted). Without `--deny-effect Net`, caught by **`E0801`** (broken `old(account.balance) - amount` postcondition with counterexample).
- **Fixed certified code:** `kolvyr certify --strict --require-pure --deny-effect Net --deny-effect FileSystem` → **11/11 proved, `pure=true`, `4.37 ms`**.

### Demo 2 — Boundary Guard & Certificate Check
- `stable_softmax_prob(0.0, 1.0, 2.0, 0.0)` raised `ValueError: Kolvyr precondition violated in stable_softmax_prob: eps > 0`.
- `kolvyr certify --strict --require-pure --artifact demo2_nan_proof_ssm_softmax.dll` emitted valid `kolvyr.proof.cert.v1` JSON with SHA-256 hashes for source, C, CUDA, `.dll`, and canonical certificate body; `stable_softmax_prob_vc2` proved with `"engine": "z3"`.

### Demo 3 — CUDA `.cu` Hot-Column Pruning Check
- `kolvyr emit-cuda benchmarks/yc_demo/demo3_verified_particles.kvr` generated `__global__ void kolvyr_gpu_sweep_0` copying **only** `d_x`, `d_vx`, `d_mass`, `d_alive` over PCIe (all 12 cold columns excluded).
- `nvcc` is **not** installed on this laptop, so GPU kernel compilation/execution is not benchmarked locally.

---

## Reproducing Locally

```bash
cargo test
cargo build --release

# Demo 1: Agent guardrails
./target/release/kolvyr verify benchmarks/yc_demo/demo1_agent_guardrails_broken.kvr --strict --deny-effect Net --json
./target/release/kolvyr certify benchmarks/yc_demo/demo1_agent_guardrails.kvr --strict --require-pure --deny-effect Net --deny-effect FileSystem -o demo1.proof.json

# Demo 2: NaN-proof Selective-SSM + Softmax/Sinkhorn
./target/release/kolvyr build benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr --shared --release --verified --emit-python -o benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.dll
./target/release/kolvyr certify benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr --strict --require-pure --artifact benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.dll -o demo2.proof.json
python3 benchmarks/yc_demo/bench_demo2.py

# Demo 3: 2M-particle verified SoA sweep + CUDA .cu
./target/release/kolvyr build benchmarks/yc_demo/demo3_verified_particles.kvr --shared --release --verified --emit-python -o benchmarks/yc_demo/demo3_verified_particles.dll
./target/release/kolvyr emit-cuda benchmarks/yc_demo/demo3_verified_particles.kvr -o benchmarks/yc_demo/demo3_verified_particles.cu
python3 benchmarks/yc_demo/bench_demo3.py
```
