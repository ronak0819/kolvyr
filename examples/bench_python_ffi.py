"""Benchmark: Verified Kolvyr v0.3 AVX2+OpenMP .dll vs pure Python on 1,000,000 bodies.

Build first:
    kolvyr build examples/python_ffi_kernel.kvr --shared --release --verified --emit-python -o examples/python_ffi_kernel.dll
Run:
    python examples/bench_python_ffi.py
"""
import array
import math
import time
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import python_ffi_kernel_kolvyr as kv


def main() -> None:
    n = 1_000_000
    dt = 0.016

    # Correctness sanity check on small buffers
    xs = array.array("d", [1.0, 2.0, 3.0, 4.0])
    kv.scale_add(xs, 2.0, 0.5)
    assert [round(v, 6) for v in xs] == [2.5, 4.5, 6.5, 8.5], f"scale_add mismatch: {list(xs)}"
    assert math.isclose(kv.safe_div_f64(15.0, 3.0), 5.0), "safe_div_f64 mismatch"

    # Allocate 1,000,000-element contiguous double columns
    x_kv = array.array("d", [0.0]) * n
    vx_kv = array.array("d", [1.0]) * n
    fx_kv = array.array("d", [4.0]) * n
    mass_kv = array.array("d", [2.0]) * n

    # Warmup call
    kv.integrate_bodies(x_kv, vx_kv, fx_kv, mass_kv, dt)

    # Reset & time Kolvyr AVX2+OpenMP verified .dll
    x_kv = array.array("d", [0.0]) * n
    vx_kv = array.array("d", [1.0]) * n
    steps = 10
    t0 = time.perf_counter()
    for _ in range(steps):
        kv.integrate_bodies(x_kv, vx_kv, fx_kv, mass_kv, dt)
    kv_ms = (time.perf_counter() - t0) * 1000.0
    ke_kv = kv.kinetic_energy(x_kv, vx_kv, fx_kv, mass_kv)

    # Time pure Python loop (same 1,000,000 elements x 10 steps)
    x_py = [0.0] * n
    vx_py = [1.0] * n
    fx_py = [4.0] * n
    mass_py = [2.0] * n

    t1 = time.perf_counter()
    for _ in range(steps):
        for i in range(n):
            v = vx_py[i] + (fx_py[i] / mass_py[i]) * dt
            vx_py[i] = v
            x_py[i] += v * dt
    py_ms = (time.perf_counter() - t1) * 1000.0
    ke_py = sum(0.5 * mass_py[i] * vx_py[i] * vx_py[i] for i in range(n))

    assert math.isclose(x_kv[0], x_py[0], rel_tol=1e-9), f"x mismatch: {x_kv[0]} vs {x_py[0]}"
    assert math.isclose(ke_kv, ke_py, rel_tol=1e-7), f"ke mismatch: {ke_kv} vs {ke_py}"

    speedup = py_ms / kv_ms
    print(f"Python version:       {sys.version.split()[0]}")
    print(f"Workload:             {n:,} bodies x {steps} steps ({n * steps:,} updates)")
    print(f"Pure Python:          {py_ms:.2f} ms")
    print(f"Kolvyr AVX2+OpenMP:   {kv_ms:.2f} ms (verified .dll, checks elided)")
    print(f"Speedup:              {speedup:.1f}x faster")
    print(f"Checksum (KE):        {ke_kv:.2f} (matches Python: OK)")


if __name__ == "__main__":
    main()
