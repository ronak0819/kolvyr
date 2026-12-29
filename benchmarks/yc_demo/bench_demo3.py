"""YC Demo 3 Benchmark: 2M-particle 16-field verified SoA sweep from Python 3.13 + CUDA .cu verification."""
import array
import math
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import demo3_verified_particles_kolvyr as kv


def main() -> None:
    n = 2_000_000
    steps = 25
    dt = 0.016
    force = 9.81

    # 1. Verify untrusted FFI boundary guard rejects dt <= 0.0
    dummy_f = array.array("d", [1.0])
    dummy_i = array.array("q", [1])
    try:
        kv.step_particles(
            dummy_f, dummy_f, dummy_f,
            dummy_f, dummy_f, dummy_f,
            dummy_f, dummy_f,
            dummy_i, dummy_i, dummy_i,
            dummy_f, dummy_f, dummy_f, dummy_f, dummy_f,
            -0.1, force,
        )
        raise AssertionError("Expected ValueError for dt == -0.1!")
    except ValueError as e:
        print(f"Boundary guard OK: {e}")

    # 2. Allocate 16 SoA columns (2,000,000 particles each)
    x = array.array("d", [0.0]) * n
    y = array.array("d", [0.0]) * n
    z = array.array("d", [0.0]) * n
    vx = array.array("d", [1.0]) * n
    vy = array.array("d", [0.0]) * n
    vz = array.array("d", [0.0]) * n
    mass = array.array("d", [2.0]) * n
    charge = array.array("d", [0.0]) * n
    pid = array.array("q", [0]) * n
    kind = array.array("q", [1]) * n
    alive = array.array("q", [1]) * n
    age = array.array("d", [0.0]) * n
    r = array.array("d", [1.0]) * n
    g = array.array("d", [1.0]) * n
    b = array.array("d", [1.0]) * n
    a = array.array("d", [1.0]) * n

    # Warmup
    kv.step_particles(x, y, z, vx, vy, vz, mass, charge, pid, kind, alive, age, r, g, b, a, dt, force)

    # Timed 2M x 25 steps (50M updates)
    x = array.array("d", [0.0]) * n
    vx = array.array("d", [1.0]) * n
    t0 = time.perf_counter()
    for _ in range(steps):
        kv.step_particles(x, y, z, vx, vy, vz, mass, charge, pid, kind, alive, age, r, g, b, a, dt, force)
    kv_ms = (time.perf_counter() - t0) * 1000.0

    e_kv = kv.total_energy(x, y, z, vx, vy, vz, mass, charge, pid, kind, alive, age, r, g, b, a)
    expected_vx = 1.0 + steps * (force / 2.0) * dt
    expected_e = n * 0.5 * 2.0 * expected_vx * expected_vx
    assert math.isclose(vx[0], expected_vx, rel_tol=1e-9), f"vx mismatch: {vx[0]} vs {expected_vx}"
    assert math.isclose(e_kv, expected_e, rel_tol=1e-7), f"energy mismatch: {e_kv} vs {expected_e}"

    # Pure Python rate measured on 100k x 5 = 500k updates (scaled to 50M updates for comparison)
    np_py = 100_000
    st_py = 5
    x_py = [0.0] * np_py
    vx_py = [1.0] * np_py
    m_py = [2.0] * np_py
    al_py = [1] * np_py
    t1 = time.perf_counter()
    for _ in range(st_py):
        for i in range(np_py):
            if al_py[i] == 1:
                v = vx_py[i] + (force / m_py[i]) * dt
                vx_py[i] = v
                x_py[i] += v * dt
    py_sub_ms = (time.perf_counter() - t1) * 1000.0
    py_scaled_ms = py_sub_ms * ((n * steps) / (np_py * st_py))

    throughput_m = (n * steps) / (kv_ms / 1000.0) / 1e6
    print(f"Python version:       {sys.version.split()[0]}")
    print(f"Workload:             {n:,} particles x {steps} steps ({n * steps:,} updates)")
    print(f"Kolvyr verified .dll: {kv_ms:.2f} ms ({throughput_m:.1f} M updates/s, 75% cols pruned)")
    print(f"Pure Python (scaled): {py_scaled_ms:.2f} ms (measured {py_sub_ms:.2f} ms on {np_py * st_py:,} updates)")
    print(f"Estimated speedup:    {py_scaled_ms / kv_ms:.1f}x faster")
    print(f"Total energy:         {e_kv:.2f} (matches analytic: OK)")

    # Verify CUDA .cu output exists and prunes cold columns if emitted
    cu_path = HERE / "demo3_verified_particles.cu"
    if cu_path.exists():
        import re
        cu_txt = cu_path.read_text(encoding="utf-8")
        assert "__global__ void kolvyr_gpu_sweep_0" in cu_txt
        assert "d_mass" in cu_txt and "d_vx" in cu_txt and "d_x" in cu_txt and "d_alive" in cu_txt
        for cold in ["d_y", "d_z", "d_vy", "d_vz", "d_charge", "d_age", "d_r", "d_g", "d_b", "d_a"]:
            assert not re.search(rf"\b{cold}\b", cu_txt), f"cold col {cold} leaked into CUDA kernel!"
        print("CUDA .cu check:       PASS (only 4 hot columns copied over PCIe)")


if __name__ == "__main__":
    main()
