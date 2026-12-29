"""YC Demo 2 Benchmark: NaN-proof Selective-SSM + Stable Softmax / Sinkhorn (.dll vs Python 3.13)."""
import array
import math
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import demo2_nan_proof_ssm_softmax_kolvyr as kv


def main() -> None:
    # 1. Verify untrusted FFI boundary guard rejects eps <= 0.0 with ValueError
    try:
        kv.stable_softmax_prob(0.0, 1.0, 2.0, 0.0)
        raise AssertionError("Expected ValueError for eps == 0.0!")
    except ValueError as e:
        print(f"Boundary guard OK: {e}")

    # 2. Verify stable_softmax_prob stays strictly in [0.0, 1.0]
    for x in [-10.0, -1.0, 0.0, 2.0]:
        p = kv.stable_softmax_prob(x, 2.0, 3.5, 1e-6)
        assert 0.0 <= p <= 1.0 and math.isfinite(p), f"bad prob: {p}"

    # 3. Verify Sinkhorn row normalization
    row = array.array("d", [1.0, 2.0, 3.0, 4.0])
    kv.sinkhorn_row_norm(row, 10.0, 1e-9)
    assert math.isclose(sum(row), 1.0, rel_tol=1e-7), f"row sum mismatch: {sum(row)}"

    # 4. Benchmark 500,000-slot Selective-SSM + Softmax sweep (5 steps = 2.5M updates)
    n = 500_000
    steps = 5
    eps = 1e-6
    denom = 4.0

    h = array.array("d", [0.25]) * n
    a_gate = array.array("d", [0.8]) * n
    b_inp = array.array("d", [0.5]) * n
    decay = array.array("d", [0.2]) * n
    logit = array.array("d", [-0.5]) * n
    prob = array.array("d", [0.0]) * n

    # Warmup
    kv.ssm_step_and_norm(h, a_gate, b_inp, decay, logit, prob, eps, denom)

    h = array.array("d", [0.25]) * n
    t0 = time.perf_counter()
    for _ in range(steps):
        kv.ssm_step_and_norm(h, a_gate, b_inp, decay, logit, prob, eps, denom)
    kv_ms = (time.perf_counter() - t0) * 1000.0
    assert math.isfinite(h[0]) and math.isfinite(prob[0])

    # Pure Python comparison
    h_py = [0.25] * n
    a_py = [0.8] * n
    b_py = [0.5] * n
    d_py = [0.2] * n
    l_py = [-0.5] * n
    p_py = [0.0] * n
    t1 = time.perf_counter()
    for _ in range(steps):
        for i in range(n):
            h_py[i] = h_py[i] * math.exp(-d_py[i]) + a_py[i] * b_py[i]
            p_py[i] = math.exp(l_py[i]) / (denom + eps)
    py_ms = (time.perf_counter() - t1) * 1000.0

    assert math.isclose(h[0], h_py[0], rel_tol=1e-9), f"h mismatch: {h[0]} vs {h_py[0]}"
    assert math.isclose(prob[0], p_py[0], rel_tol=1e-9), f"prob mismatch: {prob[0]} vs {p_py[0]}"

    print(f"Python version:     {sys.version.split()[0]}")
    print(f"Workload:           {n:,} SSM slots x {steps} steps ({n * steps:,} updates)")
    print(f"Pure Python:        {py_ms:.2f} ms")
    print(f"Kolvyr verified:    {kv_ms:.2f} ms (AVX2+OpenMP .dll, checks elided)")
    print(f"Speedup:            {py_ms / kv_ms:.1f}x faster")
    print(f"Checksums:          h[0]={h[0]:.6f} prob[0]={prob[0]:.6f} (OK)")


if __name__ == "__main__":
    main()
