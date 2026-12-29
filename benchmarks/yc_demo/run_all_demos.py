"""One-command runner for all 3 Kolvyr v0.3 YC Demo Suites.

Run from repo root:
    python benchmarks/yc_demo/run_all_demos.py
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
EXE = ROOT / "target" / "release" / ("kolvyr.exe" if os.name == "nt" else "kolvyr")
LIB_EXT = ".dll" if os.name == "nt" else ".so"


def run_cmd(args: list[str], allow_fail: bool = False) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(args, capture_output=True, text=True, cwd=str(ROOT))
    if not allow_fail and res.returncode != 0:
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(args)}\n{res.stdout}\n{res.stderr}")
    return res


def cleanup_generated() -> None:
    patterns = ["*.dll", "*.so", "*_kolvyr.py", "*.h", "*.cu", "*.proof.json"]
    for pat in patterns:
        for p in HERE.glob(pat):
            p.unlink(missing_ok=True)
    pycache = HERE / "__pycache__"
    if pycache.exists():
        shutil.rmtree(pycache, ignore_errors=True)


def main() -> None:
    if not EXE.exists():
        raise FileNotFoundError(f"Missing `{EXE}`. Run `cargo build --release` first.")

    cleanup_generated()
    try:
        # ------------------------------------------------------------------
        # Demo 1: AI-Agent Guardrails (E0406 + E0801 -> Certified Pure)
        # ------------------------------------------------------------------
        print("=" * 72)
        print("DEMO 1: AI-Agent Guardrails (--deny-effect Net + E0801 -> Certified)")
        print("=" * 72)
        broken = str(HERE / "demo1_agent_guardrails_broken.kvr")
        fixed = str(HERE / "demo1_agent_guardrails.kvr")

        r_deny = run_cmd([str(EXE), "verify", broken, "--strict", "--deny-effect", "Net", "--json"], allow_fail=True)
        j_deny = json.loads(r_deny.stdout)
        assert not j_deny["ok"] and j_deny["diagnostics"][0]["code"] == "E0406"
        print(f"[BLOCKED] {j_deny['diagnostics'][0]['code']}: {j_deny['diagnostics'][0]['message']}")
        print(f"          repair_hint: {j_deny['diagnostics'][0]['repair_hint']}")

        r_bug = run_cmd([str(EXE), "verify", broken, "--strict", "--json"], allow_fail=True)
        j_bug = json.loads(r_bug.stdout)
        e801 = next(d for d in j_bug["diagnostics"] if d["code"] == "E0801")
        print(f"[CAUGHT]  {e801['code']}: {e801['message']}")
        print(f"          {e801['note']}")

        cert1 = HERE / "demo1.proof.json"
        r_cert1 = run_cmd([
            str(EXE), "certify", fixed,
            "--strict", "--require-pure", "--deny-effect", "Net", "--deny-effect", "FileSystem",
            "-o", str(cert1),
        ])
        print(f"[PASSED]  {r_cert1.stdout.strip()}")

        # ------------------------------------------------------------------
        # Demo 2: NaN-Proof Selective-SSM + Stable Softmax/Sinkhorn (Z3 + Python)
        # ------------------------------------------------------------------
        print("\n" + "=" * 72)
        print("DEMO 2: NaN-Proof Selective-SSM + Softmax/Sinkhorn (Z3 + Python FFI)")
        print("=" * 72)
        dll2 = HERE / f"demo2_nan_proof_ssm_softmax{LIB_EXT}"
        cert2 = HERE / "demo2.proof.json"
        src2 = str(HERE / "demo2_nan_proof_ssm_softmax.kvr")

        r_b2 = run_cmd([str(EXE), "build", src2, "--shared", "--release", "--verified", "--emit-python", "-o", str(dll2)])
        print(r_b2.stdout.strip())
        r_c2 = run_cmd([str(EXE), "certify", src2, "--strict", "--require-pure", "--artifact", str(dll2), "-o", str(cert2)])
        print(r_c2.stdout.strip())

        c2_json = json.loads(cert2.read_text(encoding="utf-8"))
        z3_obs = [
            ob["id"]
            for fn in c2_json["verification"]["functions"]
            for ob in fn["obligations"]
            if ob["engine"] == "z3"
        ]
        print(f"Z3-discharged obligations: {z3_obs}")
        r_p2 = run_cmd([sys.executable, str(HERE / "bench_demo2.py")])
        print(r_p2.stdout.strip())

        # ------------------------------------------------------------------
        # Demo 3: 2M-Particle Verified SoA Sweep + CUDA .cu Hot-Column Check
        # ------------------------------------------------------------------
        print("\n" + "=" * 72)
        print("DEMO 3: 2M-Particle Verified SoA Sweep (Python .dll + CUDA .cu)")
        print("=" * 72)
        dll3 = HERE / f"demo3_verified_particles{LIB_EXT}"
        cu3 = HERE / "demo3_verified_particles.cu"
        cert3 = HERE / "demo3.proof.json"
        src3 = str(HERE / "demo3_verified_particles.kvr")

        r_b3 = run_cmd([str(EXE), "build", src3, "--shared", "--release", "--verified", "--emit-python", "-o", str(dll3)])
        print(r_b3.stdout.strip())
        r_cu3 = run_cmd([str(EXE), "emit-cuda", src3, "-o", str(cu3)])
        print(r_cu3.stdout.strip())
        r_c3 = run_cmd([str(EXE), "certify", src3, "--strict", "--require-pure", "--artifact", str(dll3), "-o", str(cert3)])
        print(r_c3.stdout.strip())
        r_p3 = run_cmd([sys.executable, str(HERE / "bench_demo3.py")])
        print(r_p3.stdout.strip())

        print("\n" + "=" * 72)
        print("ALL 3 YC DEMOS PASSED CLEANLY!")
        print("=" * 72)
    finally:
        cleanup_generated()


if __name__ == "__main__":
    _ = tempfile.gettempdir()
    main()
