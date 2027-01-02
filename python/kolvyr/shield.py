"""Zero-syntax `@kolvyr.shield` Python decorator backed by Kolvyr v0.4."""
from __future__ import annotations

import array
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable

from .transpiler import transpile_function


class VerificationError(RuntimeError):
    """Raised when `@kolvyr.shield` rejects a function due to a proof or capability violation."""

    def __init__(
        self,
        message: str,
        *,
        code: str | None = None,
        diagnostics: list[dict[str, Any]] | None = None,
        counterexample: dict[str, Any] | None = None,
        repair_hint: str | None = None,
        kvr_source: str = "",
    ) -> None:
        super().__init__(message)
        self.code = code
        self.diagnostics = diagnostics or []
        self.counterexample = counterexample
        self.repair_hint = repair_hint
        self.kvr_source = kvr_source


def find_kolvyr_bin() -> Path:
    """Locate the `kolvyr` compiler binary (`KOLVYR_BIN`, `PATH`, or repo `target/`)."""
    env_bin = os.environ.get("KOLVYR_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.exists():
            return p

    on_path = shutil.which("kolvyr")
    if on_path:
        return Path(on_path)

    exe_name = "kolvyr.exe" if os.name == "nt" else "kolvyr"
    repo_root = Path(__file__).resolve().parent.parent.parent
    for profile in ("release", "debug"):
        cand = repo_root / "target" / profile / exe_name
        if cand.exists():
            return cand

    raise FileNotFoundError(
        "Could not locate `kolvyr` compiler binary. Build it with `cargo build --release` "
        "or set KOLVYR_BIN=/path/to/kolvyr."
    )


def _lib_ext() -> str:
    return ".dll" if os.name == "nt" else ".so"


def _load_wrapper_module(wrapper_path: Path, mod_name: str) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, str(wrapper_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load generated Kolvyr wrapper `{wrapper_path}`")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def shield(
    *,
    requires: list[str] | None = None,
    ensures: list[str] | None = None,
    invariants: list[str] | None = None,
    deny: list[str] | None = None,
    pure: bool = True,
    strict: bool = True,
    cache_dir: str | Path | None = None,
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Verify, capability-sandbox, and compile a Python function into a native AVX2/OpenMP library.

    Example:
        import kolvyr

        @kolvyr.shield(requires=["eps > 0.0", "x <= max_x", "sum_exp >= 1.0"],
                       ensures=["r >= 0.0 and r <= 1.0"],
                       deny=["Net", "FileSystem"])
        def stable_softmax_prob(x: float, max_x: float, sum_exp: float, eps: float) -> float:
            return math.exp(x - max_x) / (sum_exp + eps)
    """
    deny_list = sorted(set(deny or []))
    req_list = list(requires or [])
    ens_list = list(ensures or [])
    inv_list = list(invariants or [])

    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        tr = transpile_function(
            fn,
            requires=req_list,
            ensures=ens_list,
            invariants=inv_list,
            pure=pure,
        )
        kolvyr_bin = find_kolvyr_bin()

        key_material = json.dumps(
            {
                "kvr": tr.kvr_source,
                "strict": strict,
                "pure": pure,
                "deny": deny_list,
            },
            sort_keys=True,
        ).encode("utf-8")
        digest = hashlib.sha256(key_material).hexdigest()[:12]

        base_cache = Path(cache_dir) if cache_dir is not None else Path.cwd() / ".kolvyr_cache"
        work_dir = base_cache / f"{tr.fn_name}_{digest}"
        work_dir.mkdir(parents=True, exist_ok=True)

        stem = f"{tr.fn_name}_{digest}"
        kvr_path = work_dir / f"{stem}.kvr"
        lib_path = work_dir / f"{stem}{_lib_ext()}"
        wrapper_path = work_dir / f"{stem}_kolvyr.py"
        cert_path = work_dir / f"{stem}.proof.json"

        policy_flags: list[str] = []
        if pure:
            policy_flags.append("--require-pure")
        for svc in deny_list:
            policy_flags.extend(["--deny-effect", svc])

        cache_hit = lib_path.exists() and wrapper_path.exists() and cert_path.exists()
        if not cache_hit:
            kvr_path.write_text(tr.kvr_source, encoding="utf-8")

            # 1. Verify + capability-sandbox in JSON mode
            v_cmd = [str(kolvyr_bin), "verify", str(kvr_path), "--json"]
            if strict:
                v_cmd.append("--strict")
            v_cmd.extend(policy_flags)
            v_res = subprocess.run(v_cmd, capture_output=True, text=True)
            v_data: dict[str, Any] = {}
            if v_res.stdout.strip():
                try:
                    v_data = json.loads(v_res.stdout)
                except json.JSONDecodeError:
                    v_data = {}

            if v_res.returncode != 0 or not v_data.get("ok", False):
                diags = v_data.get("diagnostics", [])
                first = diags[0] if diags else {}
                code = first.get("code")
                hint = first.get("repair_hint")
                msg = first.get("message") or v_res.stderr.strip() or v_res.stdout.strip()
                cex = None
                for fn_rep in v_data.get("functions", []):
                    for ob in fn_rep.get("obligations", []):
                        if ob.get("counterexample"):
                            cex = ob["counterexample"]
                            break
                full_msg = f"Kolvyr shield rejected `{tr.fn_name}` [{code or 'ERR'}]: {msg}"
                if hint:
                    full_msg += f"\n  repair_hint: {hint}"
                raise VerificationError(
                    full_msg,
                    code=code,
                    diagnostics=diags,
                    counterexample=cex,
                    repair_hint=hint,
                    kvr_source=tr.kvr_source,
                )

            # 2. Proof-gate compile native shared library + Python ctypes wrapper
            b_cmd = [
                str(kolvyr_bin),
                "build",
                str(kvr_path),
                "--shared",
                "--release",
                "--verified",
                "--emit-python",
                "-o",
                str(lib_path),
            ]
            b_cmd.extend(policy_flags)
            b_res = subprocess.run(b_cmd, capture_output=True, text=True)
            if b_res.returncode != 0:
                raise RuntimeError(
                    f"Kolvyr build failed for `{tr.fn_name}`:\n{b_res.stdout}\n{b_res.stderr}"
                )

            # 3. Emit SHA-256 verifiable proof certificate
            c_cmd = [
                str(kolvyr_bin),
                "certify",
                str(kvr_path),
                "-o",
                str(cert_path),
                "--artifact",
                str(lib_path),
            ]
            if strict:
                c_cmd.append("--strict")
            c_cmd.extend(policy_flags)
            c_res = subprocess.run(c_cmd, capture_output=True, text=True)
            if c_res.returncode != 0:
                raise RuntimeError(
                    f"Kolvyr certify failed for `{tr.fn_name}`:\n{c_res.stdout}\n{c_res.stderr}"
                )

        cert_data = json.loads(cert_path.read_text(encoding="utf-8"))
        mod = _load_wrapper_module(wrapper_path, f"_kolvyr_shield_{stem}")
        native_fn = getattr(mod, tr.fn_name)
        vec_meta = [(i, p.is_mut, p.typecode) for i, p in enumerate(tr.params) if p.is_vec]

        def wrapped(*args: Any) -> Any:
            if not vec_meta:
                return native_fn(*args)
            call_args = list(args)
            list_syncs: list[tuple[list[Any], array.array[Any]]] = []
            for idx, is_mut, tc in vec_meta:
                if idx < len(call_args) and isinstance(call_args[idx], list):
                    buf = array.array(tc or "d", call_args[idx])
                    if is_mut:
                        list_syncs.append((call_args[idx], buf))
                    call_args[idx] = buf
            res = native_fn(*call_args)
            for orig, buf in list_syncs:
                orig[:] = buf
            return res

        wrapped.__name__ = fn.__name__
        wrapped.__doc__ = fn.__doc__
        wrapped.__wrapped__ = fn
        wrapped.verified = True  # type: ignore[attr-defined]
        wrapped.cache_hit = cache_hit  # type: ignore[attr-defined]
        wrapped.proof_cert = cert_data  # type: ignore[attr-defined]
        wrapped.kvr_source = tr.kvr_source  # type: ignore[attr-defined]
        wrapped.library_path = str(lib_path)  # type: ignore[attr-defined]
        wrapped.cert_path = str(cert_path)  # type: ignore[attr-defined]
        return wrapped

    return decorator
