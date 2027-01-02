"""Zero-syntax `@kolvyr.shield` Python decorator backed by Kolvyr v0.6."""
from __future__ import annotations

import array
import base64
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import urllib.error
import urllib.request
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
        "Could not locate `kolvyr` compiler binary. Build it with `cargo build --release`, "
        "set KOLVYR_BIN=/path/to/kolvyr, or pass cloud='https://...' to @kolvyr.shield."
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


def _cloud_post(cloud_url: str, route: str, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    url = cloud_url.rstrip("/") + route
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", errors="replace")
        try:
            return e.code, json.loads(raw)
        except json.JSONDecodeError:
            return e.code, {"ok": False, "error": raw}


def _raise_verification_error(fn_name: str, v_data: dict[str, Any], kvr_source: str, fallback: str = "") -> None:
    diags = v_data.get("diagnostics", [])
    first = diags[0] if diags else {}
    code = first.get("code")
    hint = first.get("repair_hint")
    msg = first.get("message") or v_data.get("error") or fallback
    cex = None
    for fn_rep in v_data.get("functions", []):
        for ob in fn_rep.get("obligations", []):
            if ob.get("counterexample"):
                cex = ob["counterexample"]
                break
    full_msg = f"Kolvyr shield rejected `{fn_name}` [{code or 'ERR'}]: {msg}"
    if hint:
        full_msg += f"\n  repair_hint: {hint}"
    raise VerificationError(
        full_msg,
        code=code,
        diagnostics=diags,
        counterexample=cex,
        repair_hint=hint,
        kvr_source=kvr_source,
    )


def explain(fn: Callable[..., Any], *, markdown: bool = False) -> str:
    """Return the 5-line Proof Receipt (or Shields.io PR badge Markdown) for a `@kolvyr.shield` function."""
    if markdown and hasattr(fn, "pr_badge"):
        return str(getattr(fn, "pr_badge"))
    if hasattr(fn, "receipt"):
        return str(getattr(fn, "receipt"))
    cert_path = getattr(fn, "cert_path", None)
    if not cert_path:
        raise ValueError(f"`{fn}` is not a @kolvyr.shield-decorated function")
    kolvyr_bin = find_kolvyr_bin()
    cmd = [str(kolvyr_bin), "explain", str(cert_path)]
    if markdown:
        cmd.append("--markdown")
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"kolvyr explain failed:\n{res.stdout}\n{res.stderr}")
    return res.stdout


def shield(
    *,
    requires: list[str] | None = None,
    ensures: list[str] | None = None,
    invariants: list[str] | None = None,
    rules: list[str] | None = None,
    auto_spec: bool = False,
    fp_strict: bool = False,
    cloud: str | None = None,
    deny: list[str] | None = None,
    pure: bool = True,
    strict: bool = True,
    cache_dir: str | Path | None = None,
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """Verify, capability-sandbox, and compile a Python function into native AVX2/OpenMP or Cloud Wasm.

    Supports:
    - Plain-English rules (`rules=["eps must be positive", "result between 0 and 1", "no network"]`)
    - Automatic contract synthesis (`auto_spec=True`)
    - IEEE-754 `QF_FP` strict mode (`fp_strict=True`)
    - Zero-setup cloud mode (`cloud="http://..."` or `"https://..."`) with no local binary required.
    """
    deny_list = sorted(set(deny or []))
    req_list = list(requires or [])
    ens_list = list(ensures or [])
    inv_list = list(invariants or [])
    rule_list = list(rules or [])

    def decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        tr = transpile_function(
            fn,
            requires=req_list,
            ensures=ens_list,
            invariants=inv_list,
            pure=pure,
        )

        # Zero-setup Cloud mode: no local kolvyr, gcc, or Z3 binary needed!
        if cloud:
            kvr_source = tr.kvr_source
            effective_pure = pure
            effective_deny = list(deny_list)

            if rule_list or auto_spec:
                s_status, s_data = _cloud_post(
                    cloud,
                    "/v1/spec",
                    {"code": kvr_source, "rules": rule_list},
                )
                if s_status == 200 and s_data.get("patched_source"):
                    kvr_source = s_data["patched_source"]
                    hints = s_data.get("policy_hints", {})
                    if hints.get("require_pure"):
                        effective_pure = True
                    for d in hints.get("deny_effects", []):
                        if d not in effective_deny:
                            effective_deny.append(d)
                    effective_deny.sort()

            v_status, v_data = _cloud_post(
                cloud,
                "/v1/verify",
                {
                    "code": kvr_source,
                    "strict": strict,
                    "fp_strict": fp_strict,
                    "require_pure": effective_pure,
                    "deny_effects": effective_deny,
                },
            )
            if v_status >= 400 or not v_data.get("ok", False):
                _raise_verification_error(tr.fn_name, v_data, kvr_source)

            c_status, c_data = _cloud_post(
                cloud,
                "/v1/compile/wasm",
                {
                    "code": kvr_source,
                    "name": tr.fn_name,
                    "strict": strict,
                    "fp_strict": fp_strict,
                    "require_pure": effective_pure,
                    "deny_effects": effective_deny,
                    "emit_ts": True,
                },
            )
            if c_status >= 400 or not c_data.get("ok", False):
                _raise_verification_error(tr.fn_name, c_data, kvr_source)

            wasm_bytes = base64.b64decode(c_data["wasm_base64"])
            receipt_lines = c_data.get("receipt_lines", [])
            receipt_text = "\n".join(receipt_lines) + ("\n" if receipt_lines else "")

            def cloud_wrapped(*args: Any, **kwargs: Any) -> Any:
                return fn(*args, **kwargs)

            cloud_wrapped.__name__ = fn.__name__
            cloud_wrapped.__doc__ = fn.__doc__
            cloud_wrapped.__wrapped__ = fn
            cloud_wrapped.verified = True  # type: ignore[attr-defined]
            cloud_wrapped.cloud_verified = True  # type: ignore[attr-defined]
            cloud_wrapped.cache_hit = False  # type: ignore[attr-defined]
            cloud_wrapped.wasm_bytes = wasm_bytes  # type: ignore[attr-defined]
            cloud_wrapped.ts_wrapper = c_data.get("ts_wrapper")  # type: ignore[attr-defined]
            cloud_wrapped.proof_cert = c_data.get("proof_cert")  # type: ignore[attr-defined]
            cloud_wrapped.receipt = receipt_text  # type: ignore[attr-defined]
            cloud_wrapped.pr_badge = c_data.get("pr_badge", "")  # type: ignore[attr-defined]
            cloud_wrapped.kvr_source = kvr_source  # type: ignore[attr-defined]
            return cloud_wrapped

        # Local compiler mode
        kolvyr_bin = find_kolvyr_bin()

        key_material = json.dumps(
            {
                "kvr": tr.kvr_source,
                "rules": rule_list,
                "auto_spec": auto_spec,
                "strict": strict,
                "fp_strict": fp_strict,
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
        receipt_path = work_dir / f"{stem}.receipt.txt"
        badge_path = work_dir / f"{stem}.badge.md"

        effective_pure = pure
        effective_deny = list(deny_list)

        cache_hit = (
            lib_path.exists()
            and wrapper_path.exists()
            and cert_path.exists()
            and receipt_path.exists()
            and badge_path.exists()
        )
        if not cache_hit:
            kvr_source = tr.kvr_source
            kvr_path.write_text(kvr_source, encoding="utf-8")

            if rule_list or auto_spec:
                s_cmd = [str(kolvyr_bin), "spec", str(kvr_path), "--json"]
                for r in rule_list:
                    s_cmd.extend(["--rule", r])
                s_res = subprocess.run(s_cmd, capture_output=True, text=True)
                if s_res.returncode == 0 and s_res.stdout.strip():
                    s_data = json.loads(s_res.stdout)
                    patched = s_data.get("patched_source")
                    if patched:
                        kvr_source = patched
                        kvr_path.write_text(kvr_source, encoding="utf-8")
                    hints = s_data.get("policy_hints", {})
                    if hints.get("require_pure"):
                        effective_pure = True
                    for d in hints.get("deny_effects", []):
                        if d not in effective_deny:
                            effective_deny.append(d)
                    effective_deny.sort()

            policy_flags: list[str] = []
            if effective_pure:
                policy_flags.append("--require-pure")
            if fp_strict:
                policy_flags.append("--fp-strict")
            for svc in effective_deny:
                policy_flags.extend(["--deny-effect", svc])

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
                _raise_verification_error(
                    tr.fn_name,
                    v_data,
                    kvr_source,
                    fallback=v_res.stderr.strip() or v_res.stdout.strip(),
                )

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

            e_cmd = [str(kolvyr_bin), "explain", str(cert_path)]
            e_res = subprocess.run(e_cmd, capture_output=True, text=True)
            m_res = subprocess.run(e_cmd + ["--markdown"], capture_output=True, text=True)
            receipt_text = e_res.stdout if e_res.returncode == 0 else ""
            badge_text = m_res.stdout if m_res.returncode == 0 else ""
            receipt_path.write_text(receipt_text, encoding="utf-8")
            badge_path.write_text(badge_text, encoding="utf-8")
        else:
            kvr_source = kvr_path.read_text(encoding="utf-8") if kvr_path.exists() else tr.kvr_source
            receipt_text = receipt_path.read_text(encoding="utf-8")
            badge_text = badge_path.read_text(encoding="utf-8")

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
        wrapped.cloud_verified = False  # type: ignore[attr-defined]
        wrapped.cache_hit = cache_hit  # type: ignore[attr-defined]
        wrapped.proof_cert = cert_data  # type: ignore[attr-defined]
        wrapped.receipt = receipt_text  # type: ignore[attr-defined]
        wrapped.pr_badge = badge_text  # type: ignore[attr-defined]
        wrapped.kvr_source = kvr_source  # type: ignore[attr-defined]
        wrapped.library_path = str(lib_path)  # type: ignore[attr-defined]
        wrapped.cert_path = str(cert_path)  # type: ignore[attr-defined]
        return wrapped

    return decorator
