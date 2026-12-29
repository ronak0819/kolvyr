use crate::ast::*;
use crate::sema::{CapabilityReport, TypeEnv};
use std::fmt::Write;

pub fn exported_fns(program: &Program) -> Vec<&FnDef> {
    program
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Fn(f) if f.is_export && f.receiver.is_none() => Some(f),
            _ => None,
        })
        .collect()
}

fn c_scalar(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 => "int64_t",
        TypeExpr::U64 => "uint64_t",
        TypeExpr::I32 => "int32_t",
        TypeExpr::U32 => "uint32_t",
        TypeExpr::F64 => "double",
        TypeExpr::F32 => "float",
        TypeExpr::Bool => "bool",
        TypeExpr::Void => "void",
        _ => "double",
    }
}

fn py_ctype(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 => "ctypes.c_int64",
        TypeExpr::U64 => "ctypes.c_uint64",
        TypeExpr::I32 => "ctypes.c_int32",
        TypeExpr::U32 => "ctypes.c_uint32",
        TypeExpr::F64 => "ctypes.c_double",
        TypeExpr::F32 => "ctypes.c_float",
        TypeExpr::Bool => "ctypes.c_bool",
        TypeExpr::Void => "None",
        _ => "ctypes.c_double",
    }
}

fn py_typecode(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 => "q",
        TypeExpr::U64 => "Q",
        TypeExpr::I32 => "i",
        TypeExpr::U32 => "I",
        TypeExpr::F64 => "d",
        TypeExpr::F32 => "f",
        _ => "d",
    }
}

fn mangle_elem(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 => "i64",
        TypeExpr::U64 => "u64",
        TypeExpr::I32 => "i32",
        TypeExpr::U32 => "u32",
        TypeExpr::F64 => "f64",
        TypeExpr::F32 => "f32",
        TypeExpr::Bool => "bool",
        _ => "f64",
    }
}

fn c_abi_params(f: &FnDef, env: &TypeEnv) -> Vec<String> {
    let mut out = Vec::new();
    for p in &f.params {
        let is_const = p.mode != ParamMode::Mut;
        let q = if is_const { "const " } else { "" };
        match &p.ty {
            TypeExpr::Vec(inner) => {
                out.push(format!("{}{}* {}_ptr", q, c_scalar(inner), p.name));
                out.push(format!("int64_t {}_len", p.name));
            }
            TypeExpr::Table(inner) => {
                if let TypeExpr::Named(sname) = inner.as_ref() {
                    if let Some(sinfo) = env.structs.get(sname) {
                        for (fname, fty) in &sinfo.fields {
                            out.push(format!("{}{}* {}_{}", q, c_scalar(fty), p.name, fname));
                        }
                    }
                }
                out.push(format!("int64_t {}_len", p.name));
            }
            other => {
                out.push(format!("{} {}", c_scalar(other), p.name));
            }
        }
    }
    out
}

/// Emits C ABI `dllexport` wrappers appended to the generated C file in `--shared` mode.
pub fn emit_c_exports(program: &Program, env: &TypeEnv) -> String {
    let mut out = String::new();
    let fns = exported_fns(program);
    if fns.is_empty() {
        return out;
    }
    out.push_str("\n/* === Kolvyr v0.3 Exported C ABI Wrappers === */\n");
    out.push_str("#ifdef _WIN32\n#define KOLVYR_EXPORT __declspec(dllexport)\n#else\n#define KOLVYR_EXPORT __attribute__((visibility(\"default\")))\n#endif\n\n");

    for f in fns {
        let abi_params = c_abi_params(f, env);
        let plist = if abi_params.is_empty() { "void".into() } else { abi_params.join(", ") };
        let ret_c = c_scalar(&f.ret);
        let _ = writeln!(out, "KOLVYR_EXPORT {} kolvyr_{}({}) {{", ret_c, f.name, plist);

        let mut call_args = Vec::new();
        for p in &f.params {
            match &p.ty {
                TypeExpr::Vec(inner) => {
                    let m = mangle_elem(inner);
                    let ct = c_scalar(inner);
                    let _ = writeln!(
                        out,
                        "    Vec_{m} _ffi_{n} = {{ ({ct}*){n}_ptr, (size_t){n}_len, (size_t){n}_len }};",
                        m = m,
                        n = p.name,
                        ct = ct
                    );
                    call_args.push(format!("&_ffi_{}", p.name));
                }
                TypeExpr::Table(inner) => {
                    if let TypeExpr::Named(sname) = inner.as_ref() {
                        if let Some(sinfo) = env.structs.get(sname) {
                            let mut fields_init = Vec::new();
                            for (fname, fty) in &sinfo.fields {
                                let ct = c_scalar(fty);
                                fields_init.push(format!(".{} = ({}*){}_{}", fname, ct, p.name, fname));
                            }
                            fields_init.push(format!(".len = (size_t){}_len", p.name));
                            fields_init.push(format!(".cap = (size_t){}_len", p.name));
                            let _ = writeln!(
                                out,
                                "    Tbl_{s} _ffi_{n} = {{ {init} }};",
                                s = sname,
                                n = p.name,
                                init = fields_init.join(", ")
                            );
                            call_args.push(format!("&_ffi_{}", p.name));
                        }
                    }
                }
                _ => {
                    call_args.push(p.name.clone());
                }
            }
        }

        let internal_name = if f.name == "main" {
            "fn_kolvyr_main".to_string()
        } else {
            format!("fn_u_{}", f.name)
        };
        if f.ret == TypeExpr::Void {
            let _ = writeln!(out, "    {}({});", internal_name, call_args.join(", "));
        } else {
            let _ = writeln!(out, "    return {}({});", internal_name, call_args.join(", "));
        }
        let _ = writeln!(out, "}}\n");
    }
    out
}

/// Emits a clean C/C++ header (`<name>.h`) describing the exported Kolvyr ABI.
pub fn emit_c_header(
    program: &Program,
    env: &TypeEnv,
    lib_stem: &str,
    verified: bool,
    caps: &CapabilityReport,
) -> String {
    let mut out = String::new();
    let badge = if verified {
        "VERIFIED (kolvyr verify --strict passed 100%, checks elided)"
    } else {
        "UNVERIFIED (runtime checks active)"
    };
    let needs = if caps.needs.is_empty() { "none".into() } else { caps.needs.join(", ") };
    let _ = writeln!(out, "/* Kolvyr v0.3 C ABI Header: {}", lib_stem);
    let _ = writeln!(out, " * Proof status: {}", badge);
    let _ = writeln!(out, " * Capabilities: pure={} | needs=[{}]", caps.pure, needs);
    let _ = writeln!(out, " */");
    out.push_str("#pragma once\n#include <stdint.h>\n#include <stdbool.h>\n\n");
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n");

    for f in exported_fns(program) {
        let abi_params = c_abi_params(f, env);
        let plist = if abi_params.is_empty() { "void".into() } else { abi_params.join(", ") };
        if f.is_pure {
            let _ = writeln!(out, "/* pure */");
        }
        let _ = writeln!(out, "{} kolvyr_{}({});", c_scalar(&f.ret), f.name, plist);
    }

    out.push_str("\n#ifdef __cplusplus\n}\n#endif\n");
    out
}

/// Emits a zero-dependency Python 3 `ctypes` wrapper (`<name>_kolvyr.py`).
pub fn emit_python_wrapper(
    program: &Program,
    env: &TypeEnv,
    lib_filename: &str,
    verified: bool,
    caps: &CapabilityReport,
) -> String {
    let mut out = String::new();
    let badge = if verified {
        "VERIFIED — kolvyr verify --strict passed 100% (bounds & contract checks elided)"
    } else {
        "UNVERIFIED — runtime contract & bounds checks active"
    };
    let needs = if caps.needs.is_empty() { "none".into() } else { caps.needs.join(", ") };

    let _ = write!(
        out,
        r#""""Auto-generated zero-dependency Python ctypes wrapper for Kolvyr v0.3.

Library:      {lib_filename}
Proof badge:  {badge}
Capabilities: pure={pure} | needs=[{needs}]
"""
from __future__ import annotations

import array
import ctypes
from pathlib import Path
from typing import Any, Tuple

_LIB_PATH = Path(__file__).resolve().parent / "{lib_filename}"
_LIB = ctypes.CDLL(str(_LIB_PATH))


def _as_typed_ptr(buf: Any, ctype: Any, typecode: str) -> Tuple[Any, int, Any]:
    """Return (ctypes_ptr, length, keepalive_owner) without copying for array/ctypes/NumPy buffers."""
    if hasattr(buf, "ctypes") and hasattr(buf, "shape"):
        # NumPy ndarray fast zero-copy path
        ptr = ctypes.cast(int(buf.ctypes.data), ctypes.POINTER(ctype))
        return ptr, int(buf.size), buf
    if isinstance(buf, ctypes.Array):
        return ctypes.cast(buf, ctypes.POINTER(ctype)), len(buf), buf
    if isinstance(buf, array.array):
        addr, n = buf.buffer_info()
        return ctypes.cast(addr, ctypes.POINTER(ctype)), n, buf
    # Python list/tuple fallback
    n = len(buf)
    arr = (ctype * n)(*buf)
    return ctypes.cast(arr, ctypes.POINTER(ctype)), n, arr


"#,
        lib_filename = lib_filename,
        badge = badge,
        pure = caps.pure,
        needs = needs
    );

    for f in exported_fns(program) {
        // Set argtypes & restype
        let mut argtypes = Vec::new();
        let mut py_params = Vec::new();
        let mut body_lines = Vec::new();
        let mut call_args = Vec::new();
        let mut doc_lines = Vec::new();

        if f.is_pure {
            doc_lines.push("    Pure function: zero side effects, zero I/O, zero network.".to_string());
        }
        if !f.requires.is_empty() {
            doc_lines.push(format!("    Preconditions: {} `requires` clause(s) (verified at compile time when built with --verified).", f.requires.len()));
        }
        if !f.ensures.is_empty() {
            doc_lines.push(format!("    Postconditions: {} `ensures` clause(s).", f.ensures.len()));
        }

        for p in &f.params {
            match &p.ty {
                TypeExpr::Vec(inner) => {
                    let ct = py_ctype(inner);
                    let tc = py_typecode(inner);
                    argtypes.push(format!("ctypes.POINTER({})", ct));
                    argtypes.push("ctypes.c_int64".into());
                    py_params.push(format!("{}: Any", p.name));
                    body_lines.push(format!(
                        "    _{n}_ptr, _{n}_len, _{n}_keep = _as_typed_ptr({n}, {ct}, \"{tc}\")",
                        n = p.name,
                        ct = ct,
                        tc = tc
                    ));
                    call_args.push(format!("_{}_ptr", p.name));
                    call_args.push(format!("_{}_len", p.name));
                }
                TypeExpr::Table(inner) => {
                    if let TypeExpr::Named(sname) = inner.as_ref() {
                        if let Some(sinfo) = env.structs.get(sname) {
                            let mut col_names = Vec::new();
                            for (fname, fty) in &sinfo.fields {
                                let ct = py_ctype(fty);
                                let tc = py_typecode(fty);
                                argtypes.push(format!("ctypes.POINTER({})", ct));
                                let py_arg = format!("{}_{}", p.name, fname);
                                py_params.push(format!("{}: Any", py_arg));
                                col_names.push(py_arg.clone());
                                body_lines.push(format!(
                                    "    _{a}_ptr, _{a}_len, _{a}_keep = _as_typed_ptr({a}, {ct}, \"{tc}\")",
                                    a = py_arg,
                                    ct = ct,
                                    tc = tc
                                ));
                                call_args.push(format!("_{}_ptr", py_arg));
                            }
                            argtypes.push("ctypes.c_int64".into());
                            if let Some(first) = col_names.first() {
                                body_lines.push(format!("    _{n}_len = _{f}_len", n = p.name, f = first));
                                for other in col_names.iter().skip(1) {
                                    body_lines.push(format!(
                                        "    if _{o}_len != _{n}_len: raise ValueError(\"mismatched column length for {o}\")",
                                        o = other,
                                        n = p.name
                                    ));
                                }
                            } else {
                                body_lines.push(format!("    _{n}_len = 0", n = p.name));
                            }
                            call_args.push(format!("_{}_len", p.name));
                        }
                    }
                }
                other => {
                    let ct = py_ctype(other);
                    argtypes.push(ct.into());
                    let py_ann = match other {
                        TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32 => "int",
                        TypeExpr::F64 | TypeExpr::F32 => "float",
                        TypeExpr::Bool => "bool",
                        _ => "Any",
                    };
                    py_params.push(format!("{}: {}", p.name, py_ann));
                    call_args.push(p.name.clone());
                }
            }
        }

        let py_ret = match &f.ret {
            TypeExpr::Void => "None",
            TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32 => "int",
            TypeExpr::F64 | TypeExpr::F32 => "float",
            TypeExpr::Bool => "bool",
            _ => "Any",
        };
        let _ = writeln!(out, "_LIB.kolvyr_{}.argtypes = [{}]", f.name, argtypes.join(", "));
        let _ = writeln!(out, "_LIB.kolvyr_{}.restype = {}", f.name, py_ctype(&f.ret));
        let _ = writeln!(
            out,
            "def {}({}) -> {}:",
            f.name,
            py_params.join(", "),
            py_ret
        );
        if doc_lines.is_empty() {
            let _ = writeln!(out, "    \"\"\"Kolvyr exported kernel `{}`.\"\"\"", f.name);
        } else {
            let _ = writeln!(out, "    \"\"\"Kolvyr exported kernel `{}`.\n\n{}\n    \"\"\"", f.name, doc_lines.join("\n"));
        }
        for bl in body_lines {
            let _ = writeln!(out, "{}", bl);
        }
        if f.ret == TypeExpr::Void {
            let _ = writeln!(out, "    _LIB.kolvyr_{}({})", f.name, call_args.join(", "));
        } else {
            let _ = writeln!(out, "    return _LIB.kolvyr_{}({})", f.name, call_args.join(", "));
        }
        out.push('\n');
    }

    out
}
