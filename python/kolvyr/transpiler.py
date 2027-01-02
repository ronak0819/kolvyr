"""Deterministic Python AST -> Kolvyr (.kvr) transpiler for `@kolvyr.shield`."""
from __future__ import annotations

import ast
import inspect
import re
import textwrap
from dataclasses import dataclass, field
from typing import Any, Callable


@dataclass
class ParamMeta:
    name: str
    kvr_type: str
    is_vec: bool
    is_mut: bool
    typecode: str | None = None  # 'd' for f64, 'q' for i64, 'f' for f32, 'i' for i32


@dataclass
class TranspileResult:
    fn_name: str
    kvr_source: str
    params: list[ParamMeta]
    ret_kvr_type: str
    detected_services: list[str] = field(default_factory=list)


_NET_ROOTS = {"requests", "urllib", "http", "socket", "httpx", "aiohttp"}
_FS_ROOTS = {"os", "pathlib", "shutil", "tempfile"}
_PROC_ROOTS = {"subprocess"}


def _map_type_ann(node: ast.expr | None, default: str = "f64") -> tuple[str, bool, str | None]:
    if node is None:
        return default, False, None
    if isinstance(node, ast.Constant) and node.value is None:
        return "void", False, None
    if isinstance(node, ast.Name):
        m = {
            "int": ("i64", False, None),
            "float": ("f64", False, None),
            "bool": ("bool", False, None),
            "None": ("void", False, None),
            "array": ("Vec<f64>", True, "d"),
        }
        if node.id in m:
            return m[node.id]
    if isinstance(node, ast.Attribute) and node.attr == "array":
        return "Vec<f64>", True, "d"
    if isinstance(node, ast.Subscript):
        base = node.value.id if isinstance(node.value, ast.Name) else ""
        if base in {"list", "List", "Sequence", "MutableSequence"}:
            inner = node.slice
            if isinstance(inner, ast.Name):
                if inner.id == "float":
                    return "Vec<f64>", True, "d"
                if inner.id == "int":
                    return "Vec<i64>", True, "q"
                if inner.id == "bool":
                    return "Vec<bool>", True, "b"
    raise TypeError(f"Unsupported type annotation for @kolvyr.shield: {ast.dump(node)}")


def _call_root_and_service(call: ast.Call) -> str | None:
    fn = call.func
    if isinstance(fn, ast.Name):
        if fn.id == "open":
            return "FileSystem"
        if fn.id in {"exec", "eval", "__import__"}:
            return "Process"
    if isinstance(fn, ast.Attribute):
        cur: ast.expr = fn
        while isinstance(cur, ast.Attribute):
            cur = cur.value
        if isinstance(cur, ast.Name):
            if cur.id in _NET_ROOTS:
                return "Net"
            if cur.id in _FS_ROOTS:
                return "FileSystem"
            if cur.id in _PROC_ROOTS:
                return "Process"
    return None


def _normalize_contract_expr(expr: str) -> str:
    s = expr.strip()
    s = re.sub(r"\band\b", "&&", s)
    s = re.sub(r"\bor\b", "||", s)
    s = re.sub(r"\bnot\s+", "!", s)
    return s


def _normalize_ensures(expr: str, is_void: bool) -> str:
    s = expr.strip()
    if "=>" in s:
        binder, body = s.split("=>", 1)
        return f"{binder.strip()} => {_normalize_contract_expr(body)}"
    body = _normalize_contract_expr(s)
    if is_void:
        return f"_ => {body}"
    # Pick `r` by default, or `out` if the user wrote `out` without `r`.
    if re.search(r"\bout\b", body) and not re.search(r"\br\b", body):
        return f"out => {body}"
    return f"r => {body}"


class _BodyEmitter:
    def __init__(
        self,
        param_names: set[str],
        vec_params: set[str],
        param_types: dict[str, str],
        invariants: list[str],
    ) -> None:
        self.param_names = param_names
        self.vec_params = vec_params
        self.param_types = param_types
        self.declared_locals: set[str] = set()
        self.local_types: dict[str, str] = {}
        self.mutated_params: set[str] = set()
        self.services: list[str] = []
        self.invariants = invariants
        self._svc_tmp_idx = 0

    def _add_service(self, svc: str) -> None:
        if svc not in self.services:
            self.services.append(svc)

    def _infer_expr_type(self, node: ast.expr) -> str:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return "bool"
            if isinstance(node.value, int):
                return "i64"
            if isinstance(node.value, float):
                return "f64"
        if isinstance(node, ast.Name):
            if node.id in self.local_types:
                return self.local_types[node.id]
            if node.id in self.param_types:
                return self.param_types[node.id]
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            vty = self.param_types.get(node.value.id) or self.local_types.get(node.value.id, "")
            if vty.startswith("Vec<") and vty.endswith(">"):
                return vty[4:-1]
        if isinstance(node, ast.BinOp):
            lt = self._infer_expr_type(node.left)
            rt = self._infer_expr_type(node.right)
            if isinstance(node.op, ast.Div):
                return "f64"
            if lt == "f64" or rt == "f64":
                return "f64"
            return "i64"
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id in {"len", "int"}:
                    return "i64"
                if node.func.id in {"float", "abs", "min", "max"}:
                    return "f64"
            if isinstance(node.func, ast.Attribute) and node.func.attr in {
                "exp", "sqrt", "log", "log2", "log10", "sin", "cos", "tan", "tanh", "pow", "floor", "ceil"
            }:
                return "f64"
        return "f64"

    def emit_expr(self, node: ast.expr) -> str:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return "true" if node.value else "false"
            if isinstance(node.value, int):
                return str(node.value)
            if isinstance(node.value, float):
                s = repr(node.value)
                if "." not in s and "e" not in s and "E" not in s:
                    s += ".0"
                return s
            if isinstance(node.value, str):
                esc = node.value.replace("\\", "\\\\").replace('"', '\\"')
                return f'"{esc}"'
            raise TypeError(f"Unsupported constant: {node.value!r}")

        if isinstance(node, ast.Name):
            return node.id

        if isinstance(node, ast.UnaryOp):
            inner = self.emit_expr(node.operand)
            if isinstance(node.op, ast.USub):
                return f"(-({inner}))"
            if isinstance(node.op, ast.UAdd):
                return f"({inner})"
            if isinstance(node.op, ast.Not):
                return f"(!({inner}))"
            raise TypeError(f"Unsupported unary op: {ast.dump(node.op)}")

        if isinstance(node, ast.BinOp):
            l = self.emit_expr(node.left)
            r = self.emit_expr(node.right)
            if isinstance(node.op, ast.Pow):
                return f"pow({l}, {r})"
            op_map = {
                ast.Add: "+",
                ast.Sub: "-",
                ast.Mult: "*",
                ast.Div: "/",
                ast.FloorDiv: "/",
                ast.Mod: "%",
            }
            for cls, sym in op_map.items():
                if isinstance(node.op, cls):
                    return f"({l} {sym} {r})"
            raise TypeError(f"Unsupported binary op: {ast.dump(node.op)}")

        if isinstance(node, ast.BoolOp):
            sym = " && " if isinstance(node.op, ast.And) else " || "
            return "(" + sym.join(f"({self.emit_expr(v)})" for v in node.values) + ")"

        if isinstance(node, ast.Compare):
            parts = []
            cur_l = self.emit_expr(node.left)
            cmp_map = {
                ast.Eq: "==",
                ast.NotEq: "!=",
                ast.Lt: "<",
                ast.LtE: "<=",
                ast.Gt: ">",
                ast.GtE: ">=",
            }
            for op, comp in zip(node.ops, node.comparators):
                cur_r = self.emit_expr(comp)
                sym = None
                for cls, s in cmp_map.items():
                    if isinstance(op, cls):
                        sym = s
                        break
                if sym is None:
                    raise TypeError(f"Unsupported comparison op: {ast.dump(op)}")
                parts.append(f"({cur_l} {sym} {cur_r})")
                cur_l = cur_r
            return parts[0] if len(parts) == 1 else "(" + " && ".join(parts) + ")"

        if isinstance(node, ast.IfExp):
            cond = self.emit_expr(node.test)
            t = self.emit_expr(node.body)
            e = self.emit_expr(node.orelse)
            return f"(if {cond} {{ {t} }} else {{ {e} }})"

        if isinstance(node, ast.Subscript):
            obj = self.emit_expr(node.value)
            idx = self.emit_expr(node.slice)
            return f"{obj}[{idx}]"

        if isinstance(node, ast.Call):
            svc = _call_root_and_service(node)
            if svc is not None:
                self._add_service(svc)
                method = {"Net": "call_net", "FileSystem": "call_fs", "Process": "call_proc"}[svc]
                return f"{svc}.{method}()"

            if isinstance(node.func, ast.Name):
                fn = node.func.id
                args = [self.emit_expr(a) for a in node.args]
                if fn == "len" and len(args) == 1:
                    return f"{args[0]}.len()"
                if fn == "abs" and len(args) == 1:
                    return f"abs_f64({args[0]})"
                if fn == "min" and len(args) == 2:
                    return f"min_f64({args[0]}, {args[1]})"
                if fn == "max" and len(args) == 2:
                    return f"max_f64({args[0]}, {args[1]})"
                if fn == "float" and len(args) == 1:
                    return f"to_f64({args[0]})"
                if fn == "int" and len(args) == 1:
                    return f"to_i64({args[0]})"
                if fn in {"exp", "sqrt", "log", "log2", "log10", "sin", "cos", "tan", "tanh", "pow", "floor", "ceil"}:
                    return f"{fn}({', '.join(args)})"
                return f"{fn}({', '.join(args)})"

            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                mod = node.func.value.id
                attr = node.func.attr
                args = [self.emit_expr(a) for a in node.args]
                if mod == "math":
                    if attr == "fabs" and len(args) == 1:
                        return f"abs_f64({args[0]})"
                    if attr in {"exp", "sqrt", "log", "log2", "log10", "sin", "cos", "tan", "tanh", "pow", "floor", "ceil"}:
                        return f"{attr}({', '.join(args)})"

            raise TypeError(f"Unsupported call expression for @kolvyr.shield: {ast.dump(node)}")

        raise TypeError(f"Unsupported Python expression for @kolvyr.shield: {ast.dump(node)}")

    def emit_stmts(self, stmts: list[ast.stmt], indent: str) -> list[str]:
        out: list[str] = []
        for s in stmts:
            # Skip docstring literal statements
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str):
                continue

            if isinstance(s, ast.Return):
                if s.value is None:
                    out.append(f"{indent}return")
                else:
                    out.append(f"{indent}return {self.emit_expr(s.value)}")

            elif isinstance(s, ast.Assign):
                if len(s.targets) != 1:
                    raise TypeError("Multiple assignment targets not supported in @kolvyr.shield")
                tgt = s.targets[0]
                val_code = self.emit_expr(s.value)
                if isinstance(tgt, ast.Name):
                    if tgt.id not in self.declared_locals and tgt.id not in self.param_names:
                        self.declared_locals.add(tgt.id)
                        self.local_types[tgt.id] = self._infer_expr_type(s.value)
                        out.append(f"{indent}let {tgt.id} = {val_code}")
                    else:
                        out.append(f"{indent}{tgt.id} = {val_code}")
                elif isinstance(tgt, ast.Subscript) and isinstance(tgt.value, ast.Name):
                    if tgt.value.id in self.vec_params:
                        self.mutated_params.add(tgt.value.id)
                    idx_code = self.emit_expr(tgt.slice)
                    out.append(f"{indent}{tgt.value.id}[{idx_code}] = {val_code}")
                else:
                    raise TypeError(f"Unsupported assignment target: {ast.dump(tgt)}")

            elif isinstance(s, ast.AnnAssign):
                if not isinstance(s.target, ast.Name) or s.value is None:
                    raise TypeError(f"Unsupported annotated assignment: {ast.dump(s)}")
                ty_kvr, _, _ = _map_type_ann(s.annotation)
                self.declared_locals.add(s.target.id)
                self.local_types[s.target.id] = ty_kvr
                out.append(f"{indent}let {s.target.id}: {ty_kvr} = {self.emit_expr(s.value)}")

            elif isinstance(s, ast.AugAssign):
                op_map = {ast.Add: "+=", ast.Sub: "-=", ast.Mult: "*=", ast.Div: "/="}
                sym = next((v for k, v in op_map.items() if isinstance(s.op, k)), None)
                if sym is None:
                    raise TypeError(f"Unsupported augmented assignment: {ast.dump(s.op)}")
                val_code = self.emit_expr(s.value)
                if isinstance(s.target, ast.Name):
                    out.append(f"{indent}{s.target.id} {sym} {val_code}")
                elif isinstance(s.target, ast.Subscript) and isinstance(s.target.value, ast.Name):
                    if s.target.value.id in self.vec_params:
                        self.mutated_params.add(s.target.value.id)
                    idx_code = self.emit_expr(s.target.slice)
                    out.append(f"{indent}{s.target.value.id}[{idx_code}] {sym} {val_code}")
                else:
                    raise TypeError(f"Unsupported augmented target: {ast.dump(s.target)}")

            elif isinstance(s, ast.If):
                cond = self.emit_expr(s.test)
                out.append(f"{indent}if {cond} {{")
                out.extend(self.emit_stmts(s.body, indent + "    "))
                if s.orelse:
                    out.append(f"{indent}}} else {{")
                    out.extend(self.emit_stmts(s.orelse, indent + "    "))
                out.append(f"{indent}}}")

            elif isinstance(s, ast.For):
                if not isinstance(s.target, ast.Name):
                    raise TypeError("Loop target must be a simple variable name")
                if not (
                    isinstance(s.iter, ast.Call)
                    and isinstance(s.iter.func, ast.Name)
                    and s.iter.func.id == "range"
                    and len(s.iter.args) in (1, 2)
                ):
                    raise TypeError("Only `for i in range(n)` or `for i in range(start, end)` is supported")
                var = s.target.id
                if len(s.iter.args) == 1:
                    start_code = "0"
                    end_code = self.emit_expr(s.iter.args[0])
                else:
                    start_code = self.emit_expr(s.iter.args[0])
                    end_code = self.emit_expr(s.iter.args[1])

                self.declared_locals.add(var)
                self.local_types[var] = "i64"
                out.append(f"{indent}for {var} in {start_code}..{end_code}")
                # Auto-emit loop invariants so `kolvyr verify --strict` proves bounds!
                out.append(f"{indent}    invariant {{ {var} >= {start_code} }}")
                out.append(f"{indent}    invariant {{ {var} <= {end_code} }}")
                for inv in self.invariants:
                    out.append(f"{indent}    invariant {{ {_normalize_contract_expr(inv)} }}")
                out.append(f"{indent}{{")
                out.extend(self.emit_stmts(s.body, indent + "    "))
                out.append(f"{indent}}}")

            elif isinstance(s, ast.While):
                cond = self.emit_expr(s.test)
                out.append(f"{indent}while {cond}")
                for inv in self.invariants:
                    out.append(f"{indent}    invariant {{ {_normalize_contract_expr(inv)} }}")
                out.append(f"{indent}{{")
                out.extend(self.emit_stmts(s.body, indent + "    "))
                out.append(f"{indent}}}")

            elif isinstance(s, ast.Expr):
                if isinstance(s.value, ast.Call):
                    svc = _call_root_and_service(s.value)
                    if svc is not None:
                        self._add_service(svc)
                        method = {"Net": "call_net", "FileSystem": "call_fs", "Process": "call_proc"}[svc]
                        self._svc_tmp_idx += 1
                        out.append(f"{indent}let _svc_{self._svc_tmp_idx} = {svc}.{method}()")
                        continue
                out.append(f"{indent}{self.emit_expr(s.value)}")

            elif isinstance(s, ast.Pass):
                continue

            else:
                raise TypeError(f"Unsupported Python statement for @kolvyr.shield: {ast.dump(s)}")
        return out


def transpile_function(
    fn: Callable[..., Any],
    *,
    requires: list[str] | None = None,
    ensures: list[str] | None = None,
    invariants: list[str] | None = None,
    pure: bool = True,
) -> TranspileResult:
    """Transpile a decorated Python function into a verified Kolvyr (.kvr) module."""
    raw_src = textwrap.dedent(inspect.getsource(fn))
    tree = ast.parse(raw_src)
    fn_def = next((n for n in tree.body if isinstance(n, ast.FunctionDef)), None)
    if fn_def is None:
        raise TypeError(f"@kolvyr.shield could not locate `def` for {fn!r}")

    fn_name = fn_def.name
    params: list[ParamMeta] = []
    param_names: set[str] = set()
    vec_params: set[str] = set()
    param_types: dict[str, str] = {}

    for arg in fn_def.args.args:
        kvr_ty, is_vec, typecode = _map_type_ann(arg.annotation, default="f64")
        params.append(ParamMeta(name=arg.arg, kvr_type=kvr_ty, is_vec=is_vec, is_mut=False, typecode=typecode))
        param_names.add(arg.arg)
        param_types[arg.arg] = kvr_ty
        if is_vec:
            vec_params.add(arg.arg)

    ret_kvr_type, ret_is_vec, _ = _map_type_ann(fn_def.returns, default="void")
    if ret_is_vec:
        raise TypeError("Exported @kolvyr.shield functions cannot return Vec<T> directly; mutate a buffer in-place.")

    emitter = _BodyEmitter(
        param_names=param_names,
        vec_params=vec_params,
        param_types=param_types,
        invariants=list(invariants or []),
    )
    body_lines = emitter.emit_stmts(fn_def.body, "    ")

    for p in params:
        if p.name in emitter.mutated_params:
            p.is_mut = True

    lines: list[str] = [f"// Auto-generated by @kolvyr.shield from Python `{fn_name}`"]
    if emitter.services:
        for svc in emitter.services:
            method = {"Net": "call_net", "FileSystem": "call_fs", "Process": "call_proc"}[svc]
            lines.append(f"service {svc} {{ fn {method}() -> bool }}")
        lines.append("")

    sig_params = []
    for p in params:
        prefix = "mut " if p.is_mut else ""
        sig_params.append(f"{prefix}{p.name}: {p.kvr_type}")

    # Omit `export` and `pure` when forbidden services were detected so
    # `--deny-effect Net` fires E0406 directly instead of E0901 / E0405.
    export_kw = "" if emitter.services else "export "
    pure_kw = "pure " if (pure and not emitter.services) else ""
    ret_part = "" if ret_kvr_type == "void" else f" -> {ret_kvr_type}"
    lines.append(f"{export_kw}{pure_kw}fn {fn_name}({', '.join(sig_params)}){ret_part}")

    if emitter.services:
        lines.append(f"    needs {{ {', '.join(emitter.services)} }}")

    for req in (requires or []):
        lines.append(f"    requires {{ {_normalize_contract_expr(req)} }}")

    for ens in (ensures or []):
        lines.append(f"    ensures {{ {_normalize_ensures(ens, ret_kvr_type == 'void')} }}")

    lines.append("{")
    lines.extend(body_lines)
    lines.append("}")
    lines.append("")

    return TranspileResult(
        fn_name=fn_name,
        kvr_source="\n".join(lines),
        params=params,
        ret_kvr_type=ret_kvr_type,
        detected_services=emitter.services,
    )
