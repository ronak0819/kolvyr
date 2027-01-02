//! Upgrade 3: Zero-dependency pure-Rust WebAssembly 1.0 binary encoder,
//! WAT disassembler, and TypeScript / ESM JS wrapper generator.
//!
//! No clang, emcc, wasm-ld, or external Rust crates required.

use crate::ast::*;
use crate::ffi_gen;
use crate::sema::{CapabilityReport, TypeEnv};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

pub struct WasmOutput {
    pub wasm_bytes: Vec<u8>,
    pub wat_text: String,
    pub imports: Vec<String>,
    pub exports: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum ValType {
    I32,
    I64,
    F32,
    F64,
}

impl ValType {
    fn byte(self) -> u8 {
        match self {
            ValType::I32 => 0x7F,
            ValType::I64 => 0x7E,
            ValType::F32 => 0x7D,
            ValType::F64 => 0x7C,
        }
    }

    fn wat(self) -> &'static str {
        match self {
            ValType::I32 => "i32",
            ValType::I64 => "i64",
            ValType::F32 => "f32",
            ValType::F64 => "f64",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct FuncType {
    params: Vec<ValType>,
    results: Vec<ValType>,
}

// ---------------------------------------------------------------------------
// LEB128 helpers (exposed to unit tests)
// ---------------------------------------------------------------------------

pub(crate) fn encode_uleb128(mut v: u64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

pub(crate) fn encode_sleb128(mut v: i64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

fn push_name(s: &str, out: &mut Vec<u8>) {
    encode_uleb128(s.len() as u64, out);
    out.extend_from_slice(s.as_bytes());
}

fn push_section(id: u8, payload: &[u8], out: &mut Vec<u8>) {
    out.push(id);
    encode_uleb128(payload.len() as u64, out);
    out.extend_from_slice(payload);
}

fn scalar_valtype(ty: &TypeExpr) -> Result<ValType, String> {
    match ty {
        TypeExpr::I64 | TypeExpr::U64 => Ok(ValType::I64),
        TypeExpr::I32 | TypeExpr::U32 | TypeExpr::Bool => Ok(ValType::I32),
        TypeExpr::F64 => Ok(ValType::F64),
        TypeExpr::F32 => Ok(ValType::F32),
        other => Err(format!("wasm codegen: unsupported type `{}`", other.display_name())),
    }
}

fn elem_byte_size(ty: &TypeExpr) -> Result<u32, String> {
    match ty {
        TypeExpr::I64 | TypeExpr::U64 | TypeExpr::F64 => Ok(8),
        TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F32 => Ok(4),
        TypeExpr::Bool => Ok(1),
        other => Err(format!("wasm codegen: unsupported element type `{}`", other.display_name())),
    }
}

fn is_unsigned(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::U64 | TypeExpr::U32)
}

fn imported_math_sig(name: &str) -> Option<(Vec<ValType>, Vec<ValType>)> {
    match name {
        "exp" | "log" | "log2" | "log10" | "sin" | "cos" | "tan" | "tanh" => {
            Some((vec![ValType::F64], vec![ValType::F64]))
        }
        "pow" => Some((vec![ValType::F64, ValType::F64], vec![ValType::F64])),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Reachability & Validation
// ---------------------------------------------------------------------------

fn collect_callees_expr(e: &Expr, out: &mut BTreeSet<String>, math_imports: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(n) = &callee.kind {
                if imported_math_sig(n).is_some() {
                    math_imports.insert(n.clone());
                } else {
                    out.insert(n.clone());
                }
            }
            for a in args {
                collect_callees_expr(a, out, math_imports);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_callees_expr(left, out, math_imports);
            collect_callees_expr(right, out, math_imports);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::MutArg(expr) => {
            collect_callees_expr(expr, out, math_imports);
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_callees_expr(receiver, out, math_imports);
            for a in args {
                collect_callees_expr(a, out, math_imports);
            }
        }
        ExprKind::FieldAccess { object, .. } => collect_callees_expr(object, out, math_imports),
        ExprKind::Index { object, index } => {
            collect_callees_expr(object, out, math_imports);
            collect_callees_expr(index, out, math_imports);
        }
        ExprKind::SweepReduce { table_expr, predicate, body, .. } => {
            collect_callees_expr(table_expr, out, math_imports);
            if let Some(p) = predicate {
                collect_callees_expr(p, out, math_imports);
            }
            collect_callees_expr(body, out, math_imports);
        }
        ExprKind::Block(stmts, tail) => {
            collect_callees_stmts(stmts, out, math_imports);
            if let Some(t) = tail {
                collect_callees_expr(t, out, math_imports);
            }
        }
        _ => {}
    }
}

fn collect_callees_stmts(stmts: &[Stmt], out: &mut BTreeSet<String>, math_imports: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. } => collect_callees_expr(value, out, math_imports),
            Stmt::Assign { target, value, .. } => {
                collect_callees_expr(target, out, math_imports);
                collect_callees_expr(value, out, math_imports);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_callees_expr(cond, out, math_imports);
                collect_callees_stmts(then_body, out, math_imports);
                if let Some(eb) = else_body {
                    collect_callees_stmts(eb, out, math_imports);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_callees_expr(cond, out, math_imports);
                collect_callees_stmts(body, out, math_imports);
            }
            Stmt::ForRange { start, end, body, .. } => {
                collect_callees_expr(start, out, math_imports);
                collect_callees_expr(end, out, math_imports);
                collect_callees_stmts(body, out, math_imports);
            }
            Stmt::Sweep(sw) => {
                if let Some(p) = &sw.predicate {
                    collect_callees_expr(p, out, math_imports);
                }
                collect_callees_stmts(&sw.body, out, math_imports);
            }
            Stmt::FusedSweep(fs) => {
                for st in &fs.stages {
                    if let Some(p) = &st.predicate {
                        collect_callees_expr(p, out, math_imports);
                    }
                    collect_callees_stmts(&st.body, out, math_imports);
                }
            }
            Stmt::Return { value: Some(v), .. } => collect_callees_expr(v, out, math_imports),
            Stmt::Assert { cond, .. } => collect_callees_expr(cond, out, math_imports),
            Stmt::Provide { body, .. } => collect_callees_stmts(body, out, math_imports),
            Stmt::ExprStmt { expr, .. } => collect_callees_expr(expr, out, math_imports),
            _ => {}
        }
    }
}

fn fn_wasm_type(f: &FnDef, env: &TypeEnv) -> Result<FuncType, String> {
    let mut params = Vec::new();
    for p in &f.params {
        match &p.ty {
            TypeExpr::Vec(inner) => {
                let _ = elem_byte_size(inner)?;
                params.push(ValType::I32); // ptr
                params.push(ValType::I32); // len
            }
            TypeExpr::Table(inner) => {
                let TypeExpr::Named(sname) = inner.as_ref() else {
                    return Err(format!("wasm codegen: unsupported table element `{}`", inner.display_name()));
                };
                let sinfo = env
                    .structs
                    .get(sname)
                    .ok_or_else(|| format!("wasm codegen: unknown struct `{}`", sname))?;
                for (_, fty) in &sinfo.fields {
                    let _ = elem_byte_size(fty)?;
                    params.push(ValType::I32); // column ptr
                }
                params.push(ValType::I32); // table len
            }
            other => params.push(scalar_valtype(other)?),
        }
    }
    let results = if f.ret == TypeExpr::Void {
        vec![]
    } else {
        vec![scalar_valtype(&f.ret)?]
    };
    Ok(FuncType { params, results })
}

// ---------------------------------------------------------------------------
// Module type registry & bump allocator
// ---------------------------------------------------------------------------

struct TypeRegistry {
    types: Vec<FuncType>,
    index: BTreeMap<FuncType, u32>,
}

impl TypeRegistry {
    fn new() -> Self {
        Self { types: Vec::new(), index: BTreeMap::new() }
    }

    fn intern(&mut self, ft: FuncType) -> u32 {
        if let Some(&id) = self.index.get(&ft) {
            return id;
        }
        let id = self.types.len() as u32;
        self.index.insert(ft.clone(), id);
        self.types.push(ft);
        id
    }
}

// Make FuncType Ord for BTreeMap
impl PartialOrd for ValType {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ValType {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.byte().cmp(&other.byte())
    }
}
impl PartialOrd for FuncType {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for FuncType {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.params.cmp(&other.params).then_with(|| self.results.cmp(&other.results))
    }
}

/// Emits `kolvyr_alloc(bytes: i32) -> i32` body (8-byte aligned bump allocator with auto memory.grow).
fn emit_alloc_body() -> Vec<u8> {
    // param 0: bytes (i32)
    // local 1: base (i32)
    // local 2: end (i32)
    // local 3: cur_bytes (i32)
    // local 4: pages (i32)
    let mut b = Vec::new();
    // 1 local declaration group: 4 x i32
    encode_uleb128(1, &mut b);
    encode_uleb128(4, &mut b);
    b.push(ValType::I32.byte());

    // base = (global.get 0 + 7) & -8
    b.extend_from_slice(&[0x23, 0x00, 0x41, 0x07, 0x6A, 0x41, 0x78, 0x71, 0x21, 0x01]);
    // end = base + bytes
    b.extend_from_slice(&[0x20, 0x01, 0x20, 0x00, 0x6A, 0x22, 0x02]);
    // cur_bytes = memory.size(0) << 16
    b.extend_from_slice(&[0x3F, 0x00, 0x41, 0x10, 0x74, 0x22, 0x03]);
    // if (end > cur_bytes)  (i32.gt_u: 0x4B)
    b.extend_from_slice(&[0x4B, 0x04, 0x40]);
    //   pages = ((end - cur_bytes) + 65535) >> 16
    b.extend_from_slice(&[0x20, 0x02, 0x20, 0x03, 0x6B]); // end - cur_bytes
    b.push(0x41);
    encode_sleb128(65535, &mut b);
    b.push(0x6A); // + 65535
    b.extend_from_slice(&[0x41, 0x10, 0x76]); // >> 16 (shr_u)
    b.extend_from_slice(&[0x21, 0x04]); // local.set 4
    //   if (memory.grow(pages) == -1) unreachable
    b.extend_from_slice(&[0x20, 0x04, 0x40, 0x00, 0x41, 0x7F, 0x46, 0x04, 0x40, 0x00, 0x0B]);
    b.push(0x0B); // end if (end > cur_bytes)
    // global.set 0 = end
    b.extend_from_slice(&[0x20, 0x02, 0x24, 0x00]);
    // return base
    b.extend_from_slice(&[0x20, 0x01, 0x0B]);
    b
}

/// Emits `kolvyr_reset_heap() -> ()` body.
fn emit_reset_heap_body() -> Vec<u8> {
    let mut b = Vec::new();
    encode_uleb128(0, &mut b); // 0 extra locals
    b.push(0x41);
    encode_sleb128(1024, &mut b);
    b.extend_from_slice(&[0x24, 0x00, 0x0B]);
    b
}

// ---------------------------------------------------------------------------
// Function bytecode compiler
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum LocalBinding {
    Scalar { idx: u32, ty: TypeExpr },
    VecBuf { ptr_idx: u32, len_idx: u32, elem_ty: TypeExpr },
    TableBuf { col_ptrs: BTreeMap<String, (u32, TypeExpr)>, len_idx: u32 },
    SweepCursor { tbl_name: String, idx_local: u32 },
}

#[derive(Clone)]
struct LoopTarget {
    break_depth: u32,
    continue_depth: u32,
}

struct FnCompiler<'a> {
    env: &'a TypeEnv,
    consts: &'a BTreeMap<String, &'a ConstDef>,
    fn_indices: &'a BTreeMap<String, u32>,
    fn_sigs: &'a BTreeMap<String, (&'a FnDef, Vec<ValType>)>,
    math_imports: &'a BTreeMap<String, u32>,
    elide_bounds: bool,
    param_local_count: u32,
    extra_locals: Vec<ValType>,
    scopes: Vec<BTreeMap<String, LocalBinding>>,
    depth: u32,
    loop_stack: Vec<LoopTarget>,
    code: Vec<u8>,
    ret_ty: TypeExpr,
}

impl<'a> FnCompiler<'a> {
    fn alloc_local(&mut self, vt: ValType) -> u32 {
        let idx = self.param_local_count + self.extra_locals.len() as u32;
        self.extra_locals.push(vt);
        idx
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind(&mut self, name: String, binding: LocalBinding) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, binding);
        }
    }

    fn lookup(&self, name: &str) -> Option<LocalBinding> {
        for sc in self.scopes.iter().rev() {
            if let Some(b) = sc.get(name) {
                return Some(b.clone());
            }
        }
        None
    }

    fn emit_u32(&mut self, v: u32) {
        encode_uleb128(v as u64, &mut self.code);
    }

    fn emit_i32_const(&mut self, v: i32) {
        self.code.push(0x41);
        encode_sleb128(v as i64, &mut self.code);
    }

    fn emit_i64_const(&mut self, v: i64) {
        self.code.push(0x42);
        encode_sleb128(v, &mut self.code);
    }

    fn emit_f32_const(&mut self, v: f32) {
        self.code.push(0x43);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_f64_const(&mut self, v: f64) {
        self.code.push(0x44);
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_local_get(&mut self, idx: u32) {
        self.code.push(0x20);
        self.emit_u32(idx);
    }

    fn emit_local_set(&mut self, idx: u32) {
        self.code.push(0x21);
        self.emit_u32(idx);
    }

    fn emit_local_tee(&mut self, idx: u32) {
        self.code.push(0x22);
        self.emit_u32(idx);
    }

    fn emit_load(&mut self, ty: &TypeExpr) -> Result<(), String> {
        match ty {
            TypeExpr::I32 | TypeExpr::U32 => self.code.extend_from_slice(&[0x28, 0x02, 0x00]),
            TypeExpr::I64 | TypeExpr::U64 => self.code.extend_from_slice(&[0x29, 0x03, 0x00]),
            TypeExpr::F32 => self.code.extend_from_slice(&[0x2A, 0x02, 0x00]),
            TypeExpr::F64 => self.code.extend_from_slice(&[0x2B, 0x03, 0x00]),
            TypeExpr::Bool => self.code.extend_from_slice(&[0x2D, 0x00, 0x00]),
            other => return Err(format!("wasm codegen: cannot load `{}`", other.display_name())),
        }
        Ok(())
    }

    fn emit_store(&mut self, ty: &TypeExpr) -> Result<(), String> {
        match ty {
            TypeExpr::I32 | TypeExpr::U32 => self.code.extend_from_slice(&[0x36, 0x02, 0x00]),
            TypeExpr::I64 | TypeExpr::U64 => self.code.extend_from_slice(&[0x37, 0x03, 0x00]),
            TypeExpr::F32 => self.code.extend_from_slice(&[0x38, 0x02, 0x00]),
            TypeExpr::F64 => self.code.extend_from_slice(&[0x39, 0x03, 0x00]),
            TypeExpr::Bool => self.code.extend_from_slice(&[0x3A, 0x00, 0x00]),
            other => return Err(format!("wasm codegen: cannot store `{}`", other.display_name())),
        }
        Ok(())
    }

    /// Emits `ptr + (idx_i64 as i32) * elem_bytes` on the Wasm stack, with optional bounds check.
    fn emit_elem_addr(
        &mut self,
        ptr_idx: u32,
        len_idx: Option<u32>,
        idx_i32_local: u32,
        elem_ty: &TypeExpr,
    ) -> Result<(), String> {
        if !self.elide_bounds {
            if let Some(len_l) = len_idx {
                // if (idx < 0 || idx >= len) unreachable
                self.emit_local_get(idx_i32_local);
                self.emit_i32_const(0);
                self.code.push(0x48); // i32.lt_s
                self.emit_local_get(idx_i32_local);
                self.emit_local_get(len_l);
                self.code.push(0x4E); // i32.ge_s
                self.code.push(0x72); // i32.or
                self.code.push(0x04); // if
                self.code.push(0x40); // void
                self.code.push(0x00); // unreachable
                self.code.push(0x0B); // end
            }
        }
        let esz = elem_byte_size(elem_ty)? as i32;
        self.emit_local_get(ptr_idx);
        self.emit_local_get(idx_i32_local);
        if esz > 1 {
            self.emit_i32_const(esz);
            self.code.push(0x6C); // i32.mul
        }
        self.code.push(0x6A); // i32.add
        Ok(())
    }

    fn emit_index_to_i32_local(&mut self, index: &Expr) -> Result<u32, String> {
        let scratch = self.alloc_local(ValType::I32);
        self.emit_expr(index)?;
        match index.ty {
            TypeExpr::I64 | TypeExpr::U64 | TypeExpr::Unknown => {
                self.code.push(0xA7); // i32.wrap_i64
            }
            TypeExpr::I32 | TypeExpr::U32 | TypeExpr::Bool => {}
            ref other => {
                return Err(format!("wasm codegen: non-integer index type `{}`", other.display_name()));
            }
        }
        self.emit_local_set(scratch);
        Ok(scratch)
    }

    fn infer_expr_ty(&self, e: &Expr) -> TypeExpr {
        if e.ty != TypeExpr::Unknown {
            return e.ty.clone();
        }
        match &e.kind {
            ExprKind::Int(_) => TypeExpr::I64,
            ExprKind::Float(_) => TypeExpr::F64,
            ExprKind::Bool(_) => TypeExpr::Bool,
            ExprKind::Ident(n) => {
                if let Some(LocalBinding::Scalar { ty, .. }) = self.lookup(n) {
                    return ty;
                }
                if let Some(c) = self.consts.get(n) {
                    return c.ty.clone();
                }
                TypeExpr::F64
            }
            _ => TypeExpr::F64,
        }
    }

    fn emit_cast(&mut self, from: &TypeExpr, to: &TypeExpr) -> Result<(), String> {
        if from == to {
            return Ok(());
        }
        let fv = scalar_valtype(from)?;
        let tv = scalar_valtype(to)?;
        if fv == tv {
            return Ok(());
        }
        let op = match (fv, tv, is_unsigned(from), is_unsigned(to)) {
            (ValType::I64, ValType::I32, _, _) => 0xA7, // i32.wrap_i64
            (ValType::I32, ValType::I64, false, _) => 0xAC, // i64.extend_i32_s
            (ValType::I32, ValType::I64, true, _) => 0xAD,  // i64.extend_i32_u
            (ValType::I64, ValType::F64, false, _) => 0xB9, // f64.convert_i64_s
            (ValType::I64, ValType::F64, true, _) => 0xBA,  // f64.convert_i64_u
            (ValType::I32, ValType::F64, false, _) => 0xB7, // f64.convert_i32_s
            (ValType::I32, ValType::F64, true, _) => 0xB8,  // f64.convert_i32_u
            (ValType::I64, ValType::F32, false, _) => 0xB4, // f32.convert_i64_s
            (ValType::I64, ValType::F32, true, _) => 0xB5,  // f32.convert_i64_u
            (ValType::I32, ValType::F32, false, _) => 0xB2, // f32.convert_i32_s
            (ValType::I32, ValType::F32, true, _) => 0xB3,  // f32.convert_i32_u
            (ValType::F64, ValType::I64, _, false) => 0xB0, // i64.trunc_f64_s
            (ValType::F64, ValType::I64, _, true) => 0xB1,  // i64.trunc_f64_u
            (ValType::F32, ValType::I64, _, false) => 0xAE, // i64.trunc_f32_s
            (ValType::F32, ValType::I64, _, true) => 0xAF,  // i64.trunc_f32_u
            (ValType::F64, ValType::I32, _, false) => 0xAA, // i32.trunc_f64_s
            (ValType::F64, ValType::I32, _, true) => 0xAB,  // i32.trunc_f64_u
            (ValType::F32, ValType::I32, _, false) => 0xA8, // i32.trunc_f32_s
            (ValType::F32, ValType::I32, _, true) => 0xA9,  // i32.trunc_f32_u
            (ValType::F64, ValType::F32, _, _) => 0xB6,     // f32.demote_f64
            (ValType::F32, ValType::F64, _, _) => 0xBB,     // f64.promote_f32
            _ => return Err(format!("wasm codegen: unsupported cast {} -> {}", from.display_name(), to.display_name())),
        };
        self.code.push(op);
        Ok(())
    }

    fn emit_expr(&mut self, e: &Expr) -> Result<(), String> {
        match &e.kind {
            ExprKind::Int(v) => {
                match e.ty {
                    TypeExpr::I32 | TypeExpr::U32 => self.emit_i32_const(*v as i32),
                    _ => self.emit_i64_const(*v),
                }
                Ok(())
            }
            ExprKind::Float(v) => {
                match e.ty {
                    TypeExpr::F32 => self.emit_f32_const(*v as f32),
                    _ => self.emit_f64_const(*v),
                }
                Ok(())
            }
            ExprKind::Bool(b) => {
                self.emit_i32_const(if *b { 1 } else { 0 });
                Ok(())
            }
            ExprKind::Ident(n) => {
                if let Some(binding) = self.lookup(n) {
                    match binding {
                        LocalBinding::Scalar { idx, .. } => {
                            self.emit_local_get(idx);
                            return Ok(());
                        }
                        _ => return Err(format!("wasm codegen: cannot load aggregate `{}` as scalar", n)),
                    }
                }
                if let Some(c) = self.consts.get(n) {
                    return self.emit_expr(&c.value);
                }
                Err(format!("wasm codegen: unknown identifier `{}`", n))
            }
            ExprKind::Unary { op, expr } => match op {
                UnaryOp::Not => {
                    self.emit_expr(expr)?;
                    self.code.push(0x45); // i32.eqz
                    Ok(())
                }
                UnaryOp::Neg => {
                    let ty = self.infer_expr_ty(expr);
                    let vt = scalar_valtype(&ty)?;
                    match vt {
                        ValType::F64 => {
                            self.emit_expr(expr)?;
                            self.code.push(0x9A); // f64.neg
                        }
                        ValType::F32 => {
                            self.emit_expr(expr)?;
                            self.code.push(0x8C); // f32.neg
                        }
                        ValType::I64 => {
                            self.emit_i64_const(0);
                            self.emit_expr(expr)?;
                            self.code.push(0x7D); // i64.sub
                        }
                        ValType::I32 => {
                            self.emit_i32_const(0);
                            self.emit_expr(expr)?;
                            self.code.push(0x6B); // i32.sub
                        }
                    }
                    Ok(())
                }
            },
            ExprKind::Binary { op, left, right } => {
                if *op == BinOp::And {
                    self.emit_expr(left)?;
                    self.code.extend_from_slice(&[0x04, ValType::I32.byte()]);
                    self.depth += 1;
                    self.emit_expr(right)?;
                    self.code.push(0x05); // else
                    self.emit_i32_const(0);
                    self.code.push(0x0B); // end
                    self.depth -= 1;
                    return Ok(());
                }
                if *op == BinOp::Or {
                    self.emit_expr(left)?;
                    self.code.extend_from_slice(&[0x04, ValType::I32.byte()]);
                    self.depth += 1;
                    self.emit_i32_const(1);
                    self.code.push(0x05); // else
                    self.emit_expr(right)?;
                    self.code.push(0x0B); // end
                    self.depth -= 1;
                    return Ok(());
                }

                let lt = self.infer_expr_ty(left);
                let rt = self.infer_expr_ty(right);
                let lv = scalar_valtype(&lt)?;
                let rv = scalar_valtype(&rt)?;
                // Promote mismatched numeric operand cleanly (e.g., i64 vs f64)
                let (common_ty, common_vt) = if lv == rv {
                    (lt.clone(), lv)
                } else if lv == ValType::F64 || rv == ValType::F64 {
                    (TypeExpr::F64, ValType::F64)
                } else if lv == ValType::F32 || rv == ValType::F32 {
                    (TypeExpr::F32, ValType::F32)
                } else {
                    (TypeExpr::I64, ValType::I64)
                };

                self.emit_expr(left)?;
                self.emit_cast(&lt, &common_ty)?;
                self.emit_expr(right)?;
                self.emit_cast(&rt, &common_ty)?;

                let u = is_unsigned(&common_ty);
                let opcode = match (common_vt, op, u) {
                    (ValType::F64, BinOp::Add, _) => 0xA0,
                    (ValType::F64, BinOp::Sub, _) => 0xA1,
                    (ValType::F64, BinOp::Mul, _) => 0xA2,
                    (ValType::F64, BinOp::Div, _) => 0xA3,
                    (ValType::F64, BinOp::Eq, _) => 0x61,
                    (ValType::F64, BinOp::Ne, _) => 0x62,
                    (ValType::F64, BinOp::Lt, _) => 0x63,
                    (ValType::F64, BinOp::Gt, _) => 0x64,
                    (ValType::F64, BinOp::Le, _) => 0x65,
                    (ValType::F64, BinOp::Ge, _) => 0x66,

                    (ValType::F32, BinOp::Add, _) => 0x92,
                    (ValType::F32, BinOp::Sub, _) => 0x93,
                    (ValType::F32, BinOp::Mul, _) => 0x94,
                    (ValType::F32, BinOp::Div, _) => 0x95,
                    (ValType::F32, BinOp::Eq, _) => 0x5B,
                    (ValType::F32, BinOp::Ne, _) => 0x5C,
                    (ValType::F32, BinOp::Lt, _) => 0x5D,
                    (ValType::F32, BinOp::Gt, _) => 0x5E,
                    (ValType::F32, BinOp::Le, _) => 0x5F,
                    (ValType::F32, BinOp::Ge, _) => 0x60,

                    (ValType::I64, BinOp::Add, _) => 0x7C,
                    (ValType::I64, BinOp::Sub, _) => 0x7D,
                    (ValType::I64, BinOp::Mul, _) => 0x7E,
                    (ValType::I64, BinOp::Div, false) => 0x7F,
                    (ValType::I64, BinOp::Div, true) => 0x80,
                    (ValType::I64, BinOp::Mod, false) => 0x81,
                    (ValType::I64, BinOp::Mod, true) => 0x82,
                    (ValType::I64, BinOp::Eq, _) => 0x51,
                    (ValType::I64, BinOp::Ne, _) => 0x52,
                    (ValType::I64, BinOp::Lt, false) => 0x53,
                    (ValType::I64, BinOp::Lt, true) => 0x54,
                    (ValType::I64, BinOp::Gt, false) => 0x55,
                    (ValType::I64, BinOp::Gt, true) => 0x56,
                    (ValType::I64, BinOp::Le, false) => 0x57,
                    (ValType::I64, BinOp::Le, true) => 0x58,
                    (ValType::I64, BinOp::Ge, false) => 0x59,
                    (ValType::I64, BinOp::Ge, true) => 0x5A,

                    (ValType::I32, BinOp::Add, _) => 0x6A,
                    (ValType::I32, BinOp::Sub, _) => 0x6B,
                    (ValType::I32, BinOp::Mul, _) => 0x6C,
                    (ValType::I32, BinOp::Div, false) => 0x6D,
                    (ValType::I32, BinOp::Div, true) => 0x6E,
                    (ValType::I32, BinOp::Mod, false) => 0x6F,
                    (ValType::I32, BinOp::Mod, true) => 0x70,
                    (ValType::I32, BinOp::Eq, _) => 0x46,
                    (ValType::I32, BinOp::Ne, _) => 0x47,
                    (ValType::I32, BinOp::Lt, false) => 0x48,
                    (ValType::I32, BinOp::Lt, true) => 0x49,
                    (ValType::I32, BinOp::Gt, false) => 0x4A,
                    (ValType::I32, BinOp::Gt, true) => 0x4B,
                    (ValType::I32, BinOp::Le, false) => 0x4C,
                    (ValType::I32, BinOp::Le, true) => 0x4D,
                    (ValType::I32, BinOp::Ge, false) => 0x4E,
                    (ValType::I32, BinOp::Ge, true) => 0x4F,

                    _ => return Err(format!("wasm codegen: unsupported binary op {:?} on {:?}", op, common_vt)),
                };
                self.code.push(opcode);
                Ok(())
            }
            ExprKind::Cast { expr, ty } => {
                let from = self.infer_expr_ty(expr);
                self.emit_expr(expr)?;
                self.emit_cast(&from, ty)
            }
            ExprKind::Index { object, index } => {
                let ExprKind::Ident(vname) = &object.kind else {
                    return Err("wasm codegen: indexed object must be a variable".into());
                };
                let Some(LocalBinding::VecBuf { ptr_idx, len_idx, elem_ty }) = self.lookup(vname) else {
                    return Err(format!("wasm codegen: `{}` is not a Vec buffer", vname));
                };
                let idx_l = self.emit_index_to_i32_local(index)?;
                self.emit_elem_addr(ptr_idx, Some(len_idx), idx_l, &elem_ty)?;
                self.emit_load(&elem_ty)
            }
            ExprKind::FieldAccess { object, field } => {
                let ExprKind::Ident(oname) = &object.kind else {
                    return Err("wasm codegen: unsupported field access receiver".into());
                };
                match self.lookup(oname) {
                    Some(LocalBinding::SweepCursor { tbl_name, idx_local }) => {
                        let Some(LocalBinding::TableBuf { col_ptrs, len_idx }) = self.lookup(&tbl_name) else {
                            return Err(format!("wasm codegen: missing table `{}`", tbl_name));
                        };
                        let (ptr_idx, fty) = col_ptrs
                            .get(field)
                            .cloned()
                            .ok_or_else(|| format!("wasm codegen: unknown column `{}.{}`", tbl_name, field))?;
                        self.emit_elem_addr(ptr_idx, Some(len_idx), idx_local, &fty)?;
                        self.emit_load(&fty)
                    }
                    Some(LocalBinding::VecBuf { len_idx, .. })
                    | Some(LocalBinding::TableBuf { len_idx, .. })
                        if field == "len" =>
                    {
                        self.emit_local_get(len_idx);
                        self.code.push(0xAD); // i64.extend_i32_u
                        Ok(())
                    }
                    _ => Err(format!("wasm codegen: unsupported field access `{}.{}`", oname, field)),
                }
            }
            ExprKind::MethodCall { receiver, method, args, .. } if method == "len" && args.is_empty() => {
                let ExprKind::Ident(oname) = &receiver.kind else {
                    return Err("wasm codegen: `.len()` receiver must be a variable".into());
                };
                match self.lookup(oname) {
                    Some(LocalBinding::VecBuf { len_idx, .. })
                    | Some(LocalBinding::TableBuf { len_idx, .. }) => {
                        self.emit_local_get(len_idx);
                        self.code.push(0xAD); // i64.extend_i32_u
                        Ok(())
                    }
                    _ => Err(format!("wasm codegen: `.len()` unsupported on `{}`", oname)),
                }
            }
            ExprKind::Call { callee, args, .. } => {
                let ExprKind::Ident(fname) = &callee.kind else {
                    return Err("wasm codegen: indirect calls not supported".into());
                };
                self.emit_call(fname, args)
            }
            ExprKind::SweepReduce { var, table_expr, predicate, op, body, .. } => {
                let ExprKind::Ident(tbl_name) = &table_expr.kind else {
                    return Err("wasm codegen: sweep reduce table must be a variable".into());
                };
                let Some(LocalBinding::TableBuf { len_idx, .. }) = self.lookup(tbl_name) else {
                    return Err(format!("wasm codegen: `{}` is not a Table", tbl_name));
                };
                let res_ty = if e.ty != TypeExpr::Unknown {
                    e.ty.clone()
                } else {
                    match op {
                        ReduceOp::Count => TypeExpr::I64,
                        _ => self.infer_expr_ty(body),
                    }
                };
                let acc_vt = scalar_valtype(&res_ty)?;
                let acc = self.alloc_local(acc_vt);
                match (op, acc_vt) {
                    (ReduceOp::Sum, ValType::F64) => self.emit_f64_const(0.0),
                    (ReduceOp::Sum, ValType::F32) => self.emit_f32_const(0.0),
                    (ReduceOp::Sum, ValType::I64) | (ReduceOp::Count, ValType::I64) => self.emit_i64_const(0),
                    (ReduceOp::Sum, ValType::I32) | (ReduceOp::Count, ValType::I32) => self.emit_i32_const(0),
                    (ReduceOp::Min, ValType::F64) => self.emit_f64_const(f64::INFINITY),
                    (ReduceOp::Min, ValType::F32) => self.emit_f32_const(f32::INFINITY),
                    (ReduceOp::Min, ValType::I64) => self.emit_i64_const(i64::MAX),
                    (ReduceOp::Max, ValType::F64) => self.emit_f64_const(f64::NEG_INFINITY),
                    (ReduceOp::Max, ValType::F32) => self.emit_f32_const(f32::NEG_INFINITY),
                    (ReduceOp::Max, ValType::I64) => self.emit_i64_const(i64::MIN),
                    _ => self.emit_i64_const(0),
                }
                self.emit_local_set(acc);

                let idx = self.alloc_local(ValType::I32);
                self.emit_i32_const(0);
                self.emit_local_set(idx);

                // block { loop { br_if 1 (idx >= len); ...; idx++; br 0 } }
                self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
                self.depth += 2;
                self.emit_local_get(idx);
                self.emit_local_get(len_idx);
                self.code.push(0x4E); // i32.ge_s
                self.code.push(0x0D); // br_if 1
                self.emit_u32(1);

                self.push_scope();
                self.bind(
                    var.clone(),
                    LocalBinding::SweepCursor { tbl_name: tbl_name.clone(), idx_local: idx },
                );

                if let Some(pred) = predicate {
                    self.emit_expr(pred)?;
                    self.code.extend_from_slice(&[0x04, 0x40]);
                    self.depth += 1;
                }

                match op {
                    ReduceOp::Count => {
                        self.emit_local_get(acc);
                        if acc_vt == ValType::I64 {
                            self.emit_i64_const(1);
                            self.code.push(0x7C);
                        } else {
                            self.emit_i32_const(1);
                            self.code.push(0x6A);
                        }
                        self.emit_local_set(acc);
                    }
                    ReduceOp::Sum => {
                        self.emit_local_get(acc);
                        let bty = self.infer_expr_ty(body);
                        self.emit_expr(body)?;
                        self.emit_cast(&bty, &res_ty)?;
                        self.code.push(match acc_vt {
                            ValType::F64 => 0xA0,
                            ValType::F32 => 0x92,
                            ValType::I64 => 0x7C,
                            ValType::I32 => 0x6A,
                        });
                        self.emit_local_set(acc);
                    }
                    ReduceOp::Min => {
                        let tmp = self.alloc_local(acc_vt);
                        let bty = self.infer_expr_ty(body);
                        self.emit_expr(body)?;
                        self.emit_cast(&bty, &res_ty)?;
                        self.emit_local_set(tmp);
                        self.emit_local_get(tmp);
                        self.emit_local_get(acc);
                        self.emit_local_get(tmp);
                        self.emit_local_get(acc);
                        self.code.push(match acc_vt {
                            ValType::F64 => 0x63,
                            ValType::F32 => 0x5D,
                            ValType::I64 => 0x53,
                            ValType::I32 => 0x48,
                        });
                        self.code.push(0x1B); // select
                        self.emit_local_set(acc);
                    }
                    ReduceOp::Max => {
                        let tmp = self.alloc_local(acc_vt);
                        let bty = self.infer_expr_ty(body);
                        self.emit_expr(body)?;
                        self.emit_cast(&bty, &res_ty)?;
                        self.emit_local_set(tmp);
                        self.emit_local_get(tmp);
                        self.emit_local_get(acc);
                        self.emit_local_get(tmp);
                        self.emit_local_get(acc);
                        self.code.push(match acc_vt {
                            ValType::F64 => 0x64,
                            ValType::F32 => 0x5E,
                            ValType::I64 => 0x55,
                            ValType::I32 => 0x4A,
                        });
                        self.code.push(0x1B); // select
                        self.emit_local_set(acc);
                    }
                }

                if predicate.is_some() {
                    self.code.push(0x0B); // end if
                    self.depth -= 1;
                }
                self.pop_scope();

                // idx += 1
                self.emit_local_get(idx);
                self.emit_i32_const(1);
                self.code.push(0x6A);
                self.emit_local_set(idx);
                self.code.push(0x0C); // br 0
                self.emit_u32(0);
                self.code.extend_from_slice(&[0x0B, 0x0B]); // end loop, end block
                self.depth -= 2;

                self.emit_local_get(acc);
                Ok(())
            }
            ExprKind::Block(stmts, tail) => {
                self.push_scope();
                for s in stmts {
                    self.emit_stmt(s)?;
                }
                if let Some(t) = tail {
                    self.emit_expr(t)?;
                }
                self.pop_scope();
                Ok(())
            }
            ExprKind::MutArg(inner) => self.emit_expr(inner),
            other => Err(format!("wasm codegen: unsupported expression {:?}", std::mem::discriminant(other))),
        }
    }

    fn emit_call(&mut self, fname: &str, args: &[Expr]) -> Result<(), String> {
        // Built-in Wasm native math & conversions
        match fname {
            "sqrt" if args.len() == 1 => {
                self.emit_expr(&args[0])?;
                self.code.push(0x9F); // f64.sqrt
                return Ok(());
            }
            "abs_f64" | "fabs" if args.len() == 1 => {
                self.emit_expr(&args[0])?;
                self.code.push(0x99); // f64.abs
                return Ok(());
            }
            "floor" if args.len() == 1 => {
                self.emit_expr(&args[0])?;
                self.code.push(0x9C); // f64.floor
                return Ok(());
            }
            "ceil" if args.len() == 1 => {
                self.emit_expr(&args[0])?;
                self.code.push(0x9B); // f64.ceil
                return Ok(());
            }
            "min_f64" if args.len() == 2 => {
                self.emit_expr(&args[0])?;
                self.emit_expr(&args[1])?;
                self.code.push(0xA4); // f64.min
                return Ok(());
            }
            "max_f64" if args.len() == 2 => {
                self.emit_expr(&args[0])?;
                self.emit_expr(&args[1])?;
                self.code.push(0xA5); // f64.max
                return Ok(());
            }
            "clamp_f64" if args.len() == 3 => {
                self.emit_expr(&args[0])?;
                self.emit_expr(&args[1])?;
                self.code.push(0xA5); // max(x, lo)
                self.emit_expr(&args[2])?;
                self.code.push(0xA4); // min(..., hi)
                return Ok(());
            }
            "abs_i64" if args.len() == 1 => {
                let tmp = self.alloc_local(ValType::I64);
                self.emit_expr(&args[0])?;
                self.emit_local_tee(tmp);
                self.emit_i64_const(0);
                self.emit_local_get(tmp);
                self.code.push(0x7D); // 0 - tmp
                self.emit_local_get(tmp);
                self.emit_i64_const(0);
                self.code.push(0x59); // tmp >= 0
                self.code.push(0x1B); // select
                return Ok(());
            }
            "min_i64" if args.len() == 2 => {
                let a = self.alloc_local(ValType::I64);
                let b = self.alloc_local(ValType::I64);
                self.emit_expr(&args[0])?;
                self.emit_local_set(a);
                self.emit_expr(&args[1])?;
                self.emit_local_set(b);
                self.emit_local_get(a);
                self.emit_local_get(b);
                self.emit_local_get(a);
                self.emit_local_get(b);
                self.code.push(0x53); // i64.lt_s
                self.code.push(0x1B);
                return Ok(());
            }
            "max_i64" if args.len() == 2 => {
                let a = self.alloc_local(ValType::I64);
                let b = self.alloc_local(ValType::I64);
                self.emit_expr(&args[0])?;
                self.emit_local_set(a);
                self.emit_expr(&args[1])?;
                self.emit_local_set(b);
                self.emit_local_get(a);
                self.emit_local_get(b);
                self.emit_local_get(a);
                self.emit_local_get(b);
                self.code.push(0x55); // i64.gt_s
                self.code.push(0x1B);
                return Ok(());
            }
            "to_f64" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::F64);
            }
            "to_i64" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::I64);
            }
            "to_f32" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::F32);
            }
            "to_i32" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::I32);
            }
            "to_u64" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::U64);
            }
            "to_u32" if args.len() == 1 => {
                let from = self.infer_expr_ty(&args[0]);
                self.emit_expr(&args[0])?;
                return self.emit_cast(&from, &TypeExpr::U32);
            }
            _ => {}
        }

        if let Some(&imp_idx) = self.math_imports.get(fname) {
            for a in args {
                let aty = self.infer_expr_ty(a);
                self.emit_expr(a)?;
                self.emit_cast(&aty, &TypeExpr::F64)?;
            }
            self.code.push(0x10);
            self.emit_u32(imp_idx);
            return Ok(());
        }

        if let Some(&fn_idx) = self.fn_indices.get(fname) {
            let (callee_def, _) = self.fn_sigs[fname];
            if args.len() != callee_def.params.len() {
                return Err(format!("wasm codegen: arity mismatch calling `{}`", fname));
            }
            for (a, p) in args.iter().zip(callee_def.params.iter()) {
                match &p.ty {
                    TypeExpr::Vec(_) => {
                        let inner = match &a.kind {
                            ExprKind::MutArg(x) => x.as_ref(),
                            _ => a,
                        };
                        let ExprKind::Ident(vn) = &inner.kind else {
                            return Err("wasm codegen: Vec arg must be variable".into());
                        };
                        let Some(LocalBinding::VecBuf { ptr_idx, len_idx, .. }) = self.lookup(vn) else {
                            return Err(format!("wasm codegen: `{}` is not a Vec", vn));
                        };
                        self.emit_local_get(ptr_idx);
                        self.emit_local_get(len_idx);
                    }
                    TypeExpr::Table(ti) => {
                        let inner = match &a.kind {
                            ExprKind::MutArg(x) => x.as_ref(),
                            _ => a,
                        };
                        let ExprKind::Ident(tn) = &inner.kind else {
                            return Err("wasm codegen: Table arg must be variable".into());
                        };
                        let Some(LocalBinding::TableBuf { col_ptrs, len_idx }) = self.lookup(tn) else {
                            return Err(format!("wasm codegen: `{}` is not a Table", tn));
                        };
                        let TypeExpr::Named(sname) = ti.as_ref() else {
                            return Err("wasm codegen: invalid table type".into());
                        };
                        for (fld, _) in &self.env.structs[sname].fields {
                            let (pidx, _) = col_ptrs[fld];
                            self.emit_local_get(pidx);
                        }
                        self.emit_local_get(len_idx);
                    }
                    other => {
                        let aty = self.infer_expr_ty(a);
                        self.emit_expr(a)?;
                        self.emit_cast(&aty, other)?;
                    }
                }
            }
            self.code.push(0x10);
            self.emit_u32(fn_idx);
            return Ok(());
        }

        Err(format!("wasm codegen: unsupported call `{}` (Wasm backend supports pure numeric/SoA/Vec kernels + math builtins)", fname))
    }

    fn emit_assign_op(&mut self, op: AssignOp, ty: &TypeExpr) -> Result<(), String> {
        if op == AssignOp::Assign {
            return Ok(());
        }
        let vt = scalar_valtype(ty)?;
        let opcode = match (vt, op) {
            (ValType::F64, AssignOp::AddAssign) => 0xA0,
            (ValType::F64, AssignOp::SubAssign) => 0xA1,
            (ValType::F64, AssignOp::MulAssign) => 0xA2,
            (ValType::F64, AssignOp::DivAssign) => 0xA3,
            (ValType::F32, AssignOp::AddAssign) => 0x92,
            (ValType::F32, AssignOp::SubAssign) => 0x93,
            (ValType::F32, AssignOp::MulAssign) => 0x94,
            (ValType::F32, AssignOp::DivAssign) => 0x95,
            (ValType::I64, AssignOp::AddAssign) => 0x7C,
            (ValType::I64, AssignOp::SubAssign) => 0x7D,
            (ValType::I64, AssignOp::MulAssign) => 0x7E,
            (ValType::I64, AssignOp::DivAssign) => if is_unsigned(ty) { 0x80 } else { 0x7F },
            (ValType::I32, AssignOp::AddAssign) => 0x6A,
            (ValType::I32, AssignOp::SubAssign) => 0x6B,
            (ValType::I32, AssignOp::MulAssign) => 0x6C,
            (ValType::I32, AssignOp::DivAssign) => if is_unsigned(ty) { 0x6E } else { 0x6D },
            _ => return Err("wasm codegen: unsupported compound assignment".into()),
        };
        self.code.push(opcode);
        Ok(())
    }

    fn emit_stmt(&mut self, s: &Stmt) -> Result<(), String> {
        match s {
            Stmt::Let { name, ty, value, resolved_ty, .. } => {
                let target_ty = if *resolved_ty != TypeExpr::Unknown {
                    resolved_ty.clone()
                } else if let Some(t) = ty {
                    t.clone()
                } else {
                    self.infer_expr_ty(value)
                };
                let vt = scalar_valtype(&target_ty)?;
                let idx = self.alloc_local(vt);
                let vty = self.infer_expr_ty(value);
                self.emit_expr(value)?;
                self.emit_cast(&vty, &target_ty)?;
                self.emit_local_set(idx);
                self.bind(name.clone(), LocalBinding::Scalar { idx, ty: target_ty });
                Ok(())
            }
            Stmt::Assign { target, op, value, .. } => {
                match &target.kind {
                    ExprKind::Ident(n) => {
                        let Some(LocalBinding::Scalar { idx, ty }) = self.lookup(n) else {
                            return Err(format!("wasm codegen: cannot assign to `{}`", n));
                        };
                        if *op != AssignOp::Assign {
                            self.emit_local_get(idx);
                        }
                        let vty = self.infer_expr_ty(value);
                        self.emit_expr(value)?;
                        self.emit_cast(&vty, &ty)?;
                        self.emit_assign_op(*op, &ty)?;
                        self.emit_local_set(idx);
                        Ok(())
                    }
                    ExprKind::Index { object, index } => {
                        let ExprKind::Ident(vname) = &object.kind else {
                            return Err("wasm codegen: indexed assignment requires variable".into());
                        };
                        let Some(LocalBinding::VecBuf { ptr_idx, len_idx, elem_ty }) = self.lookup(vname) else {
                            return Err(format!("wasm codegen: `{}` is not a Vec", vname));
                        };
                        let idx_l = self.emit_index_to_i32_local(index)?;
                        let addr_l = self.alloc_local(ValType::I32);
                        self.emit_elem_addr(ptr_idx, Some(len_idx), idx_l, &elem_ty)?;
                        self.emit_local_tee(addr_l);
                        if *op != AssignOp::Assign {
                            self.emit_local_get(addr_l);
                            self.emit_load(&elem_ty)?;
                        }
                        let vty = self.infer_expr_ty(value);
                        self.emit_expr(value)?;
                        self.emit_cast(&vty, &elem_ty)?;
                        self.emit_assign_op(*op, &elem_ty)?;
                        self.emit_store(&elem_ty)
                    }
                    ExprKind::FieldAccess { object, field } => {
                        let ExprKind::Ident(oname) = &object.kind else {
                            return Err("wasm codegen: unsupported field assignment receiver".into());
                        };
                        let Some(LocalBinding::SweepCursor { tbl_name, idx_local }) = self.lookup(oname) else {
                            return Err(format!("wasm codegen: cannot assign field `{}.{}`", oname, field));
                        };
                        let Some(LocalBinding::TableBuf { col_ptrs, len_idx }) = self.lookup(&tbl_name) else {
                            return Err(format!("wasm codegen: missing table `{}`", tbl_name));
                        };
                        let (ptr_idx, fty) = col_ptrs
                            .get(field)
                            .cloned()
                            .ok_or_else(|| format!("wasm codegen: unknown column `{}.{}`", tbl_name, field))?;
                        let addr_l = self.alloc_local(ValType::I32);
                        self.emit_elem_addr(ptr_idx, Some(len_idx), idx_local, &fty)?;
                        self.emit_local_tee(addr_l);
                        if *op != AssignOp::Assign {
                            self.emit_local_get(addr_l);
                            self.emit_load(&fty)?;
                        }
                        let vty = self.infer_expr_ty(value);
                        self.emit_expr(value)?;
                        self.emit_cast(&vty, &fty)?;
                        self.emit_assign_op(*op, &fty)?;
                        self.emit_store(&fty)
                    }
                    _ => Err("wasm codegen: unsupported assignment target".into()),
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                self.emit_expr(cond)?;
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.depth += 1;
                self.push_scope();
                for st in then_body {
                    self.emit_stmt(st)?;
                }
                self.pop_scope();
                if let Some(eb) = else_body {
                    self.code.push(0x05);
                    self.push_scope();
                    for st in eb {
                        self.emit_stmt(st)?;
                    }
                    self.pop_scope();
                }
                self.code.push(0x0B);
                self.depth -= 1;
                Ok(())
            }
            Stmt::While { cond, body, .. } => {
                let outer_block_d = self.depth;
                self.code.extend_from_slice(&[0x02, 0x40]); // block
                self.depth += 1;
                let loop_d = self.depth;
                self.code.extend_from_slice(&[0x03, 0x40]); // loop
                self.depth += 1;

                self.emit_expr(cond)?;
                self.code.push(0x45); // i32.eqz
                self.code.push(0x0D); // br_if outer block
                self.emit_u32(self.depth - 1 - outer_block_d);

                let cont_block_d = self.depth;
                self.code.extend_from_slice(&[0x02, 0x40]); // inner block for continue
                self.depth += 1;
                self.loop_stack.push(LoopTarget {
                    break_depth: outer_block_d,
                    continue_depth: cont_block_d,
                });
                self.push_scope();
                for st in body {
                    self.emit_stmt(st)?;
                }
                self.pop_scope();
                self.loop_stack.pop();
                self.code.push(0x0B); // end cont_block
                self.depth -= 1;

                self.code.push(0x0C); // br loop
                self.emit_u32(self.depth - 1 - loop_d);
                self.code.extend_from_slice(&[0x0B, 0x0B]); // end loop, end outer block
                self.depth -= 2;
                Ok(())
            }
            Stmt::ForRange { var, start, end, inclusive, body, .. } => {
                let i_local = self.alloc_local(ValType::I64);
                let end_local = self.alloc_local(ValType::I64);
                let st_ty = self.infer_expr_ty(start);
                self.emit_expr(start)?;
                self.emit_cast(&st_ty, &TypeExpr::I64)?;
                self.emit_local_set(i_local);
                let en_ty = self.infer_expr_ty(end);
                self.emit_expr(end)?;
                self.emit_cast(&en_ty, &TypeExpr::I64)?;
                self.emit_local_set(end_local);

                let outer_block_d = self.depth;
                self.code.extend_from_slice(&[0x02, 0x40]);
                self.depth += 1;
                let loop_d = self.depth;
                self.code.extend_from_slice(&[0x03, 0x40]);
                self.depth += 1;

                self.emit_local_get(i_local);
                self.emit_local_get(end_local);
                self.code.push(if *inclusive { 0x55 } else { 0x59 }); // i64.gt_s / i64.ge_s
                self.code.push(0x0D);
                self.emit_u32(self.depth - 1 - outer_block_d);

                let cont_block_d = self.depth;
                self.code.extend_from_slice(&[0x02, 0x40]);
                self.depth += 1;
                self.loop_stack.push(LoopTarget {
                    break_depth: outer_block_d,
                    continue_depth: cont_block_d,
                });
                self.push_scope();
                self.bind(var.clone(), LocalBinding::Scalar { idx: i_local, ty: TypeExpr::I64 });
                for st in body {
                    self.emit_stmt(st)?;
                }
                self.pop_scope();
                self.loop_stack.pop();
                self.code.push(0x0B); // end cont_block
                self.depth -= 1;

                self.emit_local_get(i_local);
                self.emit_i64_const(1);
                self.code.push(0x7C); // i64.add
                self.emit_local_set(i_local);
                self.code.push(0x0C);
                self.emit_u32(self.depth - 1 - loop_d);
                self.code.extend_from_slice(&[0x0B, 0x0B]);
                self.depth -= 2;
                Ok(())
            }
            Stmt::Sweep(sw) => {
                let ExprKind::Ident(tbl_name) = &sw.table_expr.kind else {
                    return Err("wasm codegen: sweep table must be a variable".into());
                };
                self.emit_sweep_stages(
                    &sw.var,
                    tbl_name,
                    &[(sw.predicate.as_ref(), sw.body.as_slice())],
                )
            }
            Stmt::FusedSweep(fs) => {
                let stages: Vec<(Option<&Expr>, &[Stmt])> = fs
                    .stages
                    .iter()
                    .map(|st| (st.predicate.as_ref(), st.body.as_slice()))
                    .collect();
                self.emit_sweep_stages(&fs.var, &fs.table_var, &stages)
            }
            Stmt::Break { .. } => {
                let tgt = self.loop_stack.last().ok_or("wasm codegen: `break` outside loop")?;
                let rel = self.depth - 1 - tgt.break_depth;
                self.code.push(0x0C);
                self.emit_u32(rel);
                Ok(())
            }
            Stmt::Continue { .. } => {
                let tgt = self.loop_stack.last().ok_or("wasm codegen: `continue` outside loop")?;
                let rel = self.depth - 1 - tgt.continue_depth;
                self.code.push(0x0C);
                self.emit_u32(rel);
                Ok(())
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    let vty = self.infer_expr_ty(v);
                    self.emit_expr(v)?;
                    self.emit_cast(&vty, &self.ret_ty.clone())?;
                }
                self.code.push(0x0F); // return
                Ok(())
            }
            Stmt::Assert { cond, .. } => {
                if !self.elide_bounds {
                    self.emit_expr(cond)?;
                    self.code.push(0x45); // i32.eqz
                    self.code.extend_from_slice(&[0x04, 0x40, 0x00, 0x0B]);
                }
                Ok(())
            }
            Stmt::ExprStmt { expr, .. } => {
                self.emit_expr(expr)?;
                if expr.ty != TypeExpr::Void {
                    self.code.push(0x1A); // drop
                }
                Ok(())
            }
            Stmt::Provide { .. } => Err("wasm codegen: `provide` effect handlers are not supported in Wasm".into()),
        }
    }

    fn emit_sweep_stages(
        &mut self,
        var: &str,
        tbl_name: &str,
        stages: &[(Option<&Expr>, &[Stmt])],
    ) -> Result<(), String> {
        let Some(LocalBinding::TableBuf { len_idx, .. }) = self.lookup(tbl_name) else {
            return Err(format!("wasm codegen: `{}` is not a Table", tbl_name));
        };
        let idx = self.alloc_local(ValType::I32);
        self.emit_i32_const(0);
        self.emit_local_set(idx);

        self.code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
        self.depth += 2;
        self.emit_local_get(idx);
        self.emit_local_get(len_idx);
        self.code.push(0x4E); // i32.ge_s
        self.code.push(0x0D);
        self.emit_u32(1);

        self.push_scope();
        self.bind(
            var.to_string(),
            LocalBinding::SweepCursor { tbl_name: tbl_name.to_string(), idx_local: idx },
        );
        for (pred, body) in stages {
            if let Some(p) = pred {
                self.emit_expr(p)?;
                self.code.extend_from_slice(&[0x04, 0x40]);
                self.depth += 1;
            }
            for st in *body {
                self.emit_stmt(st)?;
            }
            if pred.is_some() {
                self.code.push(0x0B);
                self.depth -= 1;
            }
        }
        self.pop_scope();

        self.emit_local_get(idx);
        self.emit_i32_const(1);
        self.code.push(0x6A);
        self.emit_local_set(idx);
        self.code.push(0x0C);
        self.emit_u32(0);
        self.code.extend_from_slice(&[0x0B, 0x0B]);
        self.depth -= 2;
        Ok(())
    }

    fn finish(mut self) -> Vec<u8> {
        if self.ret_ty != TypeExpr::Void {
            self.code.push(0x00); // unreachable fallthrough guard for V8 stack validator
        }
        self.code.push(0x0B); // end function

        // Run-length encode extra locals
        let mut groups: Vec<(u32, ValType)> = Vec::new();
        for vt in self.extra_locals {
            if let Some((cnt, last_vt)) = groups.last_mut() {
                if *last_vt == vt {
                    *cnt += 1;
                    continue;
                }
            }
            groups.push((1, vt));
        }

        let mut body = Vec::new();
        encode_uleb128(groups.len() as u64, &mut body);
        for (cnt, vt) in groups {
            encode_uleb128(cnt as u64, &mut body);
            body.push(vt.byte());
        }
        body.extend_from_slice(&self.code);
        body
    }
}

// ---------------------------------------------------------------------------
// Module assembly
// ---------------------------------------------------------------------------

pub fn emit_wasm_module(
    program: &Program,
    env: &TypeEnv,
    verified: bool,
    verified_fns: &BTreeSet<String>,
) -> Result<WasmOutput, String> {
    let exports = ffi_gen::exported_fns(program);
    if exports.is_empty() {
        return Err("wasm codegen: no `export fn` found; mark functions with `export fn` to compile to WebAssembly".into());
    }

    let mut all_fns: BTreeMap<String, &FnDef> = BTreeMap::new();
    let mut consts: BTreeMap<String, &ConstDef> = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) if f.receiver.is_none() => {
                all_fns.insert(f.name.clone(), f);
            }
            Item::Const(c) => {
                consts.insert(c.name.clone(), c);
            }
            _ => {}
        }
    }

    // BFS transitive reachable functions from `export fn`s
    let mut reachable_order: Vec<&FnDef> = Vec::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = exports.iter().map(|f| f.name.clone()).collect();
    let mut math_set: BTreeSet<String> = BTreeSet::new();

    while let Some(name) = queue.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let Some(&f) = all_fns.get(&name) else { continue };
        reachable_order.push(f);
        let mut callees = BTreeSet::new();
        collect_callees_stmts(&f.body, &mut callees, &mut math_set);
        for c in callees {
            if all_fns.contains_key(&c) && !visited.contains(&c) {
                queue.push(c);
            }
        }
    }

    let mut reg = TypeRegistry::new();
    let mut import_list: Vec<String> = math_set.into_iter().collect();
    import_list.sort();

    let mut math_imports: BTreeMap<String, u32> = BTreeMap::new();
    let mut import_type_ids: Vec<u32> = Vec::new();
    for (idx, mname) in import_list.iter().enumerate() {
        let (ps, rs) = imported_math_sig(mname).unwrap();
        import_type_ids.push(reg.intern(FuncType { params: ps, results: rs }));
        math_imports.insert(mname.clone(), idx as u32);
    }
    let num_imports = import_list.len() as u32;

    // Defined fn 0: kolvyr_alloc(i32) -> i32
    let alloc_type = reg.intern(FuncType { params: vec![ValType::I32], results: vec![ValType::I32] });
    let alloc_fn_idx = num_imports;

    // Defined fn 1: kolvyr_reset_heap() -> ()
    let reset_type = reg.intern(FuncType { params: vec![], results: vec![] });
    let reset_fn_idx = num_imports + 1;

    // User functions: defined fns 2..
    let mut fn_indices: BTreeMap<String, u32> = BTreeMap::new();
    let mut fn_sigs: BTreeMap<String, (&FnDef, Vec<ValType>)> = BTreeMap::new();
    let mut def_type_ids: Vec<u32> = vec![alloc_type, reset_type];

    for (i, f) in reachable_order.iter().enumerate() {
        let ft = fn_wasm_type(f, env)?;
        let tid = reg.intern(ft.clone());
        def_type_ids.push(tid);
        fn_indices.insert(f.name.clone(), num_imports + 2 + i as u32);
        fn_sigs.insert(f.name.clone(), (*f, ft.params));
    }

    // Compile function bodies
    let mut code_bodies: Vec<Vec<u8>> = vec![emit_alloc_body(), emit_reset_heap_body()];
    for f in &reachable_order {
        let param_count = fn_sigs[&f.name].1.len() as u32;
        let elide_bounds = verified && verified_fns.contains(&f.name);
        let mut fc = FnCompiler {
            env,
            consts: &consts,
            fn_indices: &fn_indices,
            fn_sigs: &fn_sigs,
            math_imports: &math_imports,
            elide_bounds,
            param_local_count: param_count,
            extra_locals: Vec::new(),
            scopes: Vec::new(),
            depth: 0,
            loop_stack: Vec::new(),
            code: Vec::new(),
            ret_ty: f.ret.clone(),
        };
        fc.push_scope();
        let mut next_p = 0u32;
        for p in &f.params {
            match &p.ty {
                TypeExpr::Vec(inner) => {
                    fc.bind(
                        p.name.clone(),
                        LocalBinding::VecBuf {
                            ptr_idx: next_p,
                            len_idx: next_p + 1,
                            elem_ty: (**inner).clone(),
                        },
                    );
                    next_p += 2;
                }
                TypeExpr::Table(inner) => {
                    let TypeExpr::Named(sname) = inner.as_ref() else {
                        return Err("wasm codegen: invalid table struct".into());
                    };
                    let mut col_ptrs = BTreeMap::new();
                    for (fld, fty) in &env.structs[sname].fields {
                        col_ptrs.insert(fld.clone(), (next_p, fty.clone()));
                        next_p += 1;
                    }
                    fc.bind(p.name.clone(), LocalBinding::TableBuf { col_ptrs, len_idx: next_p });
                    next_p += 1;
                }
                other => {
                    fc.bind(
                        p.name.clone(),
                        LocalBinding::Scalar { idx: next_p, ty: other.clone() },
                    );
                    next_p += 1;
                }
            }
        }
        for st in &f.body {
            fc.emit_stmt(st)?;
        }
        code_bodies.push(fc.finish());
    }

    // Encode binary sections in ascending order: 1, 2, 3, 5, 6, 7, 10
    let mut wasm = Vec::from(&b"\0asm\x01\0\0\0"[..]);

    // Section 1: Type
    let mut sec1 = Vec::new();
    encode_uleb128(reg.types.len() as u64, &mut sec1);
    for ft in &reg.types {
        sec1.push(0x60);
        encode_uleb128(ft.params.len() as u64, &mut sec1);
        for p in &ft.params {
            sec1.push(p.byte());
        }
        encode_uleb128(ft.results.len() as u64, &mut sec1);
        for r in &ft.results {
            sec1.push(r.byte());
        }
    }
    push_section(1, &sec1, &mut wasm);

    // Section 2: Import (only if transcendental math used)
    if !import_list.is_empty() {
        let mut sec2 = Vec::new();
        encode_uleb128(import_list.len() as u64, &mut sec2);
        for (mname, tid) in import_list.iter().zip(import_type_ids.iter()) {
            push_name("env", &mut sec2);
            push_name(mname, &mut sec2);
            sec2.push(0x00); // func import
            encode_uleb128(*tid as u64, &mut sec2);
        }
        push_section(2, &sec2, &mut wasm);
    }

    // Section 3: Function
    let mut sec3 = Vec::new();
    encode_uleb128(def_type_ids.len() as u64, &mut sec3);
    for tid in &def_type_ids {
        encode_uleb128(*tid as u64, &mut sec3);
    }
    push_section(3, &sec3, &mut wasm);

    // Section 5: Memory (1 memory, min 16 pages = 1 MiB, no max)
    let sec5 = [0x01u8, 0x00, 16];
    push_section(5, &sec5, &mut wasm);

    // Section 6: Global ($heap_ptr: mut i32 = 1024)
    let mut sec6 = Vec::new();
    encode_uleb128(1, &mut sec6);
    sec6.push(ValType::I32.byte());
    sec6.push(0x01); // mutable
    sec6.push(0x41); // i32.const
    encode_sleb128(1024, &mut sec6);
    sec6.push(0x0B); // end
    push_section(6, &sec6, &mut wasm);

    // Section 7: Export
    let mut export_names = vec!["memory".into(), "kolvyr_alloc".into(), "kolvyr_reset_heap".into()];
    let mut sec7 = Vec::new();
    encode_uleb128((3 + exports.len()) as u64, &mut sec7);
    push_name("memory", &mut sec7);
    sec7.push(0x02);
    encode_uleb128(0, &mut sec7);
    push_name("kolvyr_alloc", &mut sec7);
    sec7.push(0x00);
    encode_uleb128(alloc_fn_idx as u64, &mut sec7);
    push_name("kolvyr_reset_heap", &mut sec7);
    sec7.push(0x00);
    encode_uleb128(reset_fn_idx as u64, &mut sec7);
    for f in &exports {
        let ename = format!("kolvyr_{}", f.name);
        export_names.push(ename.clone());
        push_name(&ename, &mut sec7);
        sec7.push(0x00);
        encode_uleb128(fn_indices[&f.name] as u64, &mut sec7);
    }
    push_section(7, &sec7, &mut wasm);

    // Section 10: Code
    let mut sec10 = Vec::new();
    encode_uleb128(code_bodies.len() as u64, &mut sec10);
    for body in &code_bodies {
        encode_uleb128(body.len() as u64, &mut sec10);
        sec10.extend_from_slice(body);
    }
    push_section(10, &sec10, &mut wasm);

    // Human-readable WAT summary
    let mut wat = String::new();
    let _ = writeln!(wat, "(module");
    let _ = writeln!(wat, "  ;; Kolvyr v0.5.0 WebAssembly 1.0 module (verified={})", verified);
    for mname in &import_list {
        let (ps, rs) = imported_math_sig(mname).unwrap();
        let p_s: Vec<&str> = ps.iter().map(|v| v.wat()).collect();
        let r_s: Vec<&str> = rs.iter().map(|v| v.wat()).collect();
        let _ = writeln!(
            wat,
            "  (import \"env\" \"{}\" (func ${} (param {}) (result {})))",
            mname,
            mname,
            p_s.join(" "),
            r_s.join(" ")
        );
    }
    let _ = writeln!(wat, "  (memory (export \"memory\") 16)");
    let _ = writeln!(wat, "  (global $heap_ptr (mut i32) (i32.const 1024))");
    let _ = writeln!(wat, "  (func (export \"kolvyr_alloc\") (param i32) (result i32) ;; bump allocator)");
    let _ = writeln!(wat, "  (func (export \"kolvyr_reset_heap\") ;; resets heap_ptr to 1024)");
    for f in &reachable_order {
        let ft = &fn_sigs[&f.name].1;
        let p_s: Vec<&str> = ft.iter().map(|v| v.wat()).collect();
        let r_s = if f.ret == TypeExpr::Void {
            String::new()
        } else {
            format!(" (result {})", scalar_valtype(&f.ret)?.wat())
        };
        let exp_s = if f.is_export {
            format!(" (export \"kolvyr_{}\")", f.name)
        } else {
            String::new()
        };
        let _ = writeln!(
            wat,
            "  (func ${}{} (param {}){} ;; {} bytes)",
            f.name,
            exp_s,
            p_s.join(" "),
            r_s,
            code_bodies[2 + reachable_order.iter().position(|x| x.name == f.name).unwrap()].len()
        );
    }
    let _ = writeln!(wat, ")");

    Ok(WasmOutput { wasm_bytes: wasm, wat_text: wat, imports: import_list, exports: export_names })
}

// ---------------------------------------------------------------------------
// TypeScript (.ts) and ESM JavaScript (.mjs) wrapper emitter
// ---------------------------------------------------------------------------

fn is_scalar_ty(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F64 | TypeExpr::F32 | TypeExpr::Bool
    )
}

fn collect_guard_floats(e: &Expr, pmap: &BTreeMap<String, &Param>, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Forall { .. } | ExprKind::Old(_) => {}
        ExprKind::Ident(n) => {
            if let Some(p) = pmap.get(n) {
                if p.ty.is_float() {
                    out.insert(n.clone());
                }
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_guard_floats(left, pmap, out);
            collect_guard_floats(right, pmap, out);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => collect_guard_floats(expr, pmap, out),
        _ => {}
    }
}

fn expr_to_js_guard(e: &Expr, pmap: &BTreeMap<String, &Param>, use_bigint: bool) -> Option<String> {
    match &e.kind {
        ExprKind::Int(n) => {
            if use_bigint {
                Some(format!("{}n", n))
            } else {
                Some(n.to_string())
            }
        }
        ExprKind::Float(f) => {
            let s = format!("{}", f);
            Some(if s.contains('.') || s.contains('e') || s.contains('E') { s } else { format!("{}.0", s) })
        }
        ExprKind::Bool(b) => Some(if *b { "true".into() } else { "false".into() }),
        ExprKind::Ident(n) => {
            let p = pmap.get(n)?;
            if !is_scalar_ty(&p.ty) {
                return None;
            }
            if use_bigint && matches!(p.ty, TypeExpr::I64 | TypeExpr::U64) {
                Some(format!("BigInt({})", n))
            } else {
                Some(n.clone())
            }
        }
        ExprKind::MethodCall { receiver, method, args, .. } if method == "len" && args.is_empty() => {
            if let ExprKind::Ident(n) = &receiver.kind {
                let p = pmap.get(n)?;
                if matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                    let s = format!("_{}_len", n);
                    return Some(if use_bigint { format!("BigInt({})", s) } else { s });
                }
            }
            None
        }
        ExprKind::FieldAccess { object, field } if field == "len" => {
            if let ExprKind::Ident(n) = &object.kind {
                let p = pmap.get(n)?;
                if matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                    let s = format!("_{}_len", n);
                    return Some(if use_bigint { format!("BigInt({})", s) } else { s });
                }
            }
            None
        }
        ExprKind::Unary { op, expr } => {
            let inner = expr_to_js_guard(expr, pmap, use_bigint)?;
            match op {
                UnaryOp::Neg => Some(format!("(-({}))", inner)),
                UnaryOp::Not => Some(format!("(!({}))", inner)),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = expr_to_js_guard(left, pmap, use_bigint)?;
            let r = expr_to_js_guard(right, pmap, use_bigint)?;
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Eq => "===",
                BinOp::Ne => "!==",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
            };
            Some(format!("(({}) {} ({}))", l, sym, r))
        }
        _ => None,
    }
}

fn guard_uses_bigint(e: &Expr, pmap: &BTreeMap<String, &Param>) -> bool {
    match &e.kind {
        ExprKind::Ident(n) => pmap
            .get(n)
            .map(|p| matches!(p.ty, TypeExpr::I64 | TypeExpr::U64))
            .unwrap_or(false),
        ExprKind::Binary { left, right, .. } => {
            guard_uses_bigint(left, pmap) || guard_uses_bigint(right, pmap)
        }
        ExprKind::Unary { expr, .. } => guard_uses_bigint(expr, pmap),
        _ => false,
    }
}

fn guard_uses_float(e: &Expr, pmap: &BTreeMap<String, &Param>) -> bool {
    match &e.kind {
        ExprKind::Float(_) => true,
        ExprKind::Ident(n) => pmap.get(n).map(|p| p.ty.is_float()).unwrap_or(false),
        ExprKind::Binary { left, right, .. } => {
            guard_uses_float(left, pmap) || guard_uses_float(right, pmap)
        }
        ExprKind::Unary { expr, .. } => guard_uses_float(expr, pmap),
        _ => false,
    }
}

fn typed_array_ctor(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::F64 => "Float64Array",
        TypeExpr::F32 => "Float32Array",
        TypeExpr::I64 => "BigInt64Array",
        TypeExpr::U64 => "BigUint64Array",
        TypeExpr::I32 => "Int32Array",
        TypeExpr::U32 => "Uint32Array",
        TypeExpr::Bool => "Uint8Array",
        _ => "Float64Array",
    }
}

fn ts_buf_type(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::F64 => "Float64Array | number[]",
        TypeExpr::F32 => "Float32Array | number[]",
        TypeExpr::I64 => "BigInt64Array | bigint[]",
        TypeExpr::U64 => "BigUint64Array | bigint[]",
        TypeExpr::I32 => "Int32Array | number[]",
        TypeExpr::U32 => "Uint32Array | number[]",
        TypeExpr::Bool => "Uint8Array | number[]",
        _ => "Float64Array | number[]",
    }
}

fn ts_scalar_type(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 | TypeExpr::U64 => "bigint | number",
        TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F64 | TypeExpr::F32 => "number",
        TypeExpr::Bool => "boolean",
        TypeExpr::Void => "void",
        _ => "number",
    }
}

fn ts_ret_type(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::I64 | TypeExpr::U64 => "bigint",
        TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F64 | TypeExpr::F32 => "number",
        TypeExpr::Bool => "boolean",
        TypeExpr::Void => "void",
        _ => "number",
    }
}

pub fn emit_ts_wrapper(
    program: &Program,
    env: &TypeEnv,
    wasm_filename: &str,
    verified: bool,
    caps: &CapabilityReport,
    wasm_sha256: &str,
    ts_types: bool,
) -> String {
    let mut out = String::new();
    let needs_json: Vec<String> = caps.needs.iter().map(|n| format!("\"{}\"", n)).collect();
    let badge = if verified {
        "VERIFIED — kolvyr verify --strict passed 100% (bounds checks elided inside Wasm)"
    } else {
        "UNVERIFIED — runtime bounds checks active inside Wasm"
    };

    let _ = writeln!(out, "// Auto-generated zero-dependency {} wrapper for Kolvyr v0.5.0 WebAssembly.", if ts_types { "TypeScript" } else { "ESM JavaScript" });
    let _ = writeln!(out, "// Module:       {}", wasm_filename);
    let _ = writeln!(out, "// Proof status: {}", badge);
    let _ = writeln!(out, "// SHA-256:      {}", wasm_sha256);
    out.push('\n');

    let _ = writeln!(
        out,
        "export const PROOF_METADATA = {{\n  verified: {},\n  kolvyrVersion: \"0.5.0\",\n  wasmSha256: \"{}\",\n  pure: {},\n  needs: [{}],\n}}{};\n",
        verified,
        wasm_sha256,
        caps.pure,
        needs_json.join(", "),
        if ts_types { " as const" } else { "" }
    );

    if ts_types {
        out.push_str("export interface KolvyrWasmModule {\n");
        for f in ffi_gen::exported_fns(program) {
            let mut ps = Vec::new();
            for p in &f.params {
                match &p.ty {
                    TypeExpr::Vec(inner) => ps.push(format!("{}: {}", p.name, ts_buf_type(inner))),
                    TypeExpr::Table(inner) => {
                        if let TypeExpr::Named(sn) = inner.as_ref() {
                            if let Some(si) = env.structs.get(sn) {
                                for (fnm, fty) in &si.fields {
                                    ps.push(format!("{}_{}: {}", p.name, fnm, ts_buf_type(fty)));
                                }
                            }
                        }
                    }
                    other => ps.push(format!("{}: {}", p.name, ts_scalar_type(other))),
                }
            }
            let _ = writeln!(out, "  {}({}): {};", f.name, ps.join(", "), ts_ret_type(&f.ret));
        }
        out.push_str("  memory: WebAssembly.Memory;\n  metadata: typeof PROOF_METADATA;\n}\n\n");
    }

    let load_sig = if ts_types {
        "export async function loadKolvyrWasm(source?: URL | string | ArrayBuffer | Uint8Array): Promise<KolvyrWasmModule> {"
    } else {
        "export async function loadKolvyrWasm(source) {"
    };
    let _ = writeln!(out, "{}", load_sig);
    let _ = writeln!(
        out,
        r#"  const imports = {{
    env: {{
      exp: Math.exp,
      log: Math.log,
      log2: Math.log2,
      log10: Math.log10,
      sin: Math.sin,
      cos: Math.cos,
      tan: Math.tan,
      tanh: Math.tanh,
      pow: Math.pow,
    }},
  }};
  let bytes{bytes_ann};
  if (source instanceof Uint8Array) {{
    bytes = source;
  }} else if (source instanceof ArrayBuffer) {{
    bytes = new Uint8Array(source);
  }} else if (typeof process !== "undefined" && process.versions && process.versions.node) {{
    const fs = await import("node:fs/promises");
    const url = source instanceof URL ? source : new URL(source ?? "./{wasm_filename}", import.meta.url);
    bytes = await fs.readFile(url);
  }} else {{
    const url = source ?? new URL("./{wasm_filename}", import.meta.url);
    const resp = await fetch(url);
    bytes = new Uint8Array(await resp.arrayBuffer());
  }}
  const {{ instance }} = await WebAssembly.instantiate(bytes, imports);
  const exp = instance.exports{exp_cast};
  const memory = exp.memory;
  const alloc = exp.kolvyr_alloc;
  const resetHeap = exp.kolvyr_reset_heap;

  function _writeBuf(arr{any_ann}, Ctor{any_ann}) {{
    const typed = arr instanceof Ctor ? arr : new Ctor(arr);
    const ptr = alloc(typed.byteLength);
    new Ctor(memory.buffer, ptr, typed.length).set(typed);
    return {{ ptr, len: typed.length, view: new Ctor(memory.buffer, ptr, typed.length), typed }};
  }}
  function _syncBack(orig{any_ann}, info{any_ann}, Ctor{any_ann}) {{
    const outView = new Ctor(memory.buffer, info.ptr, info.len);
    if (orig instanceof Ctor) {{
      orig.set(outView);
    }} else if (Array.isArray(orig)) {{
      for (let i = 0; i < info.len; i++) orig[i] = outView[i];
    }}
  }}
"#,
        bytes_ann = if ts_types { ": Uint8Array" } else { "" },
        exp_cast = if ts_types { " as any" } else { "" },
        any_ann = if ts_types { ": any" } else { "" },
        wasm_filename = wasm_filename
    );

    let mut export_keys = Vec::new();
    for f in ffi_gen::exported_fns(program) {
        export_keys.push(f.name.clone());
        let mut js_params = Vec::new();
        let mut marshal_lines = Vec::new();
        let mut sync_lines = Vec::new();
        let mut call_args = Vec::new();
        let mut pre_len_lines = Vec::new();

        for p in &f.params {
            match &p.ty {
                TypeExpr::Vec(inner) => {
                    let ctor = typed_array_ctor(inner);
                    js_params.push(if ts_types {
                        format!("{}: {}", p.name, ts_buf_type(inner))
                    } else {
                        p.name.clone()
                    });
                    pre_len_lines.push(format!("    const _{n}_len = {n}.length;", n = p.name));
                    marshal_lines.push(format!("      const _{n} = _writeBuf({n}, {ctor});", n = p.name, ctor = ctor));
                    call_args.push(format!("_{}.ptr", p.name));
                    call_args.push(format!("_{}.len", p.name));
                    if p.mode == ParamMode::Mut {
                        sync_lines.push(format!("      _syncBack({n}, _{n}, {ctor});", n = p.name, ctor = ctor));
                    }
                }
                TypeExpr::Table(inner) => {
                    if let TypeExpr::Named(sn) = inner.as_ref() {
                        if let Some(si) = env.structs.get(sn) {
                            let mut first_col: Option<String> = None;
                            for (fnm, fty) in &si.fields {
                                let ctor = typed_array_ctor(fty);
                                let arg = format!("{}_{}", p.name, fnm);
                                js_params.push(if ts_types {
                                    format!("{}: {}", arg, ts_buf_type(fty))
                                } else {
                                    arg.clone()
                                });
                                if first_col.is_none() {
                                    first_col = Some(arg.clone());
                                    pre_len_lines.push(format!("    const _{}_len = {}.length;", p.name, arg));
                                } else {
                                    pre_len_lines.push(format!(
                                        "    if ({a}.length !== _{n}_len) throw new RangeError(\"mismatched column length for {a}\");",
                                        a = arg,
                                        n = p.name
                                    ));
                                }
                                marshal_lines.push(format!("      const _{a} = _writeBuf({a}, {ctor});", a = arg, ctor = ctor));
                                call_args.push(format!("_{}.ptr", arg));
                                if p.mode == ParamMode::Mut {
                                    sync_lines.push(format!("      _syncBack({a}, _{a}, {ctor});", a = arg, ctor = ctor));
                                }
                            }
                            call_args.push(format!("_{}_len", p.name));
                        }
                    }
                }
                other => {
                    js_params.push(if ts_types {
                        format!("{}: {}", p.name, ts_scalar_type(other))
                    } else {
                        p.name.clone()
                    });
                    if matches!(other, TypeExpr::I64 | TypeExpr::U64) {
                        call_args.push(format!("BigInt({})", p.name));
                    } else if *other == TypeExpr::Bool {
                        call_args.push(format!("{} ? 1 : 0", p.name));
                    } else {
                        call_args.push(p.name.clone());
                    }
                }
            }
        }

        let _ = writeln!(out, "  function {}({}) {{", f.name, js_params.join(", "));
        for pl in pre_len_lines {
            let _ = writeln!(out, "{}", pl);
        }

        // Untrusted boundary precondition guards (mirroring Python FFI!)
        let pmap: BTreeMap<String, &Param> = f.params.iter().map(|p| (p.name.clone(), p)).collect();
        let mut floats = BTreeSet::new();
        for req in &f.requires {
            collect_guard_floats(req, &pmap, &mut floats);
        }
        for fp in floats {
            let _ = writeln!(
                out,
                "    if (!Number.isFinite({p})) throw new RangeError(\"Kolvyr precondition violated in `{fn_name}`: `{p}` must be finite\");",
                p = fp,
                fn_name = f.name
            );
        }
        for req in &f.requires {
            let use_big = guard_uses_bigint(req, &pmap) && !guard_uses_float(req, &pmap);
            if let Some(cond) = expr_to_js_guard(req, &pmap, use_big) {
                let _ = writeln!(
                    out,
                    "    if (!({})) throw new RangeError(\"Kolvyr precondition violated in `{}`\");",
                    cond, f.name
                );
            }
        }

        let has_heap = !marshal_lines.is_empty();
        if has_heap {
            out.push_str("    resetHeap();\n    try {\n");
            for ml in marshal_lines {
                let _ = writeln!(out, "{}", ml);
            }
        }
        let call_expr = format!("exp.kolvyr_{}({})", f.name, call_args.join(", "));
        let ind = if has_heap { "      " } else { "    " };
        if f.ret == TypeExpr::Void {
            let _ = writeln!(out, "{}{};", ind, call_expr);
            for sl in sync_lines {
                let _ = writeln!(out, "{}", sl);
            }
        } else if f.ret == TypeExpr::Bool {
            let _ = writeln!(out, "{}const _res = {} !== 0;", ind, call_expr);
            for sl in sync_lines {
                let _ = writeln!(out, "{}", sl);
            }
            let _ = writeln!(out, "{}return _res;", ind);
        } else {
            let _ = writeln!(out, "{}const _res = {};", ind, call_expr);
            for sl in sync_lines {
                let _ = writeln!(out, "{}", sl);
            }
            let _ = writeln!(out, "{}return _res;", ind);
        }
        if has_heap {
            out.push_str("    } finally {\n      resetHeap();\n    }\n");
        }
        out.push_str("  }\n\n");
    }

    let _ = writeln!(
        out,
        "  return {{ {}, memory, metadata: PROOF_METADATA }};\n}}\n",
        export_keys.join(", ")
    );
    out
}
