use crate::ast::*;
use crate::span::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Clone)]
pub struct StructInfo {
    pub is_soa: bool,
    pub fields: Vec<(String, TypeExpr)>,
    pub field_map: BTreeMap<String, TypeExpr>,
    pub row_bytes: usize,
}

#[derive(Debug, Clone)]
pub struct EnumInfo {
    pub variants: BTreeMap<String, Option<TypeExpr>>,
}

#[derive(Debug, Clone)]
pub struct ServiceInfo {
    pub methods: BTreeMap<String, (Vec<Param>, TypeExpr)>,
}

#[derive(Debug, Clone)]
pub struct LayerInfo {
    pub service: String,
}

#[derive(Debug, Clone)]
pub struct FnSig {
    #[allow(dead_code)]
    pub is_pure: bool,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub needs: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct TypeEnv {
    pub structs: BTreeMap<String, StructInfo>,
    pub enums: BTreeMap<String, EnumInfo>,
    pub services: BTreeMap<String, ServiceInfo>,
    pub layers: BTreeMap<String, LayerInfo>,
    pub functions: BTreeMap<String, FnSig>,
    pub consts: BTreeMap<String, TypeExpr>,
}

/// Returns true if `ty` owns heap memory that requires RAII cleanup and move semantics.
pub fn is_owned_type(ty: &TypeExpr, env: &TypeEnv) -> bool {
    let mut visited = BTreeSet::new();
    is_owned_rec(ty, env, &mut visited)
}

fn is_owned_rec(ty: &TypeExpr, env: &TypeEnv, visited: &mut BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _) | TypeExpr::Str => true,
        TypeExpr::Option(inner) => is_owned_rec(inner, env, visited),
        TypeExpr::Result(ok, err) => is_owned_rec(ok, env, visited) || is_owned_rec(err, env, visited),
        TypeExpr::Named(name) => {
            if !visited.insert(name.clone()) {
                return false;
            }
            if let Some(sinfo) = env.structs.get(name) {
                sinfo.fields.iter().any(|(_, ft)| is_owned_rec(ft, env, visited))
            } else {
                false
            }
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
struct LocalVar {
    ty: TypeExpr,
    moved_at: Option<Span>,
}

#[derive(Debug, Clone, Default)]
pub struct CapabilityPolicy {
    pub deny_effects: BTreeSet<String>,
    pub require_pure: bool,
}

#[derive(Debug, Clone)]
pub struct FnCapabilities {
    pub name: String,
    pub pure: bool,
    pub needs: Vec<String>,
    pub impure_builtins: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct CapabilityReport {
    pub pure: bool,
    pub needs: Vec<String>,
    pub impure_builtins: Vec<String>,
    pub functions: Vec<FnCapabilities>,
}

pub fn check(program: &mut Program) -> Result<TypeEnv, Vec<Diagnostic>> {
    check_with_policy(program, &CapabilityPolicy::default())
}

pub fn check_with_policy(program: &mut Program, policy: &CapabilityPolicy) -> Result<TypeEnv, Vec<Diagnostic>> {
    let mut checker = Checker {
        env: TypeEnv {
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            services: BTreeMap::new(),
            layers: BTreeMap::new(),
            functions: BTreeMap::new(),
            consts: BTreeMap::new(),
        },
        errors: Vec::new(),
        scopes: Vec::new(),
        active_services: BTreeSet::new(),
        current_ret: TypeExpr::Void,
        loop_depth: 0,
        in_ensures: false,
        in_pure_fn: false,
        impure_fns: BTreeSet::new(),
    };

    // Built-in Option<T> implicitly recognized via TypeExpr::Option
    checker.collect_items(program);
    checker.compute_impure_fns(program);
    checker.validate_layers(program);
    checker.check_bodies(program);

    // Enforce capability policy (`--deny-effect`, `--require-pure`) -> E0406
    if policy.require_pure || !policy.deny_effects.is_empty() {
        let caps = analyze_capabilities(program, &checker.env);
        let fn_spans: HashMap<String, Span> = program
            .items
            .iter()
            .filter_map(|i| match i {
                Item::Fn(f) => Some((f.full_name(), f.span)),
                _ => None,
            })
            .collect();
        for fc in &caps.functions {
            let span = fn_spans.get(&fc.name).copied().unwrap_or_default();
            if policy.require_pure && !fc.pure {
                let mut reasons = Vec::new();
                if !fc.needs.is_empty() {
                    reasons.push(format!("needs [{}]", fc.needs.join(", ")));
                }
                if !fc.impure_builtins.is_empty() {
                    reasons.push(format!("calls [{}]", fc.impure_builtins.join(", ")));
                }
                checker.errors.push(Diagnostic::error(
                    "E0406",
                    format!(
                        "capability policy violation (--require-pure): function `{}` is not pure ({})",
                        fc.name,
                        reasons.join(", ")
                    ),
                    span,
                ));
            }
            for denied in &policy.deny_effects {
                if fc.needs.iter().any(|s| s.eq_ignore_ascii_case(denied)) {
                    checker.errors.push(Diagnostic::error(
                        "E0406",
                        format!(
                            "capability policy violation (--deny-effect {}): function `{}` requires forbidden service `{}`",
                            denied, fc.name, denied
                        ),
                        span,
                    ));
                }
                let d_low = denied.to_lowercase();
                if matches!(d_low.as_str(), "filesystem" | "fs" | "io") {
                    for b in &fc.impure_builtins {
                        if matches!(b.as_str(), "read_file" | "write_file" | "read_f64_file" | "write_f64_file") {
                            checker.errors.push(Diagnostic::error(
                                "E0406",
                                format!(
                                    "capability policy violation (--deny-effect {}): function `{}` calls forbidden I/O builtin `{}`",
                                    denied, fc.name, b
                                ),
                                span,
                            ));
                        }
                    }
                }
                if matches!(d_low.as_str(), "stdio" | "io") {
                    for b in &fc.impure_builtins {
                        if matches!(b.as_str(), "print" | "println" | "read_line") {
                            checker.errors.push(Diagnostic::error(
                                "E0406",
                                format!(
                                    "capability policy violation (--deny-effect {}): function `{}` calls forbidden stdio builtin `{}`",
                                    denied, fc.name, b
                                ),
                                span,
                            ));
                        }
                    }
                }
            }
        }
    }

    if checker.errors.is_empty() {
        Ok(checker.env)
    } else {
        Err(checker.errors)
    }
}

pub fn analyze_capabilities(program: &Program, env: &TypeEnv) -> CapabilityReport {
    let mut fn_list: Vec<(String, &FnDef)> = Vec::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            fn_list.push((f.full_name(), f));
        }
    }

    let mut fn_needs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_builtins: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_callees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for (name, f) in &fn_list {
        let mut ns: BTreeSet<String> = f.needs.iter().cloned().collect();
        let mut bs: BTreeSet<String> = BTreeSet::new();
        let mut cs: BTreeSet<String> = BTreeSet::new();
        collect_caps_block(&f.body, env, &mut ns, &mut bs, &mut cs);
        fn_needs.insert(name.clone(), ns);
        fn_builtins.insert(name.clone(), bs);
        fn_callees.insert(name.clone(), cs);
    }

    // Transitive fixed-point propagation
    loop {
        let mut changed = false;
        let names: Vec<String> = fn_list.iter().map(|(n, _)| n.clone()).collect();
        for name in names {
            let callees = fn_callees.get(&name).cloned().unwrap_or_default();
            for callee in callees {
                if let Some(cn) = fn_needs.get(&callee).cloned() {
                    let entry = fn_needs.entry(name.clone()).or_default();
                    let before = entry.len();
                    entry.extend(cn);
                    if entry.len() > before {
                        changed = true;
                    }
                }
                if let Some(cb) = fn_builtins.get(&callee).cloned() {
                    let entry = fn_builtins.entry(name.clone()).or_default();
                    let before = entry.len();
                    entry.extend(cb);
                    if entry.len() > before {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut global_needs: BTreeSet<String> = BTreeSet::new();
    let mut global_builtins: BTreeSet<String> = BTreeSet::new();
    let mut functions = Vec::new();
    for (name, _) in &fn_list {
        let ns: Vec<String> = fn_needs.get(name).map(|s| s.iter().cloned().collect()).unwrap_or_default();
        let bs: Vec<String> = fn_builtins.get(name).map(|s| s.iter().cloned().collect()).unwrap_or_default();
        let is_pure = ns.is_empty() && bs.is_empty();
        global_needs.extend(ns.iter().cloned());
        global_builtins.extend(bs.iter().cloned());
        functions.push(FnCapabilities {
            name: name.clone(),
            pure: is_pure,
            needs: ns,
            impure_builtins: bs,
        });
    }

    CapabilityReport {
        pure: global_needs.is_empty() && global_builtins.is_empty(),
        needs: global_needs.into_iter().collect(),
        impure_builtins: global_builtins.into_iter().collect(),
        functions,
    }
}

fn collect_caps_block(
    stmts: &[Stmt],
    env: &TypeEnv,
    needs: &mut BTreeSet<String>,
    builtins: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::ExprStmt { expr: value, .. } => {
                collect_caps_expr(value, env, needs, builtins, callees);
            }
            Stmt::Assign { target, value, .. } => {
                collect_caps_expr(target, env, needs, builtins, callees);
                collect_caps_expr(value, env, needs, builtins, callees);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_caps_expr(cond, env, needs, builtins, callees);
                collect_caps_block(then_body, env, needs, builtins, callees);
                if let Some(eb) = else_body {
                    collect_caps_block(eb, env, needs, builtins, callees);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_caps_expr(cond, env, needs, builtins, callees);
                collect_caps_block(body, env, needs, builtins, callees);
            }
            Stmt::ForRange { start, end, body, .. } => {
                collect_caps_expr(start, env, needs, builtins, callees);
                collect_caps_expr(end, env, needs, builtins, callees);
                collect_caps_block(body, env, needs, builtins, callees);
            }
            Stmt::Return { value: Some(v), .. } => collect_caps_expr(v, env, needs, builtins, callees),
            Stmt::Provide { layers, body, .. } => {
                for l in layers {
                    if let Some(linfo) = env.layers.get(l) {
                        needs.insert(linfo.service.clone());
                    }
                }
                collect_caps_block(body, env, needs, builtins, callees);
            }
            Stmt::Sweep(sw) => {
                collect_caps_expr(&sw.table_expr, env, needs, builtins, callees);
                if let Some(p) = &sw.predicate {
                    collect_caps_expr(p, env, needs, builtins, callees);
                }
                collect_caps_block(&sw.body, env, needs, builtins, callees);
            }
            _ => {}
        }
    }
}

fn collect_caps_expr(
    expr: &Expr,
    env: &TypeEnv,
    needs: &mut BTreeSet<String>,
    builtins: &mut BTreeSet<String>,
    callees: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(n) = &callee.kind {
                if is_impure_builtin(n) {
                    builtins.insert(n.clone());
                } else {
                    callees.insert(n.clone());
                }
            }
            for a in args {
                collect_caps_expr(a, env, needs, builtins, callees);
            }
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            if let ExprKind::Ident(n) = &receiver.kind {
                if env.services.contains_key(n) {
                    needs.insert(n.clone());
                } else {
                    callees.insert(format!("{}.{}", n, method));
                }
            }
            collect_caps_expr(receiver, env, needs, builtins, callees);
            for a in args {
                collect_caps_expr(a, env, needs, builtins, callees);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_caps_expr(left, env, needs, builtins, callees);
            collect_caps_expr(right, env, needs, builtins, callees);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::MutArg(e)
        | ExprKind::Try(e)
        | ExprKind::Old(e) => collect_caps_expr(e, env, needs, builtins, callees),
        ExprKind::FieldAccess { object, .. } => collect_caps_expr(object, env, needs, builtins, callees),
        ExprKind::Index { object, index } => {
            collect_caps_expr(object, env, needs, builtins, callees);
            collect_caps_expr(index, env, needs, builtins, callees);
        }
        ExprKind::StructInit { fields, .. } => {
            for (_, e) in fields {
                collect_caps_expr(e, env, needs, builtins, callees);
            }
        }
        ExprKind::EnumInit { payload: Some(p), .. } => collect_caps_expr(p, env, needs, builtins, callees),
        ExprKind::Match { scrutinee, arms } => {
            collect_caps_expr(scrutinee, env, needs, builtins, callees);
            for a in arms {
                collect_caps_expr(&a.body, env, needs, builtins, callees);
            }
        }
        ExprKind::SweepReduce { table_expr, predicate, body, .. } => {
            collect_caps_expr(table_expr, env, needs, builtins, callees);
            if let Some(p) = predicate {
                collect_caps_expr(p, env, needs, builtins, callees);
            }
            collect_caps_expr(body, env, needs, builtins, callees);
        }
        ExprKind::InterpStr(parts) => {
            for p in parts {
                if let InterpExprPart::Expr(e) = p {
                    collect_caps_expr(e, env, needs, builtins, callees);
                }
            }
        }
        ExprKind::Block(stmts, tail) => {
            collect_caps_block(stmts, env, needs, builtins, callees);
            if let Some(t) = tail {
                collect_caps_expr(t, env, needs, builtins, callees);
            }
        }
        _ => {}
    }
}

struct Checker {
    env: TypeEnv,
    errors: Vec<Diagnostic>,
    scopes: Vec<HashMap<String, LocalVar>>,
    active_services: BTreeSet<String>,
    current_ret: TypeExpr,
    loop_depth: usize,
    in_ensures: bool,
    in_pure_fn: bool,
    impure_fns: BTreeSet<String>,
}

fn is_impure_builtin(name: &str) -> bool {
    matches!(
        name,
        "print"
            | "println"
            | "read_file"
            | "write_file"
            | "read_line"
            | "write_f64_file"
            | "read_f64_file"
            | "rng_seed"
            | "rand_u64"
            | "rand_int"
            | "rand_f64"
            | "rand_normal"
            | "time_ns"
            | "time_ms"
            | "args_len"
            | "arg_at"
    )
}

impl Checker {
    fn collect_items(&mut self, program: &Program) {
        for item in &program.items {
            match item {
                Item::Struct(s) => {
                    let mut fields = Vec::new();
                    let mut field_map = BTreeMap::new();
                    let mut row_bytes = 0usize;
                    for f in &s.fields {
                        if field_map.contains_key(&f.name) {
                            self.errors.push(Diagnostic::error(
                                "E0201",
                                format!("duplicate field `{}` in struct `{}`", f.name, s.name),
                                f.span,
                            ));
                        }
                        let sz = f.ty.byte_size();
                        // Align each field conservatively like C AoS layout
                        let align = sz.clamp(1, 8);
                        if row_bytes % align != 0 {
                            row_bytes += align - (row_bytes % align);
                        }
                        row_bytes += sz;
                        fields.push((f.name.clone(), f.ty.clone()));
                        field_map.insert(f.name.clone(), f.ty.clone());
                    }
                    if row_bytes % 8 != 0 && row_bytes > 0 {
                        row_bytes += 8 - (row_bytes % 8);
                    }
                    self.env.structs.insert(
                        s.name.clone(),
                        StructInfo { is_soa: s.is_soa, fields, field_map, row_bytes },
                    );
                }
                Item::Enum(e) => {
                    let mut variants = BTreeMap::new();
                    for v in &e.variants {
                        variants.insert(v.name.clone(), v.payload.clone());
                    }
                    self.env.enums.insert(e.name.clone(), EnumInfo { variants });
                }
                Item::Service(sv) => {
                    let mut methods = BTreeMap::new();
                    for m in &sv.methods {
                        methods.insert(m.name.clone(), (m.params.clone(), m.ret.clone()));
                    }
                    self.env.services.insert(sv.name.clone(), ServiceInfo { methods });
                }
                Item::Layer(l) => {
                    self.env.layers.insert(l.name.clone(), LayerInfo { service: l.service.clone() });
                }
                Item::Fn(f) => {
                    let full = f.full_name();
                    if self.env.functions.contains_key(&full) {
                        self.errors.push(Diagnostic::error(
                            "E0202",
                            format!("duplicate function `{}`", full),
                            f.span,
                        ));
                    }
                    self.env.functions.insert(
                        full,
                        FnSig {
                            is_pure: f.is_pure,
                            params: f.params.clone(),
                            ret: f.ret.clone(),
                            needs: f.needs.clone(),
                        },
                    );
                }
                Item::Const(c) => {
                    self.env.consts.insert(c.name.clone(), c.ty.clone());
                }
                Item::Test(_) | Item::Import { .. } => {}
            }
        }
    }

    fn compute_impure_fns(&mut self, program: &Program) {
        let mut all_fns: Vec<(String, &FnDef)> = Vec::new();
        for item in &program.items {
            match item {
                Item::Fn(f) => all_fns.push((f.full_name(), f)),
                Item::Layer(l) => {
                    for m in &l.methods {
                        all_fns.push((format!("{}.{}", l.name, m.name), m));
                    }
                }
                _ => {}
            }
        }
        // Seed direct impurity
        for (name, f) in &all_fns {
            if !f.needs.is_empty() || block_is_directly_impure(&f.body) {
                self.impure_fns.insert(name.clone());
            }
        }
        // Transitive fixed-point propagation
        loop {
            let mut changed = false;
            for (name, f) in &all_fns {
                if self.impure_fns.contains(name) {
                    continue;
                }
                if block_calls_any_fn(&f.body, &self.impure_fns) {
                    self.impure_fns.insert(name.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn validate_layers(&mut self, program: &Program) {
        for item in &program.items {
            if let Item::Layer(l) = item {
                if let Some(svc) = self.env.services.get(&l.service).cloned() {
                    for (mname, _) in &svc.methods {
                        if !l.methods.iter().any(|m| &m.name == mname) {
                            self.errors.push(Diagnostic::error(
                                "E0402",
                                format!("layer `{}` is missing method `{}` required by service `{}`", l.name, mname, l.service),
                                l.span,
                            ));
                        }
                    }
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0403",
                        format!("unknown service `{}` in layer `{}`", l.service, l.name),
                        l.span,
                    ));
                }
            }
        }
    }

    fn check_bodies(&mut self, program: &mut Program) {
        for item in &mut program.items {
            match item {
                Item::Const(c) => {
                    let t = self.check_expr(&mut c.value);
                    self.expect_assignable(&c.ty, &t, c.value.span);
                }
                Item::Fn(f) => {
                    self.check_fn(f, None);
                }
                Item::Layer(l) => {
                    let svc = l.service.clone();
                    for m in &mut l.methods {
                        self.check_fn(m, Some(svc.as_str()));
                    }
                }
                Item::Test(t) => {
                    self.scopes.clear();
                    self.scopes.push(HashMap::new());
                    self.active_services.clear();
                    self.current_ret = TypeExpr::Void;
                    self.check_block(&mut t.body);
                    self.scopes.pop();
                }
                _ => {}
            }
        }
    }

    fn check_fn(&mut self, f: &mut FnDef, extra_service: Option<&str>) {
        self.scopes.clear();
        self.scopes.push(HashMap::new());
        self.active_services.clear();
        if f.is_pure && !f.needs.is_empty() {
            self.errors.push(Diagnostic::error(
                "E0405",
                format!("`pure` function `{}` cannot declare `needs {{ {} }}`", f.full_name(), f.needs.join(", ")),
                f.span,
            ));
        }
        if f.is_export {
            self.validate_export_fn(f);
        }
        self.in_pure_fn = f.is_pure;
        self.in_ensures = false;
        for svc in &f.needs {
            if !self.env.services.contains_key(svc) {
                self.errors.push(Diagnostic::error(
                    "E0403",
                    format!("unknown service `{}` in `needs` clause of `{}`", svc, f.full_name()),
                    f.span,
                ));
            }
            self.active_services.insert(svc.clone());
        }
        if let Some(s) = extra_service {
            self.active_services.insert(s.to_string());
        }
        for p in &f.params {
            self.validate_type(&p.ty, p.span);
            self.define_var(p.name.clone(), p.ty.clone());
        }
        self.validate_type(&f.ret, f.span);
        self.current_ret = f.ret.clone();

        for req in &mut f.requires {
            let rt = self.check_expr(req);
            if rt != TypeExpr::Bool && rt != TypeExpr::Unknown {
                self.errors.push(Diagnostic::error(
                    "E0501",
                    format!("`requires` contract must be `bool`, found `{}`", rt.display_name()),
                    req.span,
                ));
            }
        }

        self.check_block(&mut f.body);

        for (binder, ens) in &mut f.ensures {
            self.in_ensures = true;
            self.scopes.push(HashMap::new());
            if binder != "_" {
                self.define_var(binder.clone(), f.ret.clone());
            }
            let et = self.check_expr(ens);
            if et != TypeExpr::Bool && et != TypeExpr::Unknown {
                self.errors.push(Diagnostic::error(
                    "E0502",
                    format!("`ensures` contract must be `bool`, found `{}`", et.display_name()),
                    ens.span,
                ));
            }
            self.scopes.pop();
            self.in_ensures = false;
        }
        self.in_pure_fn = false;
        self.scopes.pop();
    }

    fn validate_export_fn(&mut self, f: &FnDef) {
        let is_ffi_scalar = |ty: &TypeExpr| {
            matches!(
                ty,
                TypeExpr::I64
                    | TypeExpr::U64
                    | TypeExpr::I32
                    | TypeExpr::U32
                    | TypeExpr::F64
                    | TypeExpr::F32
                    | TypeExpr::Bool
            )
        };
        if f.receiver.is_some() {
            self.errors.push(Diagnostic::error(
                "E0901",
                format!("`export fn` `{}` cannot be a method with a receiver", f.full_name()),
                f.span,
            ));
        }
        if !f.type_params.is_empty() {
            self.errors.push(Diagnostic::error(
                "E0901",
                format!("`export fn` `{}` cannot be generic", f.full_name()),
                f.span,
            ));
        }
        if !f.needs.is_empty() {
            self.errors.push(Diagnostic::error(
                "E0901",
                format!("`export fn` `{}` cannot declare `needs` effects across the C ABI", f.full_name()),
                f.span,
            ));
        }
        for p in &f.params {
            let ok = match &p.ty {
                t if is_ffi_scalar(t) => true,
                TypeExpr::Vec(inner) => matches!(
                    inner.as_ref(),
                    TypeExpr::F64 | TypeExpr::F32 | TypeExpr::I64 | TypeExpr::I32
                ),
                TypeExpr::Table(inner) => match inner.as_ref() {
                    TypeExpr::Named(sname) => self
                        .env
                        .structs
                        .get(sname)
                        .map(|si| si.is_soa && si.fields.iter().all(|(_, ft)| is_ffi_scalar(ft)))
                        .unwrap_or(false),
                    _ => false,
                },
                _ => false,
            };
            if !ok {
                self.errors.push(Diagnostic::error(
                    "E0901",
                    format!(
                        "`export fn` `{}` parameter `{}` has non-FFI-safe type `{}`",
                        f.full_name(),
                        p.name,
                        p.ty.display_name()
                    ),
                    p.span,
                ));
            }
        }
        if f.ret != TypeExpr::Void && !is_ffi_scalar(&f.ret) {
            self.errors.push(Diagnostic::error(
                "E0901",
                format!(
                    "`export fn` `{}` return type `{}` is not FFI-safe",
                    f.full_name(),
                    f.ret.display_name()
                ),
                f.span,
            ));
        }
    }

    fn validate_type(&mut self, ty: &TypeExpr, span: Span) {
        match ty {
            TypeExpr::Table(inner) => match inner.as_ref() {
                TypeExpr::Named(name) => match self.env.structs.get(name) {
                    Some(info) if info.is_soa => {}
                    Some(_) => {
                        self.errors.push(Diagnostic::error(
                            "E0601",
                            format!("`Table<{}>` requires `{}` to be declared as `soa struct`", name, name),
                            span,
                        ).with_note(format!("change `struct {}` to `soa struct {}`", name, name)));
                    }
                    None => {
                        self.errors.push(Diagnostic::error(
                            "E0203",
                            format!("unknown type `{}` in `Table<{}>`", name, name),
                            span,
                        ));
                    }
                },
                other => {
                    self.errors.push(Diagnostic::error(
                        "E0601",
                        format!("`Table<T>` requires an `soa struct`, found `{}`", other.display_name()),
                        span,
                    ));
                }
            },
            TypeExpr::Vec(inner) | TypeExpr::Option(inner) => self.validate_type(inner, span),
            TypeExpr::Map(k, v) | TypeExpr::Result(k, v) => {
                self.validate_type(k, span);
                self.validate_type(v, span);
            }
            TypeExpr::Fn(ps, r) => {
                for p in ps {
                    self.validate_type(p, span);
                }
                self.validate_type(r, span);
            }
            TypeExpr::Named(name) => {
                if !self.env.structs.contains_key(name) && !self.env.enums.contains_key(name) {
                    self.errors.push(Diagnostic::error(
                        "E0203",
                        format!("unknown type `{}`", name),
                        span,
                    ));
                }
            }
            _ => {}
        }
    }

    fn define_var(&mut self, name: String, ty: TypeExpr) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, LocalVar { ty, moved_at: None });
        }
    }

    fn lookup_var(&self, name: &str) -> Option<&LocalVar> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v);
            }
        }
        None
    }

    fn mark_moved(&mut self, name: &str, at: Span) {
        let owned = self
            .lookup_var(name)
            .map(|v| is_owned_type(&v.ty, &self.env))
            .unwrap_or(false);
        if !owned {
            return;
        }
        for scope in self.scopes.iter_mut().rev() {
            if let Some(v) = scope.get_mut(name) {
                v.moved_at = Some(at);
                return;
            }
        }
    }

    fn check_not_moved(&mut self, name: &str, use_span: Span) {
        if let Some(v) = self.lookup_var(name) {
            if let Some(move_span) = v.moved_at {
                self.errors.push(
                    Diagnostic::error(
                        "E0301",
                        format!("use of moved value `{}`", name),
                        use_span,
                    )
                    .with_secondary(move_span, format!("`{}` was moved here", name))
                    .with_note("owned values (`Vec`, `Table`, `Map`, `str`, or structs containing them) cannot be used after being moved; call `.clone()` to copy"),
                );
            }
        }
    }

    fn check_block(&mut self, stmts: &mut [Stmt]) {
        self.scopes.push(HashMap::new());
        for stmt in stmts.iter_mut() {
            self.check_stmt(stmt);
        }
        self.scopes.pop();
    }

    fn check_stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, resolved_ty, span } => {
                if let Some(ann) = ty {
                    self.validate_type(ann, *span);
                }
                let val_ty = self.check_expr(value);
                // Strict move-on-assign: `let y = x` moves owned local `x`
                if let ExprKind::Ident(src) = &value.kind {
                    if self.lookup_var(src).is_some() {
                        self.mark_moved(src, value.span);
                    }
                }
                let final_ty = if let Some(ann) = ty {
                    self.expect_assignable(ann, &val_ty, value.span);
                    ann.clone()
                } else {
                    val_ty
                };
                *resolved_ty = final_ty.clone();
                self.define_var(name.clone(), final_ty);
            }
            Stmt::Assign { target, op, value, span } => {
                let lhs_ty = self.check_assign_target(target);
                let rhs_ty = self.check_expr(value);
                if *op == AssignOp::Assign {
                    if let ExprKind::Ident(src) = &value.kind {
                        if self.lookup_var(src).is_some() {
                            self.mark_moved(src, value.span);
                        }
                    }
                    // Reassignment revives a previously moved variable
                    if let ExprKind::Ident(n) = &target.kind {
                        for scope in self.scopes.iter_mut().rev() {
                            if let Some(v) = scope.get_mut(n) {
                                v.moved_at = None;
                                break;
                            }
                        }
                    }
                    self.expect_assignable(&lhs_ty, &rhs_ty, value.span);
                } else if !lhs_ty.is_numeric() && lhs_ty != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0210",
                        format!("compound assignment requires numeric type, found `{}`", lhs_ty.display_name()),
                        *span,
                    ));
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let ct = self.check_expr(cond);
                if ct != TypeExpr::Bool && ct != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0211",
                        format!("`if` condition must be `bool`, found `{}`", ct.display_name()),
                        cond.span,
                    ));
                }
                self.check_block(then_body);
                if let Some(eb) = else_body {
                    self.check_block(eb);
                }
            }
            Stmt::While { cond, invariants, body, .. } => {
                let ct = self.check_expr(cond);
                if ct != TypeExpr::Bool && ct != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0211",
                        format!("`while` condition must be `bool`, found `{}`", ct.display_name()),
                        cond.span,
                    ));
                }
                for inv in invariants.iter_mut() {
                    let it = self.check_expr(inv);
                    if it != TypeExpr::Bool && it != TypeExpr::Unknown {
                        self.errors.push(Diagnostic::error(
                            "E0506",
                            format!("loop `invariant` must be `bool`, found `{}`", it.display_name()),
                            inv.span,
                        ));
                    }
                }
                self.loop_depth += 1;
                self.check_block(body);
                self.loop_depth -= 1;
            }
            Stmt::ForRange { var, start, end, invariants, body, .. } => {
                let st = self.check_expr(start);
                let et = self.check_expr(end);
                if !st.is_int() && st != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0212",
                        format!("range start must be an integer, found `{}`", st.display_name()),
                        start.span,
                    ));
                }
                if !et.is_int() && et != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0212",
                        format!("range end must be an integer, found `{}`", et.display_name()),
                        end.span,
                    ));
                }
                self.scopes.push(HashMap::new());
                self.define_var(var.clone(), if st.is_int() { st } else { TypeExpr::I64 });
                for inv in invariants.iter_mut() {
                    let it = self.check_expr(inv);
                    if it != TypeExpr::Bool && it != TypeExpr::Unknown {
                        self.errors.push(Diagnostic::error(
                            "E0506",
                            format!("loop `invariant` must be `bool`, found `{}`", it.display_name()),
                            inv.span,
                        ));
                    }
                }
                self.loop_depth += 1;
                for s in body.iter_mut() {
                    self.check_stmt(s);
                }
                self.loop_depth -= 1;
                self.scopes.pop();
            }
            Stmt::Return { value, span } => {
                if let Some(expr) = value {
                    let t = self.check_expr(expr);
                    let expected = self.current_ret.clone();
                    self.expect_assignable(&expected, &t, expr.span);
                } else if self.current_ret != TypeExpr::Void {
                    self.errors.push(Diagnostic::error(
                        "E0213",
                        format!("expected return value of type `{}`", self.current_ret.display_name()),
                        *span,
                    ));
                }
            }
            Stmt::Break { span } | Stmt::Continue { span } => {
                if self.loop_depth == 0 {
                    self.errors.push(Diagnostic::error(
                        "E0214",
                        "`break`/`continue` used outside of a loop",
                        *span,
                    ));
                }
            }
            Stmt::Assert { cond, message, .. } => {
                let ct = self.check_expr(cond);
                if ct != TypeExpr::Bool && ct != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0215",
                        format!("`assert` condition must be `bool`, found `{}`", ct.display_name()),
                        cond.span,
                    ));
                }
                if let Some(m) = message {
                    self.check_expr(m);
                }
            }
            Stmt::Provide { layers, body, span } => {
                if self.in_pure_fn {
                    self.errors.push(Diagnostic::error(
                        "E0405",
                        "`provide` block is forbidden inside a `pure` function",
                        *span,
                    ));
                }
                let prev = self.active_services.clone();
                for l in layers {
                    if let Some(info) = self.env.layers.get(l).cloned() {
                        self.active_services.insert(info.service);
                    } else {
                        self.errors.push(Diagnostic::error(
                            "E0404",
                            format!("unknown layer `{}` in `provide` block", l),
                            *span,
                        ));
                    }
                }
                self.check_block(body);
                self.active_services = prev;
            }
            Stmt::Sweep(sw) => {
                let tbl_ty = self.check_expr(&mut sw.table_expr);
                let row_ty = match tbl_ty {
                    TypeExpr::Table(inner) => *inner,
                    TypeExpr::Unknown => TypeExpr::Unknown,
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0602",
                            format!("`sweep` requires a `Table<S>` (SoA table), found `{}`", other.display_name()),
                            sw.table_expr.span,
                        ));
                        TypeExpr::Unknown
                    }
                };
                self.scopes.push(HashMap::new());
                self.define_var(sw.var.clone(), row_ty);
                if let Some(pred) = &mut sw.predicate {
                    let pt = self.check_expr(pred);
                    if pt != TypeExpr::Bool && pt != TypeExpr::Unknown {
                        self.errors.push(Diagnostic::error(
                            "E0603",
                            format!("`sweep ... where` predicate must be `bool`, found `{}`", pt.display_name()),
                            pred.span,
                        ));
                    }
                }
                for inv in sw.invariants.iter_mut() {
                    let it = self.check_expr(inv);
                    if it != TypeExpr::Bool && it != TypeExpr::Unknown {
                        self.errors.push(Diagnostic::error(
                            "E0506",
                            format!("sweep `invariant` must be `bool`, found `{}`", it.display_name()),
                            inv.span,
                        ));
                    }
                }
                for s in sw.body.iter_mut() {
                    self.check_stmt(s);
                }
                self.scopes.pop();
            }
            Stmt::FusedSweep(_) => {}
            Stmt::ExprStmt { expr, .. } => {
                self.check_expr(expr);
            }
        }
    }

    fn check_assign_target(&mut self, target: &mut Expr) -> TypeExpr {
        self.check_expr(target)
    }

    fn check_expr(&mut self, expr: &mut Expr) -> TypeExpr {
        let ty = match &mut expr.kind {
            ExprKind::Int(_) => TypeExpr::I64,
            ExprKind::Float(_) => TypeExpr::F64,
            ExprKind::Bool(_) => TypeExpr::Bool,
            ExprKind::Char(_) => TypeExpr::U32,
            ExprKind::Str(_) => TypeExpr::Str,
            ExprKind::InterpStr(parts) => {
                for p in parts {
                    if let InterpExprPart::Expr(e) = p {
                        self.check_expr(e);
                    }
                }
                TypeExpr::Str
            }
            ExprKind::Ident(name) => {
                if let Some(v) = self.lookup_var(name).cloned() {
                    self.check_not_moved(name, expr.span);
                    v.ty
                } else if let Some(ct) = self.env.consts.get(name).cloned() {
                    ct
                } else if self.env.structs.contains_key(name)
                    || self.env.services.contains_key(name)
                    || self.env.enums.contains_key(name)
                    || name == "Vec"
                    || name == "Table"
                    || name == "Option"
                {
                    TypeExpr::Named(name.clone())
                } else if self.env.functions.contains_key(name) {
                    TypeExpr::Unknown
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0204",
                        format!("unbound name `{}`", name),
                        expr.span,
                    ));
                    TypeExpr::Unknown
                }
            }
            ExprKind::Move(name) => {
                let ty = if let Some(v) = self.lookup_var(name).cloned() {
                    self.check_not_moved(name, expr.span);
                    v.ty
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0204",
                        format!("unbound name `{}` in `move`", name),
                        expr.span,
                    ));
                    TypeExpr::Unknown
                };
                self.mark_moved(name, expr.span);
                ty
            }
            ExprKind::MutArg(inner) => self.check_expr(inner),
            ExprKind::Old(inner) => {
                if !self.in_ensures {
                    self.errors.push(Diagnostic::error(
                        "E0503",
                        "`old(...)` can only be used inside an `ensures` postcondition",
                        expr.span,
                    ));
                }
                self.check_expr(inner)
            }
            ExprKind::Forall { var, table, body } => {
                let t_ty = self.check_expr(table);
                let elem_ty = match t_ty {
                    TypeExpr::Table(inner) => *inner,
                    TypeExpr::Vec(inner) => *inner,
                    TypeExpr::Unknown => TypeExpr::Unknown,
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0504",
                            format!("`forall` requires a `Table<S>` or `Vec<T>`, found `{}`", other.display_name()),
                            table.span,
                        ));
                        TypeExpr::Unknown
                    }
                };
                self.scopes.push(HashMap::new());
                self.define_var(var.clone(), elem_ty);
                let b_ty = self.check_expr(body);
                if b_ty != TypeExpr::Bool && b_ty != TypeExpr::Unknown {
                    self.errors.push(Diagnostic::error(
                        "E0505",
                        format!("`forall` body predicate must be `bool`, found `{}`", b_ty.display_name()),
                        body.span,
                    ));
                }
                self.scopes.pop();
                TypeExpr::Bool
            }
            ExprKind::Cast { expr: inner, ty } => {
                self.check_expr(inner);
                ty.clone()
            }
            ExprKind::Unary { op, expr: inner } => {
                let t = self.check_expr(inner);
                match op {
                    UnaryOp::Neg => t,
                    UnaryOp::Not => TypeExpr::Bool,
                }
            }
            ExprKind::Binary { op, left, right } => {
                let lt = self.check_expr(left);
                let rt = self.check_expr(right);
                match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                        TypeExpr::Bool
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        if lt == TypeExpr::F64 || rt == TypeExpr::F64 {
                            TypeExpr::F64
                        } else if lt == TypeExpr::F32 || rt == TypeExpr::F32 {
                            TypeExpr::F32
                        } else if lt != TypeExpr::Unknown {
                            lt
                        } else {
                            rt
                        }
                    }
                }
            }
            ExprKind::FieldAccess { object, field } => {
                let ot = self.check_expr(object);
                match ot {
                    TypeExpr::Named(sname) => {
                        if let Some(info) = self.env.structs.get(&sname) {
                            if let Some(ft) = info.field_map.get(field) {
                                ft.clone()
                            } else {
                                self.errors.push(Diagnostic::error(
                                    "E0205",
                                    format!("struct `{}` has no field `{}`", sname, field),
                                    expr.span,
                                ));
                                TypeExpr::Unknown
                            }
                        } else {
                            TypeExpr::Unknown
                        }
                    }
                    TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Str if field == "len" => TypeExpr::U64,
                    _ => TypeExpr::Unknown,
                }
            }
            ExprKind::Index { object, index } => {
                let ot = self.check_expr(object);
                self.check_expr(index);
                match ot {
                    TypeExpr::Vec(inner) => *inner,
                    TypeExpr::Table(inner) => *inner,
                    _ => TypeExpr::Unknown,
                }
            }
            ExprKind::StructInit { name, fields, .. } => {
                let info = self.env.structs.get(name).cloned();
                if let Some(sinfo) = info {
                    for (fname, fexpr) in fields.iter_mut() {
                        let vt = self.check_expr(fexpr);
                        if let ExprKind::Ident(src) = &fexpr.kind {
                            if self.lookup_var(src).is_some() {
                                self.mark_moved(src, fexpr.span);
                            }
                        }
                        if let Some(expected) = sinfo.field_map.get(fname) {
                            self.expect_assignable(expected, &vt, fexpr.span);
                        } else {
                            self.errors.push(Diagnostic::error(
                                "E0205",
                                format!("struct `{}` has no field `{}`", name, fname),
                                fexpr.span,
                            ));
                        }
                    }
                    TypeExpr::Named(name.clone())
                } else {
                    self.errors.push(Diagnostic::error(
                        "E0203",
                        format!("unknown struct `{}`", name),
                        expr.span,
                    ));
                    for (_, fexpr) in fields.iter_mut() {
                        self.check_expr(fexpr);
                    }
                    TypeExpr::Unknown
                }
            }
            ExprKind::EnumInit { enum_name, variant, payload } => {
                let pty = payload.as_mut().map(|p| {
                    let t = self.check_expr(p);
                    if let ExprKind::Ident(src) = &p.kind {
                        if self.lookup_var(src).is_some() {
                            self.mark_moved(src, p.span);
                        }
                    }
                    t
                });
                if variant == "Some" {
                    TypeExpr::Option(Box::new(pty.unwrap_or(TypeExpr::Unknown)))
                } else if variant == "None" {
                    if let TypeExpr::Option(inner) = self.current_ret.clone() {
                        TypeExpr::Option(inner)
                    } else {
                        TypeExpr::Option(Box::new(TypeExpr::Unknown))
                    }
                } else if variant == "Ok" {
                    let err_ty = match self.current_ret.clone() {
                        TypeExpr::Result(_, e) => *e,
                        _ => TypeExpr::Str,
                    };
                    TypeExpr::Result(Box::new(pty.unwrap_or(TypeExpr::Unknown)), Box::new(err_ty))
                } else if variant == "Err" {
                    let ok_ty = match self.current_ret.clone() {
                        TypeExpr::Result(o, _) => *o,
                        _ => TypeExpr::Unknown,
                    };
                    TypeExpr::Result(Box::new(ok_ty), Box::new(pty.unwrap_or(TypeExpr::Str)))
                } else if let Some(en) = enum_name {
                    TypeExpr::Named(en.clone())
                } else {
                    let found = self
                        .env
                        .enums
                        .iter()
                        .find(|(_, info)| info.variants.contains_key(variant))
                        .map(|(n, _)| n.clone());
                    found.map(TypeExpr::Named).unwrap_or(TypeExpr::Unknown)
                }
            }
            ExprKind::Try(inner) => {
                let it = self.check_expr(inner);
                match it {
                    TypeExpr::Result(ok_ty, err_ty) => {
                        match self.current_ret.clone() {
                            TypeExpr::Result(_, ref ret_err) if **ret_err == *err_ty || **ret_err == TypeExpr::Unknown => {}
                            _ => {
                                self.errors.push(Diagnostic::error(
                                    "E0220",
                                    format!(
                                        "`?` operator requires enclosing function to return `Result<_, {}>`, found `{}`",
                                        err_ty.display_name(),
                                        self.current_ret.display_name()
                                    ),
                                    expr.span,
                                ));
                            }
                        }
                        *ok_ty
                    }
                    TypeExpr::Unknown => TypeExpr::Unknown,
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0221",
                            format!("`?` operator requires `Result<T, E>`, found `{}`", other.display_name()),
                            expr.span,
                        ));
                        TypeExpr::Unknown
                    }
                }
            }
            ExprKind::Closure { params, ret, body, tail, captures } => {
                let outer_len = self.scopes.len();
                let mut outer_vars: HashMap<String, TypeExpr> = HashMap::new();
                for sc in &self.scopes {
                    for (n, v) in sc {
                        outer_vars.insert(n.clone(), v.ty.clone());
                    }
                }
                let prev_ret = self.current_ret.clone();
                self.scopes.push(HashMap::new());
                let mut param_names = BTreeSet::new();
                for (pn, pt) in params.iter() {
                    self.define_var(pn.clone(), pt.clone());
                    param_names.insert(pn.clone());
                }
                let mut body_ret = ret.clone();
                self.current_ret = if body_ret == TypeExpr::Unknown { TypeExpr::I64 } else { body_ret.clone() };
                for s in body.iter_mut() {
                    self.check_stmt(s);
                }
                if let Some(t) = tail {
                    let tt = self.check_expr(t);
                    if body_ret == TypeExpr::Unknown {
                        body_ret = tt;
                    }
                } else if body_ret == TypeExpr::Unknown {
                    body_ret = TypeExpr::Void;
                }
                *ret = body_ret.clone();
                self.current_ret = prev_ret;
                self.scopes.pop();
                debug_assert_eq!(self.scopes.len(), outer_len);

                // Discover free variables captured from enclosing scopes
                let mut free = BTreeSet::new();
                collect_free_in_block(body, &param_names, &mut free);
                if let Some(t) = tail {
                    collect_free_in_expr(t, &param_names, &mut free);
                }
                captures.clear();
                for name in free {
                    if let Some(ty) = outer_vars.get(&name) {
                        if !matches!(ty, TypeExpr::Fn(_, _)) && !is_owned_type(ty, &self.env) {
                            captures.push((name, ty.clone()));
                        } else if matches!(ty, TypeExpr::Fn(_, _)) {
                            captures.push((name, ty.clone()));
                        }
                    }
                }
                TypeExpr::Fn(params.iter().map(|(_, t)| t.clone()).collect(), Box::new(body_ret))
            }
            ExprKind::Call { callee, args, .. } => {
                // Calling a closure variable `f(x)`
                if let ExprKind::Ident(fname) = &callee.kind {
                    if let Some(lv) = self.lookup_var(fname).cloned() {
                        if let TypeExpr::Fn(_, ref ret_ty) = lv.ty {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            let r = *ret_ty.clone();
                            expr.ty = r.clone();
                            return r;
                        }
                    }
                    if let Some(ret) = self.check_builtin_call(fname, args, expr.span) {
                        if self.in_pure_fn && is_impure_builtin(fname) {
                            self.errors.push(Diagnostic::error(
                                "E0405",
                                format!("`pure` function cannot call impure builtin `{}`", fname),
                                expr.span,
                            ));
                        }
                        expr.ty = ret.clone();
                        return ret;
                    }
                    if let Some(sig) = self.env.functions.get(fname).cloned() {
                        if self.in_pure_fn && self.impure_fns.contains(fname) {
                            self.errors.push(Diagnostic::error(
                                "E0405",
                                format!("`pure` function cannot call impure function `{}`", fname),
                                expr.span,
                            ));
                        }
                        self.check_needs(&sig.needs, fname, expr.span);
                        self.check_call_args(&sig.params, args);
                        expr.ty = sig.ret.clone();
                        return sig.ret;
                    }
                }
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                TypeExpr::Unknown
            }
            ExprKind::MethodCall { receiver, method, type_args, args } => {
                // Static calls on Type / Service / Vec / Table
                if let ExprKind::Ident(name) = &receiver.kind {
                    if name == "Vec" && method == "new" {
                        let inner = type_args.first().cloned().unwrap_or(TypeExpr::Unknown);
                        return {
                            let t = TypeExpr::Vec(Box::new(inner));
                            expr.ty = t.clone();
                            t
                        };
                    }
                    if name == "Table" && (method == "new" || method == "with_capacity") {
                        let inner = type_args.first().cloned().unwrap_or(TypeExpr::Unknown);
                        self.validate_type(&TypeExpr::Table(Box::new(inner.clone())), expr.span);
                        for a in args.iter_mut() {
                            self.check_expr(a);
                        }
                        let t = TypeExpr::Table(Box::new(inner));
                        expr.ty = t.clone();
                        return t;
                    }
                    if name == "Map" && method == "new" {
                        let k = type_args.first().cloned().unwrap_or(TypeExpr::Str);
                        let v = type_args.get(1).cloned().unwrap_or(TypeExpr::I64);
                        let t = TypeExpr::Map(Box::new(k), Box::new(v));
                        expr.ty = t.clone();
                        return t;
                    }
                    if let Some(svc) = self.env.services.get(name).cloned() {
                        if let Some((params, ret)) = svc.methods.get(method).cloned() {
                            if !self.active_services.contains(name) {
                                self.errors.push(
                                    Diagnostic::error(
                                        "E0401",
                                        format!(
                                            "call to `{}.{}` requires service `{}` which is neither in `needs` nor provided",
                                            name, method, name
                                        ),
                                        expr.span,
                                    )
                                    .with_note(format!(
                                        "add `needs {{ {} }}` to this function or wrap the call in `provide {{ ... }}`",
                                        name
                                    )),
                                );
                            }
                            self.check_call_args(&params, args);
                            expr.ty = ret.clone();
                            return ret;
                        }
                    }
                    // Check companion function `Type.method`
                    let full = format!("{}.{}", name, method);
                    if let Some(sig) = self.env.functions.get(&full).cloned() {
                        if self.in_pure_fn && self.impure_fns.contains(&full) {
                            self.errors.push(Diagnostic::error(
                                "E0405",
                                format!("`pure` function cannot call impure function `{}`", full),
                                expr.span,
                            ));
                        }
                        self.check_needs(&sig.needs, &full, expr.span);
                        self.check_call_args(&sig.params, args);
                        expr.ty = sig.ret.clone();
                        return sig.ret;
                    }
                }

                let rty = self.check_expr(receiver);
                match &rty {
                    TypeExpr::Vec(inner) => match method.as_str() {
                        "push" => {
                            if let Some(a) = args.first_mut() {
                                let at = self.check_expr(a);
                                self.expect_assignable(inner, &at, a.span);
                            }
                            TypeExpr::Void
                        }
                        "reserve" | "clear" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Void
                        }
                        "len" => TypeExpr::U64,
                        "clone" => rty.clone(),
                        "get" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            *inner.clone()
                        }
                        _ => TypeExpr::Unknown,
                    },
                    TypeExpr::Table(inner) => match method.as_str() {
                        "push" => {
                            if let Some(a) = args.first_mut() {
                                let at = self.check_expr(a);
                                self.expect_assignable(inner, &at, a.span);
                            }
                            TypeExpr::Void
                        }
                        "reserve" | "clear" | "swap_remove" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Void
                        }
                        "len" => TypeExpr::U64,
                        "clone" => rty.clone(),
                        "get" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            *inner.clone()
                        }
                        _ => TypeExpr::Unknown,
                    },
                    TypeExpr::Map(k, v) => match method.as_str() {
                        "set" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Void
                        }
                        "get" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Option(v.clone())
                        }
                        "get_or" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            *v.clone()
                        }
                        "contains" | "remove" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Bool
                        }
                        "clear" => TypeExpr::Void,
                        "len" => TypeExpr::U64,
                        _ => {
                            let _ = k;
                            TypeExpr::Unknown
                        }
                    },
                    TypeExpr::Option(inner) => match method.as_str() {
                        "is_some" | "is_none" => TypeExpr::Bool,
                        "unwrap_or" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            *inner.clone()
                        }
                        _ => TypeExpr::Unknown,
                    },
                    TypeExpr::Result(ok, err) => match method.as_str() {
                        "is_ok" | "is_err" => TypeExpr::Bool,
                        "unwrap_or" => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            *ok.clone()
                        }
                        _ => {
                            let _ = err;
                            TypeExpr::Unknown
                        }
                    },
                    TypeExpr::Str => match method.as_str() {
                        "len" => TypeExpr::U64,
                        "clone" => TypeExpr::Str,
                        _ => {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Unknown
                        }
                    },
                    TypeExpr::Named(sname) => {
                        let full = format!("{}.{}", sname, method);
                        if let Some(sig) = self.env.functions.get(&full).cloned() {
                            if self.in_pure_fn && self.impure_fns.contains(&full) {
                                self.errors.push(Diagnostic::error(
                                    "E0405",
                                    format!("`pure` function cannot call impure function `{}`", full),
                                    expr.span,
                                ));
                            }
                            self.check_needs(&sig.needs, &full, expr.span);
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            sig.ret
                        } else {
                            for a in args.iter_mut() {
                                self.check_expr(a);
                            }
                            TypeExpr::Unknown
                        }
                    }
                    _ => {
                        for a in args.iter_mut() {
                            self.check_expr(a);
                        }
                        TypeExpr::Unknown
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.check_expr(scrutinee);
                let mut result_ty = TypeExpr::Unknown;
                for arm in arms.iter_mut() {
                    self.scopes.push(HashMap::new());
                    match &arm.pattern {
                        Pattern::Variant { variant, binding: Some(b), .. } => {
                            let bt = match &st {
                                TypeExpr::Option(inner) if variant == "Some" => *inner.clone(),
                                TypeExpr::Result(ok, _) if variant == "Ok" => *ok.clone(),
                                TypeExpr::Result(_, err) if variant == "Err" => *err.clone(),
                                TypeExpr::Named(en) => self
                                    .env
                                    .enums
                                    .get(en)
                                    .and_then(|e| e.variants.get(variant))
                                    .and_then(|p| p.clone())
                                    .unwrap_or(TypeExpr::Unknown),
                                _ => TypeExpr::Unknown,
                            };
                            self.define_var(b.clone(), bt);
                        }
                        Pattern::Ident(b) => {
                            self.define_var(b.clone(), st.clone());
                        }
                        _ => {}
                    }
                    let at = self.check_expr(&mut arm.body);
                    if result_ty == TypeExpr::Unknown && at != TypeExpr::Unknown {
                        result_ty = at;
                    }
                    self.scopes.pop();
                }
                result_ty
            }
            ExprKind::SweepReduce { var, table_expr, predicate, op, body, .. } => {
                let tbl_ty = self.check_expr(table_expr);
                let row_ty = match tbl_ty {
                    TypeExpr::Table(inner) => *inner,
                    TypeExpr::Unknown => TypeExpr::Unknown,
                    other => {
                        self.errors.push(Diagnostic::error(
                            "E0602",
                            format!("`sweep ... reduce` requires a `Table<S>`, found `{}`", other.display_name()),
                            table_expr.span,
                        ));
                        TypeExpr::Unknown
                    }
                };
                self.scopes.push(HashMap::new());
                self.define_var(var.clone(), row_ty);
                if let Some(pred) = predicate {
                    let pt = self.check_expr(pred);
                    if pt != TypeExpr::Bool && pt != TypeExpr::Unknown {
                        self.errors.push(Diagnostic::error(
                            "E0603",
                            format!("`sweep ... where` predicate must be `bool`, found `{}`", pt.display_name()),
                            pred.span,
                        ));
                    }
                }
                let bt = self.check_expr(body);
                self.scopes.pop();
                match op {
                    ReduceOp::Count => TypeExpr::U64,
                    ReduceOp::Sum | ReduceOp::Min | ReduceOp::Max => {
                        if bt.is_numeric() { bt } else { TypeExpr::F64 }
                    }
                }
            }
            ExprKind::Block(stmts, tail) => {
                self.scopes.push(HashMap::new());
                for s in stmts.iter_mut() {
                    self.check_stmt(s);
                }
                let t = if let Some(te) = tail {
                    self.check_expr(te)
                } else {
                    TypeExpr::Void
                };
                self.scopes.pop();
                t
            }
        };
        expr.ty = ty.clone();
        ty
    }

    fn check_needs(&mut self, needs: &[String], callee: &str, span: Span) {
        for req in needs {
            if !self.active_services.contains(req) {
                self.errors.push(
                    Diagnostic::error(
                        "E0401",
                        format!(
                            "call to `{}` requires service `{}` which is neither in `needs` nor provided",
                            callee, req
                        ),
                        span,
                    )
                    .with_note(format!(
                        "add `needs {{ {} }}` to this function or wrap the call in `provide {{ ... }}`",
                        req
                    )),
                );
            }
        }
    }

    fn check_call_args(&mut self, params: &[Param], args: &mut [Expr]) {
        for (i, arg) in args.iter_mut().enumerate() {
            let at = self.check_expr(arg);
            if let Some(p) = params.get(i) {
                self.expect_assignable(&p.ty, &at, arg.span);
                // Passing an owned variable to a `move` param consumes it
                if p.mode == ParamMode::Move {
                    if let ExprKind::Ident(n) = &arg.kind {
                        self.mark_moved(n, arg.span);
                    }
                }
            }
        }
    }

    fn check_builtin_call(&mut self, name: &str, args: &mut [Expr], _span: Span) -> Option<TypeExpr> {
        match name {
            "print" | "println" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Void)
            }
            "time_ns" => Some(TypeExpr::U64),
            "time_ms" => Some(TypeExpr::F64),
            "abs_f64" | "sqrt" | "sin" | "cos" | "exp" | "log" | "log2" | "log10"
            | "tanh" | "tan" | "pow" | "floor" | "ceil" | "min_f64" | "max_f64"
            | "clamp_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::F64)
            }
            "rng_seed" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Void)
            }
            "rand_u64" => Some(TypeExpr::U64),
            "rand_int" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::I64)
            }
            "rand_f64" | "rand_normal" => Some(TypeExpr::F64),
            "read_file" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Str)
            }
            "write_file" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Bool)
            }
            "str_byte_at" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::I64)
            }
            "char_from_byte" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Str)
            }
            "vec_zeros_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Vec(Box::new(TypeExpr::F64)))
            }
            "vec_zeros_i64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Vec(Box::new(TypeExpr::I64)))
            }
            "vec_fill_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Void)
            }
            "args_len" => Some(TypeExpr::I64),
            "arg_at" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Str)
            }
            "read_line" => Some(TypeExpr::Str),
            "str_eq" | "str_starts_with" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Bool)
            }
            "str_concat" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Str)
            }
            "parse_i64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::I64)
            }
            "parse_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::F64)
            }
            "write_f64_file" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Bool)
            }
            "read_f64_file" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Vec(Box::new(TypeExpr::F64)))
            }
            "blas_dot" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::F64)
            }
            "blas_axpy" | "blas_gemv" | "blas_gemm" | "blas_gemm_nt" | "blas_gemm_tn" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Void)
            }
            "to_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::F64)
            }
            "to_i64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::I64)
            }
            "to_u64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::U64)
            }
            "fmt_f64" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Str)
            }
            "approx_eq" => {
                for a in args.iter_mut() {
                    self.check_expr(a);
                }
                Some(TypeExpr::Bool)
            }
            _ => None,
        }
    }

    fn expect_assignable(&mut self, expected: &TypeExpr, got: &TypeExpr, span: Span) {
        if *expected == TypeExpr::Unknown || *got == TypeExpr::Unknown {
            return;
        }
        if expected == got {
            return;
        }
        // Allow numeric widening / integer literal compatibility for ergonomics
        if expected.is_numeric() && got.is_numeric() {
            return;
        }
        // Option<T> matches Option<Unknown> (`.None`)
        if let (TypeExpr::Option(_), TypeExpr::Option(g)) = (expected, got) {
            if **g == TypeExpr::Unknown {
                return;
            }
        }
        // Result<T, E> wildcard matching for `.Ok(...)` / `.Err(...)`
        if let (TypeExpr::Result(eo, ee), TypeExpr::Result(go, ge)) = (expected, got) {
            let ok_ok = **eo == TypeExpr::Unknown || **go == TypeExpr::Unknown || eo == go;
            let err_ok = **ee == TypeExpr::Unknown || **ge == TypeExpr::Unknown || ee == ge;
            if ok_ok && err_ok {
                return;
            }
        }
        self.errors.push(Diagnostic::error(
            "E0206",
            format!("type mismatch: expected `{}`, found `{}`", expected.display_name(), got.display_name()),
            span,
        ));
    }
}

fn collect_free_in_block(stmts: &[Stmt], bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    let mut local_bound = bound.clone();
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_free_in_expr(value, &local_bound, out);
                local_bound.insert(name.clone());
            }
            Stmt::Assign { target, value, .. } => {
                collect_free_in_expr(target, &local_bound, out);
                collect_free_in_expr(value, &local_bound, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_free_in_expr(cond, &local_bound, out);
                collect_free_in_block(then_body, &local_bound, out);
                if let Some(eb) = else_body {
                    collect_free_in_block(eb, &local_bound, out);
                }
            }
            Stmt::While { cond, invariants, body, .. } => {
                collect_free_in_expr(cond, &local_bound, out);
                for inv in invariants {
                    collect_free_in_expr(inv, &local_bound, out);
                }
                collect_free_in_block(body, &local_bound, out);
            }
            Stmt::ForRange { var, start, end, invariants, body, .. } => {
                collect_free_in_expr(start, &local_bound, out);
                collect_free_in_expr(end, &local_bound, out);
                let mut inner = local_bound.clone();
                inner.insert(var.clone());
                for inv in invariants {
                    collect_free_in_expr(inv, &inner, out);
                }
                collect_free_in_block(body, &inner, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::ExprStmt { expr: v, .. } => {
                collect_free_in_expr(v, &local_bound, out);
            }
            _ => {}
        }
    }
}

fn collect_free_in_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_free_in_expr(left, bound, out);
            collect_free_in_expr(right, bound, out);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) | ExprKind::Old(e) => {
            collect_free_in_expr(e, bound, out);
        }
        ExprKind::Forall { var, table, body } => {
            collect_free_in_expr(table, bound, out);
            let mut inner = bound.clone();
            inner.insert(var.clone());
            collect_free_in_expr(body, &inner, out);
        }
        ExprKind::Call { callee, args, .. } => {
            collect_free_in_expr(callee, bound, out);
            for a in args {
                collect_free_in_expr(a, bound, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_free_in_expr(receiver, bound, out);
            for a in args {
                collect_free_in_expr(a, bound, out);
            }
        }
        ExprKind::FieldAccess { object, .. } => collect_free_in_expr(object, bound, out),
        ExprKind::Index { object, index } => {
            collect_free_in_expr(object, bound, out);
            collect_free_in_expr(index, bound, out);
        }
        ExprKind::Block(stmts, tail) => {
            collect_free_in_block(stmts, bound, out);
            if let Some(t) = tail {
                collect_free_in_expr(t, bound, out);
            }
        }
        _ => {}
    }
}

fn block_is_directly_impure(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Provide { .. } => true,
        Stmt::Let { value, .. } | Stmt::ExprStmt { expr: value, .. } => expr_is_directly_impure(value),
        Stmt::Assign { target, value, .. } => expr_is_directly_impure(target) || expr_is_directly_impure(value),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_is_directly_impure(cond)
                || block_is_directly_impure(then_body)
                || else_body.as_ref().map(|eb| block_is_directly_impure(eb)).unwrap_or(false)
        }
        Stmt::While { cond, body, .. } => expr_is_directly_impure(cond) || block_is_directly_impure(body),
        Stmt::ForRange { start, end, body, .. } => {
            expr_is_directly_impure(start) || expr_is_directly_impure(end) || block_is_directly_impure(body)
        }
        Stmt::Return { value: Some(v), .. } => expr_is_directly_impure(v),
        Stmt::Sweep(sw) => {
            expr_is_directly_impure(&sw.table_expr)
                || sw.predicate.as_ref().map(expr_is_directly_impure).unwrap_or(false)
                || block_is_directly_impure(&sw.body)
        }
        _ => false,
    })
}

fn expr_is_directly_impure(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(n) = &callee.kind {
                if is_impure_builtin(n) {
                    return true;
                }
            }
            expr_is_directly_impure(callee) || args.iter().any(expr_is_directly_impure)
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_is_directly_impure(receiver) || args.iter().any(expr_is_directly_impure)
        }
        ExprKind::Binary { left, right, .. } => expr_is_directly_impure(left) || expr_is_directly_impure(right),
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) | ExprKind::Old(e) => {
            expr_is_directly_impure(e)
        }
        ExprKind::FieldAccess { object, .. } => expr_is_directly_impure(object),
        ExprKind::Index { object, index } => expr_is_directly_impure(object) || expr_is_directly_impure(index),
        ExprKind::StructInit { fields, .. } => fields.iter().any(|(_, e)| expr_is_directly_impure(e)),
        ExprKind::EnumInit { payload: Some(p), .. } => expr_is_directly_impure(p),
        ExprKind::Match { scrutinee, arms } => {
            expr_is_directly_impure(scrutinee) || arms.iter().any(|a| expr_is_directly_impure(&a.body))
        }
        ExprKind::InterpStr(parts) => parts.iter().any(|p| match p {
            InterpExprPart::Expr(e) => expr_is_directly_impure(e),
            InterpExprPart::Literal(_) => false,
        }),
        ExprKind::Block(stmts, tail) => {
            block_is_directly_impure(stmts) || tail.as_ref().map(|t| expr_is_directly_impure(t)).unwrap_or(false)
        }
        _ => false,
    }
}

fn block_calls_any_fn(stmts: &[Stmt], targets: &BTreeSet<String>) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::ExprStmt { expr: value, .. } => expr_calls_any_fn(value, targets),
        Stmt::Assign { target, value, .. } => expr_calls_any_fn(target, targets) || expr_calls_any_fn(value, targets),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_calls_any_fn(cond, targets)
                || block_calls_any_fn(then_body, targets)
                || else_body.as_ref().map(|eb| block_calls_any_fn(eb, targets)).unwrap_or(false)
        }
        Stmt::While { cond, body, .. } => expr_calls_any_fn(cond, targets) || block_calls_any_fn(body, targets),
        Stmt::ForRange { start, end, body, .. } => {
            expr_calls_any_fn(start, targets) || expr_calls_any_fn(end, targets) || block_calls_any_fn(body, targets)
        }
        Stmt::Return { value: Some(v), .. } => expr_calls_any_fn(v, targets),
        Stmt::Provide { body, .. } => block_calls_any_fn(body, targets),
        Stmt::Sweep(sw) => block_calls_any_fn(&sw.body, targets),
        _ => false,
    })
}

fn expr_calls_any_fn(expr: &Expr, targets: &BTreeSet<String>) -> bool {
    match &expr.kind {
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(n) = &callee.kind {
                if targets.contains(n) {
                    return true;
                }
            }
            args.iter().any(|a| expr_calls_any_fn(a, targets))
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            if let ExprKind::Ident(n) = &receiver.kind {
                if targets.contains(&format!("{}.{}", n, method)) {
                    return true;
                }
            }
            expr_calls_any_fn(receiver, targets) || args.iter().any(|a| expr_calls_any_fn(a, targets))
        }
        ExprKind::Binary { left, right, .. } => expr_calls_any_fn(left, targets) || expr_calls_any_fn(right, targets),
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) | ExprKind::Old(e) => {
            expr_calls_any_fn(e, targets)
        }
        ExprKind::FieldAccess { object, .. } => expr_calls_any_fn(object, targets),
        ExprKind::Index { object, index } => expr_calls_any_fn(object, targets) || expr_calls_any_fn(index, targets),
        ExprKind::StructInit { fields, .. } => fields.iter().any(|(_, e)| expr_calls_any_fn(e, targets)),
        ExprKind::EnumInit { payload: Some(p), .. } => expr_calls_any_fn(p, targets),
        ExprKind::Match { scrutinee, arms } => {
            expr_calls_any_fn(scrutinee, targets) || arms.iter().any(|a| expr_calls_any_fn(&a.body, targets))
        }
        ExprKind::InterpStr(parts) => parts.iter().any(|p| match p {
            InterpExprPart::Expr(e) => expr_calls_any_fn(e, targets),
            InterpExprPart::Literal(_) => false,
        }),
        ExprKind::Block(stmts, tail) => {
            block_calls_any_fn(stmts, targets) || tail.as_ref().map(|t| expr_calls_any_fn(t, targets)).unwrap_or(false)
        }
        _ => false,
    }
}
