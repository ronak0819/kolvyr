use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Compile-time monomorphization pass for user-defined generic `struct<T>` and `fn foo<T>(...)`.
/// Replaces generic templates with concrete mangled definitions (`Pair__i64__f64`, `max_of__f64`).
pub fn monomorphize(program: &mut Program) {
    let mut generic_structs: HashMap<String, StructDef> = HashMap::new();
    let mut generic_fns: HashMap<String, FnDef> = HashMap::new();

    for item in &program.items {
        match item {
            Item::Struct(s) if !s.type_params.is_empty() => {
                generic_structs.insert(s.name.clone(), s.clone());
            }
            Item::Fn(f) if !f.type_params.is_empty() && f.receiver.is_none() => {
                generic_fns.insert(f.name.clone(), f.clone());
            }
            _ => {}
        }
    }

    if generic_structs.is_empty() && generic_fns.is_empty() {
        return;
    }

    let mut inst_structs: BTreeSet<String> = BTreeSet::new();
    let mut inst_fns: BTreeSet<String> = BTreeSet::new();
    let mut new_items: Vec<Item> = Vec::new();

    // Iteratively specialize until a fixed point (handles generic calling generic!)
    for _pass in 0..8 {
        let mut pending_structs: Vec<(String, Vec<TypeExpr>)> = Vec::new();
        let mut pending_fns: Vec<(String, Vec<TypeExpr>)> = Vec::new();

        for item in program.items.iter_mut().chain(new_items.iter_mut()) {
            match item {
                Item::Struct(s) if s.type_params.is_empty() => {
                    for f in &mut s.fields {
                        collect_and_rewrite_ty(&mut f.ty, &generic_structs, &mut pending_structs);
                    }
                }
                Item::Enum(e) => {
                    for v in &mut e.variants {
                        if let Some(pt) = &mut v.payload {
                            collect_and_rewrite_ty(pt, &generic_structs, &mut pending_structs);
                        }
                    }
                }
                Item::Fn(f) if f.type_params.is_empty() => {
                    collect_in_fn(f, &generic_structs, &generic_fns, &mut pending_structs, &mut pending_fns);
                }
                Item::Layer(l) => {
                    for m in &mut l.methods {
                        collect_in_fn(m, &generic_structs, &generic_fns, &mut pending_structs, &mut pending_fns);
                    }
                }
                Item::Test(t) => {
                    collect_in_block(&mut t.body, &generic_structs, &generic_fns, &mut pending_structs, &mut pending_fns, &HashMap::new());
                }
                Item::Const(c) => {
                    collect_and_rewrite_ty(&mut c.ty, &generic_structs, &mut pending_structs);
                    collect_in_expr(&mut c.value, &generic_structs, &generic_fns, &mut pending_structs, &mut pending_fns, &HashMap::new());
                }
                _ => {}
            }
        }

        let mut added = false;
        for (sname, targs) in pending_structs {
            let mangled = mangle_instance(&sname, &targs);
            if inst_structs.insert(mangled.clone()) {
                if let Some(tmpl) = generic_structs.get(&sname) {
                    let subst = build_subst(&tmpl.type_params, &targs);
                    let mut conc = tmpl.clone();
                    conc.name = mangled;
                    conc.type_params.clear();
                    for f in &mut conc.fields {
                        f.ty = subst_ty(&f.ty, &subst);
                    }
                    new_items.push(Item::Struct(conc));
                    added = true;
                }
            }
        }
        for (fname, targs) in pending_fns {
            let mangled = mangle_instance(&fname, &targs);
            if inst_fns.insert(mangled.clone()) {
                if let Some(tmpl) = generic_fns.get(&fname) {
                    let subst = build_subst(&tmpl.type_params, &targs);
                    let mut conc = tmpl.clone();
                    conc.name = mangled;
                    conc.type_params.clear();
                    for p in &mut conc.params {
                        p.ty = subst_ty(&p.ty, &subst);
                    }
                    conc.ret = subst_ty(&conc.ret, &subst);
                    for req in &mut conc.requires {
                        subst_expr(req, &subst);
                    }
                    for (_, ens) in &mut conc.ensures {
                        subst_expr(ens, &subst);
                    }
                    subst_block(&mut conc.body, &subst);
                    new_items.push(Item::Fn(conc));
                    added = true;
                }
            }
        }

        if !added {
            break;
        }
    }

    // Remove generic templates and insert concrete instantiations before functions
    let non_generic: Vec<Item> = program
        .items
        .drain(..)
        .filter(|item| match item {
            Item::Struct(s) => s.type_params.is_empty(),
            Item::Fn(f) => f.type_params.is_empty(),
            _ => true,
        })
        .collect();

    let mut structs_first = Vec::new();
    let mut fns_later = Vec::new();
    for item in new_items {
        if matches!(item, Item::Struct(_)) {
            structs_first.push(item);
        } else {
            fns_later.push(item);
        }
    }
    program.items.extend(structs_first);
    program.items.extend(fns_later);
    program.items.extend(non_generic);
}

fn mangle_instance(base: &str, targs: &[TypeExpr]) -> String {
    let parts: Vec<String> = targs.iter().map(mangle_ty_part).collect();
    format!("{}__{}", base, parts.join("__"))
}

fn mangle_ty_part(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::I64 => "i64".into(),
        TypeExpr::U64 => "u64".into(),
        TypeExpr::I32 => "i32".into(),
        TypeExpr::U32 => "u32".into(),
        TypeExpr::F64 => "f64".into(),
        TypeExpr::F32 => "f32".into(),
        TypeExpr::Bool => "bool".into(),
        TypeExpr::Str => "str".into(),
        TypeExpr::Void => "void".into(),
        TypeExpr::Named(n) => n.clone(),
        TypeExpr::Vec(t) => format!("Vec_{}", mangle_ty_part(t)),
        TypeExpr::Table(t) => format!("Tbl_{}", mangle_ty_part(t)),
        TypeExpr::Map(k, v) => format!("Map_{}_{}", mangle_ty_part(k), mangle_ty_part(v)),
        TypeExpr::Option(t) => format!("Opt_{}", mangle_ty_part(t)),
        TypeExpr::Result(a, b) => format!("Res_{}_{}", mangle_ty_part(a), mangle_ty_part(b)),
        TypeExpr::Generic(n, args) => mangle_instance(n, args),
        TypeExpr::Fn(ps, r) => format!("Fn_{}_{}", ps.iter().map(mangle_ty_part).collect::<Vec<_>>().join("_"), mangle_ty_part(r)),
        TypeExpr::Unknown => "i64".into(),
    }
}

fn build_subst(params: &[String], args: &[TypeExpr]) -> BTreeMap<String, TypeExpr> {
    let mut m = BTreeMap::new();
    for (p, a) in params.iter().zip(args.iter()) {
        m.insert(p.clone(), a.clone());
    }
    m
}

fn subst_ty(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    match ty {
        TypeExpr::Named(n) => subst.get(n).cloned().unwrap_or_else(|| ty.clone()),
        TypeExpr::Vec(t) => TypeExpr::Vec(Box::new(subst_ty(t, subst))),
        TypeExpr::Table(t) => TypeExpr::Table(Box::new(subst_ty(t, subst))),
        TypeExpr::Map(k, v) => TypeExpr::Map(Box::new(subst_ty(k, subst)), Box::new(subst_ty(v, subst))),
        TypeExpr::Option(t) => TypeExpr::Option(Box::new(subst_ty(t, subst))),
        TypeExpr::Result(a, b) => TypeExpr::Result(Box::new(subst_ty(a, subst)), Box::new(subst_ty(b, subst))),
        TypeExpr::Generic(n, args) => {
            TypeExpr::Generic(n.clone(), args.iter().map(|a| subst_ty(a, subst)).collect())
        }
        TypeExpr::Fn(ps, r) => TypeExpr::Fn(
            ps.iter().map(|p| subst_ty(p, subst)).collect(),
            Box::new(subst_ty(r, subst)),
        ),
        other => other.clone(),
    }
}

fn subst_block(stmts: &mut [Stmt], subst: &BTreeMap<String, TypeExpr>) {
    for s in stmts {
        match s {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    *t = subst_ty(t, subst);
                }
                subst_expr(value, subst);
            }
            Stmt::Assign { target, value, .. } => {
                subst_expr(target, subst);
                subst_expr(value, subst);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                subst_expr(cond, subst);
                subst_block(then_body, subst);
                if let Some(eb) = else_body {
                    subst_block(eb, subst);
                }
            }
            Stmt::While { cond, invariants, body, .. } => {
                subst_expr(cond, subst);
                for inv in invariants {
                    subst_expr(inv, subst);
                }
                subst_block(body, subst);
            }
            Stmt::ForRange { start, end, invariants, body, .. } => {
                subst_expr(start, subst);
                subst_expr(end, subst);
                for inv in invariants {
                    subst_expr(inv, subst);
                }
                subst_block(body, subst);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::ExprStmt { expr: v, .. } => subst_expr(v, subst),
            Stmt::Assert { cond, message, .. } => {
                subst_expr(cond, subst);
                if let Some(m) = message {
                    subst_expr(m, subst);
                }
            }
            Stmt::Provide { body, .. } => subst_block(body, subst),
            Stmt::Sweep(sw) => {
                subst_expr(&mut sw.table_expr, subst);
                if let Some(p) = &mut sw.predicate {
                    subst_expr(p, subst);
                }
                for inv in &mut sw.invariants {
                    subst_expr(inv, subst);
                }
                subst_block(&mut sw.body, subst);
            }
            _ => {}
        }
    }
}

fn subst_expr(expr: &mut Expr, subst: &BTreeMap<String, TypeExpr>) {
    match &mut expr.kind {
        ExprKind::Binary { left, right, .. } => {
            subst_expr(left, subst);
            subst_expr(right, subst);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) | ExprKind::Old(e) => subst_expr(e, subst),
        ExprKind::Forall { table, body, .. } => {
            subst_expr(table, subst);
            subst_expr(body, subst);
        }
        ExprKind::Cast { expr: e, ty } => {
            subst_expr(e, subst);
            *ty = subst_ty(ty, subst);
        }
        ExprKind::Call { callee, type_args, args } => {
            subst_expr(callee, subst);
            for t in type_args {
                *t = subst_ty(t, subst);
            }
            for a in args {
                subst_expr(a, subst);
            }
        }
        ExprKind::MethodCall { receiver, type_args, args, .. } => {
            subst_expr(receiver, subst);
            for t in type_args {
                *t = subst_ty(t, subst);
            }
            for a in args {
                subst_expr(a, subst);
            }
        }
        ExprKind::FieldAccess { object, .. } => subst_expr(object, subst),
        ExprKind::Index { object, index } => {
            subst_expr(object, subst);
            subst_expr(index, subst);
        }
        ExprKind::StructInit { type_args, fields, .. } => {
            for t in type_args {
                *t = subst_ty(t, subst);
            }
            for (_, e) in fields {
                subst_expr(e, subst);
            }
        }
        ExprKind::EnumInit { payload: Some(p), .. } => subst_expr(p, subst),
        ExprKind::Match { scrutinee, arms } => {
            subst_expr(scrutinee, subst);
            for a in arms {
                subst_expr(&mut a.body, subst);
            }
        }
        ExprKind::InterpStr(parts) => {
            for p in parts {
                if let InterpExprPart::Expr(e) = p {
                    subst_expr(e, subst);
                }
            }
        }
        ExprKind::Closure { params, ret, body, tail, .. } => {
            for (_, pt) in params {
                *pt = subst_ty(pt, subst);
            }
            *ret = subst_ty(ret, subst);
            subst_block(body, subst);
            if let Some(t) = tail {
                subst_expr(t, subst);
            }
        }
        ExprKind::Block(stmts, tail) => {
            subst_block(stmts, subst);
            if let Some(t) = tail {
                subst_expr(t, subst);
            }
        }
        _ => {}
    }
}

fn collect_and_rewrite_ty(
    ty: &mut TypeExpr,
    generic_structs: &HashMap<String, StructDef>,
    pending_structs: &mut Vec<(String, Vec<TypeExpr>)>,
) {
    match ty {
        TypeExpr::Generic(name, args) => {
            for a in args.iter_mut() {
                collect_and_rewrite_ty(a, generic_structs, pending_structs);
            }
            if generic_structs.contains_key(name) {
                let mangled = mangle_instance(name, args);
                pending_structs.push((name.clone(), args.clone()));
                *ty = TypeExpr::Named(mangled);
            }
        }
        TypeExpr::Vec(t) | TypeExpr::Table(t) | TypeExpr::Option(t) => {
            collect_and_rewrite_ty(t, generic_structs, pending_structs);
        }
        TypeExpr::Map(k, v) | TypeExpr::Result(k, v) => {
            collect_and_rewrite_ty(k, generic_structs, pending_structs);
            collect_and_rewrite_ty(v, generic_structs, pending_structs);
        }
        TypeExpr::Fn(ps, r) => {
            for p in ps {
                collect_and_rewrite_ty(p, generic_structs, pending_structs);
            }
            collect_and_rewrite_ty(r, generic_structs, pending_structs);
        }
        _ => {}
    }
}

fn collect_in_fn(
    f: &mut FnDef,
    generic_structs: &HashMap<String, StructDef>,
    generic_fns: &HashMap<String, FnDef>,
    pending_structs: &mut Vec<(String, Vec<TypeExpr>)>,
    pending_fns: &mut Vec<(String, Vec<TypeExpr>)>,
) {
    let mut env = HashMap::new();
    for p in &mut f.params {
        collect_and_rewrite_ty(&mut p.ty, generic_structs, pending_structs);
        env.insert(p.name.clone(), p.ty.clone());
    }
    collect_and_rewrite_ty(&mut f.ret, generic_structs, pending_structs);
    for req in &mut f.requires {
        collect_in_expr(req, generic_structs, generic_fns, pending_structs, pending_fns, &env);
    }
    collect_in_block(&mut f.body, generic_structs, generic_fns, pending_structs, pending_fns, &env);
    for (binder, ens) in &mut f.ensures {
        let mut eenv = env.clone();
        if binder != "_" {
            eenv.insert(binder.clone(), f.ret.clone());
        }
        collect_in_expr(ens, generic_structs, generic_fns, pending_structs, pending_fns, &eenv);
    }
}

fn collect_in_block(
    stmts: &mut [Stmt],
    generic_structs: &HashMap<String, StructDef>,
    generic_fns: &HashMap<String, FnDef>,
    pending_structs: &mut Vec<(String, Vec<TypeExpr>)>,
    pending_fns: &mut Vec<(String, Vec<TypeExpr>)>,
    outer_env: &HashMap<String, TypeExpr>,
) {
    let mut env = outer_env.clone();
    for s in stmts {
        match s {
            Stmt::Let { name, ty, value, .. } => {
                if let Some(t) = ty {
                    collect_and_rewrite_ty(t, generic_structs, pending_structs);
                    env.insert(name.clone(), t.clone());
                }
                collect_in_expr(value, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                if ty.is_none() {
                    if let Some(inf) = guess_expr_ty(value, &env) {
                        env.insert(name.clone(), inf);
                    }
                }
            }
            Stmt::Assign { target, value, .. } => {
                collect_in_expr(target, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                collect_in_expr(value, generic_structs, generic_fns, pending_structs, pending_fns, &env);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_in_expr(cond, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                collect_in_block(then_body, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                if let Some(eb) = else_body {
                    collect_in_block(eb, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                }
            }
            Stmt::While { cond, invariants, body, .. } => {
                collect_in_expr(cond, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                for inv in invariants {
                    collect_in_expr(inv, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                }
                collect_in_block(body, generic_structs, generic_fns, pending_structs, pending_fns, &env);
            }
            Stmt::ForRange { var, start, end, invariants, body, .. } => {
                collect_in_expr(start, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                collect_in_expr(end, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                let mut inner = env.clone();
                inner.insert(var.clone(), TypeExpr::I64);
                for inv in invariants {
                    collect_in_expr(inv, generic_structs, generic_fns, pending_structs, pending_fns, &inner);
                }
                collect_in_block(body, generic_structs, generic_fns, pending_structs, pending_fns, &inner);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::ExprStmt { expr: v, .. } => {
                collect_in_expr(v, generic_structs, generic_fns, pending_structs, pending_fns, &env);
            }
            Stmt::Assert { cond, message, .. } => {
                collect_in_expr(cond, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                if let Some(m) = message {
                    collect_in_expr(m, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                }
            }
            Stmt::Provide { body, .. } => {
                collect_in_block(body, generic_structs, generic_fns, pending_structs, pending_fns, &env);
            }
            Stmt::Sweep(sw) => {
                collect_in_expr(&mut sw.table_expr, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                if let Some(p) = &mut sw.predicate {
                    collect_in_expr(p, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                }
                for inv in &mut sw.invariants {
                    collect_in_expr(inv, generic_structs, generic_fns, pending_structs, pending_fns, &env);
                }
                collect_in_block(&mut sw.body, generic_structs, generic_fns, pending_structs, pending_fns, &env);
            }
            _ => {}
        }
    }
}

fn collect_in_expr(
    expr: &mut Expr,
    generic_structs: &HashMap<String, StructDef>,
    generic_fns: &HashMap<String, FnDef>,
    pending_structs: &mut Vec<(String, Vec<TypeExpr>)>,
    pending_fns: &mut Vec<(String, Vec<TypeExpr>)>,
    env: &HashMap<String, TypeExpr>,
) {
    match &mut expr.kind {
        ExprKind::Call { callee, type_args, args } => {
            for t in type_args.iter_mut() {
                collect_and_rewrite_ty(t, generic_structs, pending_structs);
            }
            for a in args.iter_mut() {
                collect_in_expr(a, generic_structs, generic_fns, pending_structs, pending_fns, env);
            }
            if let ExprKind::Ident(fname) = &mut callee.kind {
                if let Some(tmpl) = generic_fns.get(fname.as_str()) {
                    let chosen = if !type_args.is_empty() {
                        type_args.clone()
                    } else {
                        infer_fn_type_args(tmpl, args, env)
                    };
                    if chosen.len() == tmpl.type_params.len() && !chosen.contains(&TypeExpr::Unknown) {
                        let mangled = mangle_instance(fname, &chosen);
                        pending_fns.push((fname.clone(), chosen));
                        *fname = mangled;
                        type_args.clear();
                    }
                }
            }
        }
        ExprKind::StructInit { name, type_args, fields } => {
            for t in type_args.iter_mut() {
                collect_and_rewrite_ty(t, generic_structs, pending_structs);
            }
            for (_, e) in fields.iter_mut() {
                collect_in_expr(e, generic_structs, generic_fns, pending_structs, pending_fns, env);
            }
            if let Some(tmpl) = generic_structs.get(name.as_str()) {
                let chosen = if !type_args.is_empty() {
                    type_args.clone()
                } else {
                    infer_struct_type_args(tmpl, fields, env)
                };
                if chosen.len() == tmpl.type_params.len() && !chosen.contains(&TypeExpr::Unknown) {
                    let mangled = mangle_instance(name, &chosen);
                    pending_structs.push((name.clone(), chosen));
                    *name = mangled;
                    type_args.clear();
                }
            }
        }
        ExprKind::MethodCall { receiver, type_args, args, .. } => {
            collect_in_expr(receiver, generic_structs, generic_fns, pending_structs, pending_fns, env);
            for t in type_args.iter_mut() {
                collect_and_rewrite_ty(t, generic_structs, pending_structs);
            }
            for a in args.iter_mut() {
                collect_in_expr(a, generic_structs, generic_fns, pending_structs, pending_fns, env);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_in_expr(left, generic_structs, generic_fns, pending_structs, pending_fns, env);
            collect_in_expr(right, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) | ExprKind::Old(e) => {
            collect_in_expr(e, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::Forall { table, body, .. } => {
            collect_in_expr(table, generic_structs, generic_fns, pending_structs, pending_fns, env);
            collect_in_expr(body, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::Cast { expr: e, ty } => {
            collect_in_expr(e, generic_structs, generic_fns, pending_structs, pending_fns, env);
            collect_and_rewrite_ty(ty, generic_structs, pending_structs);
        }
        ExprKind::FieldAccess { object, .. } => {
            collect_in_expr(object, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::Index { object, index } => {
            collect_in_expr(object, generic_structs, generic_fns, pending_structs, pending_fns, env);
            collect_in_expr(index, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::EnumInit { payload: Some(p), .. } => {
            collect_in_expr(p, generic_structs, generic_fns, pending_structs, pending_fns, env);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_in_expr(scrutinee, generic_structs, generic_fns, pending_structs, pending_fns, env);
            for a in arms {
                collect_in_expr(&mut a.body, generic_structs, generic_fns, pending_structs, pending_fns, env);
            }
        }
        ExprKind::InterpStr(parts) => {
            for p in parts {
                if let InterpExprPart::Expr(e) = p {
                    collect_in_expr(e, generic_structs, generic_fns, pending_structs, pending_fns, env);
                }
            }
        }
        ExprKind::Closure { params, ret, body, tail, .. } => {
            let mut inner = env.clone();
            for (pn, pt) in params {
                collect_and_rewrite_ty(pt, generic_structs, pending_structs);
                inner.insert(pn.clone(), pt.clone());
            }
            collect_and_rewrite_ty(ret, generic_structs, pending_structs);
            collect_in_block(body, generic_structs, generic_fns, pending_structs, pending_fns, &inner);
            if let Some(t) = tail {
                collect_in_expr(t, generic_structs, generic_fns, pending_structs, pending_fns, &inner);
            }
        }
        ExprKind::Block(stmts, tail) => {
            collect_in_block(stmts, generic_structs, generic_fns, pending_structs, pending_fns, env);
            if let Some(t) = tail {
                collect_in_expr(t, generic_structs, generic_fns, pending_structs, pending_fns, env);
            }
        }
        _ => {}
    }
}

fn infer_fn_type_args(tmpl: &FnDef, args: &[Expr], env: &HashMap<String, TypeExpr>) -> Vec<TypeExpr> {
    let mut map: HashMap<String, TypeExpr> = HashMap::new();
    for (p, a) in tmpl.params.iter().zip(args.iter()) {
        if let TypeExpr::Named(tp) = &p.ty {
            if tmpl.type_params.contains(tp) && !map.contains_key(tp) {
                if let Some(g) = guess_expr_ty(a, env) {
                    map.insert(tp.clone(), g);
                }
            }
        }
    }
    tmpl.type_params.iter().map(|tp| map.get(tp).cloned().unwrap_or(TypeExpr::Unknown)).collect()
}

fn infer_struct_type_args(tmpl: &StructDef, fields: &[(String, Expr)], env: &HashMap<String, TypeExpr>) -> Vec<TypeExpr> {
    let mut map: HashMap<String, TypeExpr> = HashMap::new();
    for (fname, fexpr) in fields {
        if let Some(fd) = tmpl.fields.iter().find(|f| &f.name == fname) {
            if let TypeExpr::Named(tp) = &fd.ty {
                if tmpl.type_params.contains(tp) && !map.contains_key(tp) {
                    if let Some(g) = guess_expr_ty(fexpr, env) {
                        map.insert(tp.clone(), g);
                    }
                }
            }
        }
    }
    tmpl.type_params.iter().map(|tp| map.get(tp).cloned().unwrap_or(TypeExpr::Unknown)).collect()
}

fn guess_expr_ty(expr: &Expr, env: &HashMap<String, TypeExpr>) -> Option<TypeExpr> {
    match &expr.kind {
        ExprKind::Int(_) => Some(TypeExpr::I64),
        ExprKind::Float(_) => Some(TypeExpr::F64),
        ExprKind::Bool(_) => Some(TypeExpr::Bool),
        ExprKind::Str(_) | ExprKind::InterpStr(_) => Some(TypeExpr::Str),
        ExprKind::Ident(n) => env.get(n).cloned(),
        ExprKind::StructInit { name, type_args, .. } => {
            if type_args.is_empty() {
                Some(TypeExpr::Named(name.clone()))
            } else {
                Some(TypeExpr::Named(mangle_instance(name, type_args)))
            }
        }
        _ => None,
    }
}
