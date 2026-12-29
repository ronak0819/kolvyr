use crate::ast::*;
use crate::sema::TypeEnv;
use std::collections::BTreeSet;

/// Summary report emitted by `kolvyr inspect`.
#[derive(Debug, Clone)]
pub struct InspectReport {
    pub soa_structs: Vec<SoaStructReport>,
    pub sweeps: Vec<SweepReport>,
    pub fused_count: usize,
}

#[derive(Debug, Clone)]
pub struct SoaStructReport {
    pub name: String,
    pub field_count: usize,
    pub aos_row_bytes: usize,
    pub columns: Vec<(String, String, usize)>,
}

#[derive(Debug, Clone)]
pub struct SweepReport {
    pub location: String,
    pub kind: String,
    pub plan: SoaPlan,
}

pub fn optimize_and_plan(program: &mut Program, env: &TypeEnv) -> InspectReport {
    let mut report = InspectReport {
        soa_structs: Vec::new(),
        sweeps: Vec::new(),
        fused_count: 0,
    };

    for (name, info) in &env.structs {
        if info.is_soa {
            report.soa_structs.push(SoaStructReport {
                name: name.clone(),
                field_count: info.fields.len(),
                aos_row_bytes: info.row_bytes,
                columns: info
                    .fields
                    .iter()
                    .map(|(f, t)| (f.clone(), t.display_name(), t.byte_size()))
                    .collect(),
            });
        }
    }

    for item in &mut program.items {
        match item {
            Item::Fn(f) => {
                let loc = f.full_name();
                plan_block(&mut f.body, env, &loc, &mut report);
            }
            Item::Layer(l) => {
                for m in &mut l.methods {
                    let loc = format!("{}.{}", l.name, m.name);
                    plan_block(&mut m.body, env, &loc, &mut report);
                }
            }
            Item::Test(t) => {
                let loc = format!("test \"{}\"", t.name);
                plan_block(&mut t.body, env, &loc, &mut report);
            }
            _ => {}
        }
    }

    report
}

fn plan_block(stmts: &mut Vec<Stmt>, env: &TypeEnv, loc: &str, report: &mut InspectReport) {
    // First recurse into nested blocks and compute per-sweep SoA plans
    for stmt in stmts.iter_mut() {
        match stmt {
            Stmt::If { then_body, else_body, .. } => {
                plan_block(then_body, env, loc, report);
                if let Some(eb) = else_body {
                    plan_block(eb, env, loc, report);
                }
            }
            Stmt::While { body, .. } | Stmt::ForRange { body, .. } | Stmt::Provide { body, .. } => {
                plan_block(body, env, loc, report);
            }
            Stmt::Sweep(sw) => {
                let plan = compute_sweep_plan(sw, env);
                sw.plan = Some(plan);
            }
            Stmt::Let { value, .. } => {
                plan_expr(value, env, loc, report);
            }
            Stmt::ExprStmt { expr, .. } => {
                plan_expr(expr, env, loc, report);
            }
            Stmt::Assign { value, .. } => {
                plan_expr(value, env, loc, report);
            }
            Stmt::Return { value: Some(v), .. } => {
                plan_expr(v, env, loc, report);
            }
            _ => {}
        }
    }

    // Now fuse consecutive compatible `Stmt::Sweep` statements on the same table
    let old = std::mem::take(stmts);
    let mut fused: Vec<Stmt> = Vec::with_capacity(old.len());
    let mut i = 0usize;
    while i < old.len() {
        if let Stmt::Sweep(first) = &old[i] {
            if let Some(first_plan) = &first.plan {
                let mut stages = vec![FusedStage {
                    predicate: first.predicate.clone(),
                    body: first.body.clone(),
                }];
                let mut merged_read = first_plan.read_cols.clone();
                let mut merged_write = first_plan.write_cols.clone();
                let mut merged_simd = first_plan.simd_vectorizable;
                let mut merged_branchless = first_plan.branchless_mask;
                let mut merged_invariants = first.invariants.clone();
                let mut merged_span = first.span;
                let tbl_var = first_plan.table_var.clone();
                let tbl_struct = first_plan.table_struct.clone();
                let var = first.var.clone();
                let parallel = first.parallel;

                let mut j = i + 1;
                while j < old.len() {
                    if let Stmt::Sweep(next) = &old[j] {
                        if let Some(next_plan) = &next.plan {
                            if can_fuse(first_plan, next_plan, &merged_write, &stages[0].predicate, &next.predicate, parallel, next.parallel) {
                                // Rename `next.var` references if different from `var`
                                let mut next_body = next.body.clone();
                                let mut next_pred = next.predicate.clone();
                                if next.var != var {
                                    for s in &mut next_body {
                                        rename_var_in_stmt(s, &next.var, &var);
                                    }
                                    if let Some(p) = &mut next_pred {
                                        rename_var_in_expr(p, &next.var, &var);
                                    }
                                }
                                for inv in &next.invariants {
                                    let mut inv_c = inv.clone();
                                    if next.var != var {
                                        rename_var_in_expr(&mut inv_c, &next.var, &var);
                                    }
                                    merged_invariants.push(inv_c);
                                }
                                merged_read.extend(next_plan.read_cols.clone());
                                merged_write.extend(next_plan.write_cols.clone());
                                merged_simd = merged_simd && next_plan.simd_vectorizable;
                                merged_branchless = merged_branchless && next_plan.branchless_mask;
                                merged_span = merged_span.join(next.span);
                                stages.push(FusedStage {
                                    predicate: next_pred,
                                    body: next_body,
                                });
                                j += 1;
                                continue;
                            }
                        }
                    }
                    break;
                }

                if stages.len() > 1 {
                    let plan = build_plan(
                        env,
                        &tbl_struct,
                        &tbl_var,
                        parallel,
                        stages.len(),
                        merged_read,
                        merged_write,
                        merged_simd,
                        merged_branchless,
                        if merged_simd {
                            "fused pure columnar arithmetic (ivdep + 64B aligned)"
                        } else {
                            "fused loop (contains non-SIMD construct)"
                        }
                        .to_string(),
                    );
                    report.fused_count += 1;
                    report.sweeps.push(SweepReport {
                        location: loc.to_string(),
                        kind: format!("FusedSweep ({} stages)", stages.len()),
                        plan: plan.clone(),
                    });
                    fused.push(Stmt::FusedSweep(FusedSweepStmt {
                        parallel,
                        var,
                        table_var: tbl_var,
                        table_struct: tbl_struct,
                        invariants: merged_invariants,
                        stages,
                        plan,
                        span: merged_span,
                    }));
                    i = j;
                    continue;
                } else {
                    report.sweeps.push(SweepReport {
                        location: loc.to_string(),
                        kind: "Sweep".to_string(),
                        plan: first_plan.clone(),
                    });
                }
            }
        }
        fused.push(old[i].clone());
        i += 1;
    }
    *stmts = fused;
}

fn can_fuse(
    first: &SoaPlan,
    next: &SoaPlan,
    prev_writes: &BTreeSet<String>,
    first_pred: &Option<Expr>,
    next_pred: &Option<Expr>,
    p1: bool,
    p2: bool,
) -> bool {
    if p1 != p2 || first.table_var != next.table_var || first.table_struct != next.table_struct {
        return false;
    }
    if first.table_var.is_empty() {
        return false;
    }
    // Same predicate or both unpredicated: always safe to fuse when predicates aren't invalidated
    if first_pred.is_none() && next_pred.is_none() {
        return true;
    }
    if let Some(np) = next_pred {
        let mut pred_reads = BTreeSet::new();
        let mut pred_writes = BTreeSet::new();
        collect_cols_expr(np, "", &mut pred_reads, &mut pred_writes, false);
        // Conservative check: allow fusion if both have identical predicates OR if next's predicate
        // only reads columns NOT mutated by earlier fused stages.
        if first_pred.is_none() || expr_struct_eq(first_pred.as_ref().unwrap(), np) {
            return true;
        }
        let mut next_pred_cols = BTreeSet::new();
        collect_any_field_reads(np, &mut next_pred_cols);
        if next_pred_cols.is_disjoint(prev_writes) {
            return true;
        }
    }
    // Safe if second sweep is unpredicated and independent of mutated mask
    next_pred.is_none() && first_pred.is_some()
}

fn collect_any_field_reads(expr: &Expr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        ExprKind::FieldAccess { field, .. } => {
            out.insert(field.clone());
        }
        ExprKind::Binary { left, right, .. } => {
            collect_any_field_reads(left, out);
            collect_any_field_reads(right, out);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } => {
            collect_any_field_reads(e, out);
        }
        _ => {}
    }
}

fn expr_struct_eq(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
        (ExprKind::Float(x), ExprKind::Float(y)) => x.to_bits() == y.to_bits(),
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
        (ExprKind::Ident(x), ExprKind::Ident(y)) => x == y,
        (ExprKind::FieldAccess { object: o1, field: f1 }, ExprKind::FieldAccess { object: o2, field: f2 }) => {
            f1 == f2 && expr_struct_eq(o1, o2)
        }
        (
            ExprKind::Binary { op: op1, left: l1, right: r1 },
            ExprKind::Binary { op: op2, left: l2, right: r2 },
        ) => op1 == op2 && expr_struct_eq(l1, l2) && expr_struct_eq(r1, r2),
        (ExprKind::Unary { op: op1, expr: e1 }, ExprKind::Unary { op: op2, expr: e2 }) => {
            op1 == op2 && expr_struct_eq(e1, e2)
        }
        _ => false,
    }
}

fn plan_expr(expr: &mut Expr, env: &TypeEnv, loc: &str, report: &mut InspectReport) {
    match &mut expr.kind {
        ExprKind::SweepReduce { parallel, var, table_expr, predicate, op, body, plan } => {
            let table_struct = match &table_expr.ty {
                TypeExpr::Table(inner) => inner.display_name(),
                _ => String::new(),
            };
            let table_var = match &table_expr.kind {
                ExprKind::Ident(n) => n.clone(),
                _ => String::new(),
            };
            let mut reads = BTreeSet::new();
            let writes = BTreeSet::new();
            let mut simd_ok = true;
            let mut reason = "pure columnar reduction (ivdep + 64B aligned)".to_string();
            if let Some(p) = predicate {
                collect_cols_expr(p, var, &mut reads, &mut BTreeSet::new(), false);
                if !is_simd_pure_expr(p) {
                    simd_ok = false;
                    reason = "predicate contains non-SIMD expression".to_string();
                }
            }
            collect_cols_expr(body, var, &mut reads, &mut BTreeSet::new(), false);
            if !is_simd_pure_expr(body) {
                simd_ok = false;
                reason = "reduction body contains non-SIMD expression".to_string();
            }
            let p = build_plan(
                env,
                &table_struct,
                &table_var,
                *parallel,
                1,
                reads,
                writes,
                simd_ok,
                predicate.is_some() && simd_ok,
                reason,
            );
            report.sweeps.push(SweepReport {
                location: loc.to_string(),
                kind: format!("SweepReduce ({})", op.name()),
                plan: p.clone(),
            });
            *plan = Some(p);
        }
        ExprKind::Binary { left, right, .. } => {
            plan_expr(left, env, loc, report);
            plan_expr(right, env, loc, report);
        }
        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
            for a in args {
                plan_expr(a, env, loc, report);
            }
        }
        ExprKind::Block(stmts, tail) => {
            plan_block(stmts, env, loc, report);
            if let Some(t) = tail {
                plan_expr(t, env, loc, report);
            }
        }
        _ => {}
    }
}

fn compute_sweep_plan(sw: &SweepStmt, env: &TypeEnv) -> SoaPlan {
    let table_struct = match &sw.table_expr.ty {
        TypeExpr::Table(inner) => inner.display_name(),
        _ => String::new(),
    };
    let table_var = match &sw.table_expr.kind {
        ExprKind::Ident(n) => n.clone(),
        _ => String::new(),
    };
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    let mut simd_ok = true;
    let mut branchless = sw.predicate.is_some();
    let mut reason = "pure columnar arithmetic (ivdep + 64B aligned)".to_string();

    if let Some(pred) = &sw.predicate {
        collect_cols_expr(pred, &sw.var, &mut reads, &mut writes, false);
        if !is_simd_pure_expr(pred) {
            simd_ok = false;
            branchless = false;
            reason = "predicate contains non-SIMD expression".to_string();
        }
    }

    for stmt in &sw.body {
        collect_cols_stmt(stmt, &sw.var, &mut reads, &mut writes);
        if !is_simd_pure_stmt(stmt, &sw.var) {
            simd_ok = false;
            branchless = false;
            reason = "body contains branch/call/non-columnar statement".to_string();
        }
    }
    if !simd_ok {
        branchless = false;
    }

    build_plan(
        env,
        &table_struct,
        &table_var,
        sw.parallel,
        1,
        reads,
        writes,
        simd_ok,
        branchless,
        reason,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_plan(
    env: &TypeEnv,
    table_struct: &str,
    table_var: &str,
    parallel: bool,
    fused_count: usize,
    read_cols: BTreeSet<String>,
    write_cols: BTreeSet<String>,
    simd_vectorizable: bool,
    branchless_mask: bool,
    simd_reason: String,
) -> SoaPlan {
    let mut hot_cols = read_cols.clone();
    hot_cols.extend(write_cols.clone());

    let mut all_cols = Vec::new();
    let mut cold_cols = BTreeSet::new();
    let mut aos_row_bytes = 0usize;
    let mut hot_bytes_per_row = 0usize;

    if let Some(info) = env.structs.get(table_struct) {
        aos_row_bytes = info.row_bytes;
        for (fname, fty) in &info.fields {
            all_cols.push(fname.clone());
            if hot_cols.contains(fname) {
                hot_bytes_per_row += fty.byte_size();
            } else {
                cold_cols.insert(fname.clone());
            }
        }
    }

    let bandwidth_saved_pct = if aos_row_bytes > 0 {
        let saved = aos_row_bytes.saturating_sub(hot_bytes_per_row) as f64;
        (saved / aos_row_bytes as f64) * 100.0
    } else {
        0.0
    };

    SoaPlan {
        table_struct: table_struct.to_string(),
        table_var: table_var.to_string(),
        parallel,
        fused_count,
        all_cols,
        read_cols,
        write_cols,
        hot_cols,
        cold_cols,
        aos_row_bytes,
        hot_bytes_per_row,
        bandwidth_saved_pct,
        simd_vectorizable,
        branchless_mask,
        simd_reason,
    }
}

fn collect_cols_stmt(stmt: &Stmt, row_var: &str, reads: &mut BTreeSet<String>, writes: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Let { value, .. } => collect_cols_expr(value, row_var, reads, writes, false),
        Stmt::Assign { target, op, value, .. } => {
            if let ExprKind::FieldAccess { object, field } = &target.kind {
                if let ExprKind::Ident(n) = &object.kind {
                    if n == row_var {
                        writes.insert(field.clone());
                        if *op != AssignOp::Assign {
                            reads.insert(field.clone());
                        }
                    }
                }
            } else {
                collect_cols_expr(target, row_var, reads, writes, false);
            }
            collect_cols_expr(value, row_var, reads, writes, false);
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            collect_cols_expr(cond, row_var, reads, writes, false);
            for s in then_body {
                collect_cols_stmt(s, row_var, reads, writes);
            }
            if let Some(eb) = else_body {
                for s in eb {
                    collect_cols_stmt(s, row_var, reads, writes);
                }
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_cols_expr(cond, row_var, reads, writes, false);
            for s in body {
                collect_cols_stmt(s, row_var, reads, writes);
            }
        }
        Stmt::ForRange { start, end, body, .. } => {
            collect_cols_expr(start, row_var, reads, writes, false);
            collect_cols_expr(end, row_var, reads, writes, false);
            for s in body {
                collect_cols_stmt(s, row_var, reads, writes);
            }
        }
        Stmt::ExprStmt { expr, .. } | Stmt::Return { value: Some(expr), .. } => {
            collect_cols_expr(expr, row_var, reads, writes, false);
        }
        Stmt::Assert { cond, .. } => {
            collect_cols_expr(cond, row_var, reads, writes, false);
        }
        _ => {}
    }
}

fn collect_cols_expr(expr: &Expr, row_var: &str, reads: &mut BTreeSet<String>, _writes: &mut BTreeSet<String>, _is_write: bool) {
    match &expr.kind {
        ExprKind::FieldAccess { object, field } => {
            if let ExprKind::Ident(n) = &object.kind {
                if n == row_var {
                    reads.insert(field.clone());
                }
            }
        }
        ExprKind::Binary { left, right, .. } => {
            collect_cols_expr(left, row_var, reads, _writes, false);
            collect_cols_expr(right, row_var, reads, _writes, false);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) => {
            collect_cols_expr(e, row_var, reads, _writes, false);
        }
        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
            for a in args {
                collect_cols_expr(a, row_var, reads, _writes, false);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_cols_expr(scrutinee, row_var, reads, _writes, false);
            for arm in arms {
                collect_cols_expr(&arm.body, row_var, reads, _writes, false);
            }
        }
        ExprKind::InterpStr(parts) => {
            for p in parts {
                if let InterpExprPart::Expr(e) = p {
                    collect_cols_expr(e, row_var, reads, _writes, false);
                }
            }
        }
        _ => {}
    }
}

fn is_simd_pure_stmt(stmt: &Stmt, row_var: &str) -> bool {
    match stmt {
        Stmt::Assign { target, value, .. } => {
            let is_col_target = matches!(
                &target.kind,
                ExprKind::FieldAccess { object, .. }
                    if matches!(&object.kind, ExprKind::Ident(n) if n == row_var)
            );
            is_col_target && is_simd_pure_expr(value)
        }
        Stmt::Let { value, .. } => is_simd_pure_expr(value),
        _ => false,
    }
}

fn is_simd_pure_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Ident(_) => true,
        ExprKind::FieldAccess { object, .. } => matches!(&object.kind, ExprKind::Ident(_)),
        ExprKind::Binary { left, right, .. } => is_simd_pure_expr(left) && is_simd_pure_expr(right),
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } => is_simd_pure_expr(e),
        ExprKind::Call { callee, args, .. } => {
            if let ExprKind::Ident(name) = &callee.kind {
                matches!(
                    name.as_str(),
                    "abs_f64" | "sqrt" | "sin" | "cos" | "exp" | "log" | "log2" | "log10"
                    | "tanh" | "tan" | "pow" | "floor" | "ceil" | "min_f64" | "max_f64"
                    | "clamp_f64" | "to_f64" | "to_i64" | "to_u64"
                )
                    && args.iter().all(is_simd_pure_expr)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn rename_var_in_stmt(stmt: &mut Stmt, from: &str, to: &str) {
    match stmt {
        Stmt::Let { value, .. } => rename_var_in_expr(value, from, to),
        Stmt::Assign { target, value, .. } => {
            rename_var_in_expr(target, from, to);
            rename_var_in_expr(value, from, to);
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            rename_var_in_expr(cond, from, to);
            for s in then_body {
                rename_var_in_stmt(s, from, to);
            }
            if let Some(eb) = else_body {
                for s in eb {
                    rename_var_in_stmt(s, from, to);
                }
            }
        }
        Stmt::ExprStmt { expr, .. } => rename_var_in_expr(expr, from, to),
        _ => {}
    }
}

fn rename_var_in_expr(expr: &mut Expr, from: &str, to: &str) {
    match &mut expr.kind {
        ExprKind::Ident(n) if n == from => *n = to.to_string(),
        ExprKind::FieldAccess { object, .. } => rename_var_in_expr(object, from, to),
        ExprKind::Binary { left, right, .. } => {
            rename_var_in_expr(left, from, to);
            rename_var_in_expr(right, from, to);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } => {
            rename_var_in_expr(e, from, to);
        }
        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
            for a in args {
                rename_var_in_expr(a, from, to);
            }
        }
        _ => {}
    }
}
