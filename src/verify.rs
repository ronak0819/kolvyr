use crate::ast::*;
use crate::sema::TypeEnv;
use crate::smt::{self, CmpOp, Formula, Obligation, ProofStatus, Sort, Term, VcKind};
use crate::span::{Diagnostic, LineIndex, Severity, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::time::Instant;

#[derive(Debug, Clone)]
pub struct ObligationResult {
    pub obligation: Obligation,
    pub status: ProofStatus,
}

#[derive(Debug, Clone)]
pub struct FnVerifyReport {
    pub name: String,
    pub verified: bool,
    pub obligations: Vec<ObligationResult>,
}

#[derive(Debug, Clone)]
pub struct VerifyReport {
    pub functions: Vec<FnVerifyReport>,
    pub diagnostics: Vec<Diagnostic>,
    pub total: usize,
    pub proved: usize,
    pub disproved: usize,
    pub unknown: usize,
    pub z3_available: bool,
    pub elapsed_ms: f64,
}

pub fn verified_fn_set(report: &VerifyReport) -> BTreeSet<String> {
    report
        .functions
        .iter()
        .filter(|f| f.verified)
        .map(|f| f.name.clone())
        .collect()
}

#[derive(Debug, Clone, Copy, Default)]
pub struct VerifyOptions {
    pub strict: bool,
    pub fp_strict: bool,
}

pub fn verify_program(program: &Program, env: &TypeEnv, strict: bool) -> VerifyReport {
    verify_program_with_opts(program, env, VerifyOptions { strict, fp_strict: false })
}

pub fn verify_program_with_opts(program: &Program, env: &TypeEnv, opts: VerifyOptions) -> VerifyReport {
    let t0 = Instant::now();
    let z3_ok = smt::z3_available();

    // Collect function definitions for inter-procedural contract summaries
    let mut fn_defs: HashMap<String, &FnDef> = HashMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            fn_defs.insert(f.full_name(), f);
        }
    }

    let mut report = VerifyReport {
        functions: Vec::new(),
        diagnostics: Vec::new(),
        total: 0,
        proved: 0,
        disproved: 0,
        unknown: 0,
        z3_available: z3_ok,
        elapsed_ms: 0.0,
    };

    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let fn_rep = verify_fn(f, env, &fn_defs, opts, &mut report.diagnostics);
                for ob_res in &fn_rep.obligations {
                    report.total += 1;
                    match &ob_res.status {
                        ProofStatus::Proved { .. } => report.proved += 1,
                        ProofStatus::Disproved { .. } => report.disproved += 1,
                        ProofStatus::Unknown { .. } => report.unknown += 1,
                    }
                }
                report.functions.push(fn_rep);
            }
            Item::Layer(l) => {
                for m in &l.methods {
                    let fn_rep = verify_fn(m, env, &fn_defs, opts, &mut report.diagnostics);
                    for ob_res in &fn_rep.obligations {
                        report.total += 1;
                        match &ob_res.status {
                            ProofStatus::Proved { .. } => report.proved += 1,
                            ProofStatus::Disproved { .. } => report.disproved += 1,
                            ProofStatus::Unknown { .. } => report.unknown += 1,
                        }
                    }
                    report.functions.push(fn_rep);
                }
            }
            _ => {}
        }
    }

    report.elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    report
}

#[allow(dead_code)]
pub fn render_json(report: &VerifyReport, file: &str, source: &str, strict: bool) -> String {
    let idx = LineIndex::new(source);
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"file\": \"{}\",\n", json_esc(file)));
    out.push_str(&format!("  \"strict\": {},\n", strict));
    out.push_str(&format!("  \"z3_available\": {},\n", report.z3_available));
    out.push_str(&format!("  \"elapsed_ms\": {:.3},\n", report.elapsed_ms));
    out.push_str(&format!(
        "  \"summary\": {{ \"total\": {}, \"proved\": {}, \"disproved\": {}, \"unknown\": {} }},\n",
        report.total, report.proved, report.disproved, report.unknown
    ));
    out.push_str("  \"functions\": [\n");
    for (fi, fr) in report.functions.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"name\": \"{}\",\n", json_esc(&fr.name)));
        out.push_str(&format!("      \"verified\": {},\n", fr.verified));
        out.push_str("      \"obligations\": [\n");
        for (oi, obr) in fr.obligations.iter().enumerate() {
            let (line, col) = idx.line_col(obr.obligation.span.start);
            let (status_s, engine_s, cex_s) = match &obr.status {
                ProofStatus::Proved { engine } => ("proved", (*engine).to_string(), "null".to_string()),
                ProofStatus::Disproved { engine, counterexample } => {
                    let kvs: Vec<String> = counterexample
                        .iter()
                        .map(|(k, v)| format!("\"{}\": \"{}\"", json_esc(k), json_esc(v)))
                        .collect();
                    ("disproved", (*engine).to_string(), format!("{{ {} }}", kvs.join(", ")))
                }
                ProofStatus::Unknown { reason } => ("unknown", json_esc(reason), "null".to_string()),
            };
            let comma = if oi + 1 < fr.obligations.len() { "," } else { "" };
            out.push_str(&format!(
                "        {{ \"id\": \"{}\", \"kind\": \"{}\", \"code\": \"{}\", \"line\": {}, \"col\": {}, \"status\": \"{}\", \"engine\": \"{}\", \"description\": \"{}\", \"counterexample\": {} }}{}\n",
                json_esc(&obr.obligation.id),
                obr.obligation.kind.label(),
                obr.obligation.kind.code(),
                line,
                col,
                status_s,
                json_esc(&engine_s),
                json_esc(&obr.obligation.description),
                cex_s,
                comma
            ));
        }
        let fcomma = if fi + 1 < report.functions.len() { "," } else { "" };
        out.push_str(&format!("      ]\n    }}{}\n", fcomma));
    }
    out.push_str("  ]\n}\n");
    out
}

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

// ---------------------------------------------------------------------------
// VC Generation (Path-Sensitive Symbolic Execution / WP)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ForallFact {
    var: String,
    table_name: String,
    body_expr: Expr,
}

#[derive(Debug, Clone)]
struct SymState {
    /// Current symbolic value of each variable or field (`x`, `account.balance`, `len(v)`).
    env: BTreeMap<String, Term>,
    /// Snapshot at function entry for `old(...)` expressions.
    old_env: BTreeMap<String, Term>,
    /// Declared sorts of all symbolic variables created so far.
    decls: BTreeMap<String, Sort>,
    /// User-visible variables to display in counterexamples.
    display_vars: BTreeSet<String>,
    /// Active path assumptions (preconditions, branch conditions, invariants, axioms).
    assumptions: Vec<Formula>,
    /// Universal facts over tables/vecs (`forall p in tbl: pred`).
    foralls: Vec<ForallFact>,
    /// Tracks whether every row pushed into a fresh table satisfies predicates (none pushed yet = vacuously true).
    fresh_tables: BTreeSet<String>,
    /// Tables whose every push since creation/clear was a tracked StructInit literal.
    all_pushes_tracked: BTreeSet<String>,
    /// Symbolic field maps for every tracked row pushed into each table.
    pushed_rows: BTreeMap<String, Vec<BTreeMap<String, Term>>>,
    /// Variables with known integer bit-width for overflow checking.
    int_types: BTreeMap<String, TypeExpr>,
    /// Tracks known length symbol for container variables (`v` -> `len(v)`).
    container_types: BTreeMap<String, TypeExpr>,
    /// Whether this path has already returned/terminated.
    terminated: bool,
}

impl SymState {
    fn new() -> Self {
        Self {
            env: BTreeMap::new(),
            old_env: BTreeMap::new(),
            decls: BTreeMap::new(),
            display_vars: BTreeSet::new(),
            assumptions: Vec::new(),
            foralls: Vec::new(),
            fresh_tables: BTreeSet::new(),
            all_pushes_tracked: BTreeSet::new(),
            pushed_rows: BTreeMap::new(),
            int_types: BTreeMap::new(),
            container_types: BTreeMap::new(),
            terminated: false,
        }
    }

    fn declare(&mut self, name: &str, sort: Sort, display: bool) {
        self.decls.entry(name.to_string()).or_insert(sort);
        if display {
            self.display_vars.insert(name.to_string());
        }
    }

    fn get_or_init(&mut self, name: &str, sort: Sort, display: bool) -> Term {
        if let Some(t) = self.env.get(name) {
            return t.clone();
        }
        self.declare(name, sort, display);
        let t = Term::Var(name.to_string(), sort);
        self.env.insert(name.to_string(), t.clone());
        t
    }

    fn get_len(&mut self, container: &str) -> Term {
        let len_key = format!("len({})", container);
        if let Some(t) = self.env.get(&len_key) {
            return t.clone();
        }
        self.declare(&len_key, Sort::Int, true);
        let t = Term::Var(len_key.clone(), Sort::Int);
        self.env.insert(len_key, t.clone());
        self.assumptions.push(Formula::cmp(CmpOp::Ge, t.clone(), Term::IntConst(0)));
        t
    }

    fn set_len(&mut self, container: &str, val: Term) {
        let len_key = format!("len({})", container);
        self.declare(&len_key, Sort::Int, true);
        self.env.insert(len_key, val);
    }
}

struct VcGen<'a> {
    fn_name: String,
    fn_def: &'a FnDef,
    type_env: &'a TypeEnv,
    fn_defs: &'a HashMap<String, &'a FnDef>,
    obligations: Vec<Obligation>,
    counter: usize,
    active_sweep_var: Option<(String, String)>, // (row_var, table_name)
    in_ensures_old: bool,
    in_ensures_binder: Option<(String, Term)>,
    skip_overflow_checks: bool,
}

impl<'a> VcGen<'a> {
    fn fresh_sym(&mut self, st: &mut SymState, prefix: &str, sort: Sort, display: bool) -> Term {
        self.counter += 1;
        let name = format!("__{}_{}", prefix, self.counter);
        st.declare(&name, sort, display);
        Term::Var(name, sort)
    }

    fn push_ob(&mut self, st: &SymState, kind: VcKind, description: String, span: Span, goal: Formula) {
        self.counter += 1;
        let id = format!("{}_vc{}", self.fn_name, self.counter);
        self.obligations.push(Obligation {
            id,
            fn_name: self.fn_name.clone(),
            kind,
            description,
            span,
            assumptions: st.assumptions.clone(),
            goal,
            decls: st.decls.clone(),
            display_vars: st.display_vars.clone(),
        });
    }

    fn verify_body(&mut self) {
        let mut st = SymState::new();
        for p in &self.fn_def.params {
            let s = type_to_sort(&p.ty);
            if matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                st.container_types.insert(p.name.clone(), p.ty.clone());
                let _ = st.get_len(&p.name);
            } else if let TypeExpr::Named(sname) = &p.ty {
                if let Some(sinfo) = self.type_env.structs.get(sname) {
                    for (fname, fty) in &sinfo.fields {
                        if let Some(fs) = opt_sort(fty) {
                            let key = format!("{}.{}", p.name, fname);
                            let t = st.get_or_init(&key, fs, true);
                            st.old_env.insert(key.clone(), t.clone());
                            if is_unsigned(fty) {
                                st.assumptions.push(Formula::cmp(CmpOp::Ge, t, Term::IntConst(0)));
                            }
                            if fty.is_int() {
                                st.int_types.insert(key, fty.clone());
                            }
                        }
                    }
                }
            }
            if let Some(sort) = s {
                let t = st.get_or_init(&p.name, sort, true);
                st.old_env.insert(p.name.clone(), t.clone());
                if is_unsigned(&p.ty) {
                    st.assumptions.push(Formula::cmp(CmpOp::Ge, t, Term::IntConst(0)));
                }
                if p.ty.is_int() {
                    st.int_types.insert(p.name.clone(), p.ty.clone());
                }
            }
        }

        // Assume all `requires` clauses
        for req in &self.fn_def.requires {
            self.assume_expr(&mut st, req);
        }

        // Execute body symbolically
        self.exec_block(&mut st, &self.fn_def.body);

        // If void function falls through without explicit return, check ensures clauses
        if !st.terminated && self.fn_def.ret == TypeExpr::Void && !self.fn_def.ensures.is_empty() {
            self.check_ensures(&mut st, None, self.fn_def.span);
        }
    }

    fn assume_expr(&mut self, st: &mut SymState, expr: &Expr) {
        if let ExprKind::Forall { var, table, body } = &expr.kind {
            let tbl_name = expr_container_name(table).unwrap_or_default();
            if !tbl_name.is_empty() {
                st.foralls.push(ForallFact {
                    var: var.clone(),
                    table_name: tbl_name,
                    body_expr: (**body).clone(),
                });
            }
            return;
        }
        if let ExprKind::Binary { op: BinOp::And, left, right } = &expr.kind {
            self.assume_expr(st, left);
            self.assume_expr(st, right);
            return;
        }
        let saved_skip = self.skip_overflow_checks;
        self.skip_overflow_checks = true;
        if let Some(f) = self.eval_formula(st, expr, false) {
            st.assumptions.push(f);
        }
        self.skip_overflow_checks = saved_skip;
    }

    fn check_ensures(&mut self, st: &mut SymState, ret_val: Option<Term>, span: Span) {
        let clauses = self.fn_def.ensures.clone();
        for (binder, ens_expr) in clauses {
            let mut local_st = st.clone();
            if let (Some(rv), true) = (ret_val.clone(), binder != "_") {
                self.in_ensures_binder = Some((binder.clone(), rv.clone()));
                local_st.env.insert(binder.clone(), rv);
            } else {
                self.in_ensures_binder = None;
            }
            let saved_skip = self.skip_overflow_checks;
            self.skip_overflow_checks = true;
            let goal = self.eval_formula(&mut local_st, &ens_expr, false).unwrap_or(Formula::True);
            self.skip_overflow_checks = saved_skip;
            self.in_ensures_binder = None;
            let desc = format!(
                "ensures postcondition `{}` may be violated in `{}`",
                expr_to_pretty(&ens_expr),
                self.fn_name
            );
            self.push_ob(&local_st, VcKind::Postcondition, desc, span, goal);
        }
    }

    fn exec_block(&mut self, st: &mut SymState, stmts: &[Stmt]) {
        for s in stmts {
            if st.terminated {
                break;
            }
            self.exec_stmt(st, s);
        }
    }

    fn exec_stmt(&mut self, st: &mut SymState, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, resolved_ty, .. } => {
                let eff_ty = ty.as_ref().unwrap_or(resolved_ty);
                if matches!(eff_ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) || matches!(value.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                    let cty = if matches!(eff_ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                        eff_ty.clone()
                    } else {
                        value.ty.clone()
                    };
                    st.container_types.insert(name.clone(), cty);
                    // Track initial length from constructors
                    if let ExprKind::MethodCall { receiver, method, .. } = &value.kind {
                        if let ExprKind::Ident(rn) = &receiver.kind {
                            if (rn == "Vec" && method == "new") || (rn == "Table" && (method == "new" || method == "with_capacity")) {
                                st.set_len(name, Term::IntConst(0));
                                st.fresh_tables.insert(name.clone());
                                st.all_pushes_tracked.insert(name.clone());
                                st.pushed_rows.remove(name);
                                return;
                            }
                        }
                    }
                    if let ExprKind::Call { callee, args, .. } = &value.kind {
                        if let ExprKind::Ident(fn_n) = &callee.kind {
                            if (fn_n == "vec_zeros_f64" || fn_n == "vec_zeros_i64") && !args.is_empty() {
                                if let Some(nt) = self.eval_term(st, &args[0], true) {
                                    st.set_len(name, nt);
                                    return;
                                }
                            }
                        }
                    }
                    // If initialized from another container identifier
                    if let ExprKind::Ident(src) = &value.kind {
                        let sl = st.get_len(src);
                        st.set_len(name, sl);
                        return;
                    }
                }
                if let ExprKind::StructInit { fields, .. } = &value.kind {
                    for (fname, fexpr) in fields {
                        if let Some(ft) = self.eval_term(st, fexpr, true) {
                            let key = format!("{}.{}", name, fname);
                            let s = ft.sort();
                            st.declare(&key, s, true);
                            st.env.insert(key.clone(), ft);
                            if fexpr.ty.is_int() {
                                st.int_types.insert(key, fexpr.ty.clone());
                            }
                        }
                    }
                    return;
                }
                if eff_ty == &TypeExpr::Bool || value.ty == TypeExpr::Bool {
                    if let Some(f) = self.eval_formula(st, value, true) {
                        let sym = self.fresh_sym(st, name, Sort::Bool, true);
                        let sym_name = match &sym {
                            Term::Var(n, _) => n.clone(),
                            _ => unreachable!(),
                        };
                        st.env.insert(name.clone(), sym);
                        st.assumptions.push(Formula::Implies(Box::new(Formula::Var(sym_name.clone())), Box::new(f.clone())));
                        st.assumptions.push(Formula::Implies(Box::new(f), Box::new(Formula::Var(sym_name))));
                    }
                    return;
                }
                if let Some(val_t) = self.eval_term(st, value, true) {
                    st.env.insert(name.clone(), val_t);
                    st.display_vars.insert(name.clone());
                    if eff_ty.is_int() {
                        st.int_types.insert(name.clone(), eff_ty.clone());
                    }
                } else if let Some(s) = opt_sort(eff_ty) {
                    let sym = self.fresh_sym(st, name, s, true);
                    st.env.insert(name.clone(), sym);
                }
            }
            Stmt::Assign { target, op, value, span } => {
                if let Some(rhs_t) = self.eval_term(st, value, true) {
                    if let Some(key) = self.target_key(target) {
                        let new_t = match op {
                            AssignOp::Assign => rhs_t,
                            AssignOp::AddAssign => {
                                let cur = st.env.get(&key).cloned().unwrap_or_else(|| Term::Var(key.clone(), rhs_t.sort()));
                                if let Some(ity) = st.int_types.get(&key).cloned() {
                                    self.check_int_overflow(st, &BinOp::Add, &cur, &rhs_t, &ity, *span);
                                }
                                Term::Add(Box::new(cur), Box::new(rhs_t))
                            }
                            AssignOp::SubAssign => {
                                let cur = st.env.get(&key).cloned().unwrap_or_else(|| Term::Var(key.clone(), rhs_t.sort()));
                                if let Some(ity) = st.int_types.get(&key).cloned() {
                                    self.check_int_overflow(st, &BinOp::Sub, &cur, &rhs_t, &ity, *span);
                                }
                                Term::Sub(Box::new(cur), Box::new(rhs_t))
                            }
                            AssignOp::MulAssign => {
                                let cur = st.env.get(&key).cloned().unwrap_or_else(|| Term::Var(key.clone(), rhs_t.sort()));
                                if let Some(ity) = st.int_types.get(&key).cloned() {
                                    self.check_int_overflow(st, &BinOp::Mul, &cur, &rhs_t, &ity, *span);
                                }
                                Term::Mul(Box::new(cur), Box::new(rhs_t))
                            }
                            AssignOp::DivAssign => {
                                let cur = st.env.get(&key).cloned().unwrap_or_else(|| Term::Var(key.clone(), rhs_t.sort()));
                                let zero = if rhs_t.sort() == Sort::Real { Term::RealConst(0.0) } else { Term::IntConst(0) };
                                self.push_ob(
                                    st,
                                    VcKind::DivByZero,
                                    format!("possible division by zero in `{} /= {}`", key, expr_to_pretty(value)),
                                    *span,
                                    Formula::cmp(CmpOp::Ne, rhs_t.clone(), zero),
                                );
                                Term::Div(Box::new(cur), Box::new(rhs_t))
                            }
                        };
                        let s = new_t.sort();
                        st.declare(&key, s, true);
                        st.env.insert(key.clone(), new_t);
                        // Mutating a table row field invalidates unverified forall facts mentioning that field
                        if let ExprKind::FieldAccess { object, field } = &target.kind {
                            if let Some((ref rvar, ref tname)) = self.active_sweep_var {
                                if matches!(&object.kind, ExprKind::Ident(n) if n == rvar) {
                                    let tname = tname.clone();
                                    let field = field.clone();
                                    st.foralls.retain(|ff| !(ff.table_name == tname && expr_mentions_field(&ff.body_expr, &ff.var, &field)));
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Assert { cond, .. } => {
                if let Some(f) = self.eval_formula(st, cond, true) {
                    st.assumptions.push(f);
                }
            }
            Stmt::Return { value, span } => {
                let rv = value.as_ref().and_then(|e| self.eval_term(st, e, true));
                self.check_ensures(st, rv, *span);
                st.terminated = true;
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let cond_f = self.eval_formula(st, cond, true).unwrap_or(Formula::True);
                let mut then_st = st.clone();
                then_st.assumptions.push(cond_f.clone());
                self.exec_block(&mut then_st, then_body);

                let mut else_st = st.clone();
                else_st.assumptions.push(cond_f.clone().negate());
                if let Some(eb) = else_body {
                    self.exec_block(&mut else_st, eb);
                }

                if then_st.terminated && else_st.terminated {
                    st.terminated = true;
                } else if then_st.terminated {
                    *st = else_st;
                } else if else_st.terminated {
                    *st = then_st;
                } else {
                    // Merge modified variables with ITE
                    let mut all_keys: BTreeSet<String> = then_st.env.keys().cloned().collect();
                    all_keys.extend(else_st.env.keys().cloned());
                    st.decls.extend(then_st.decls);
                    st.decls.extend(else_st.decls);
                    st.display_vars.extend(then_st.display_vars);
                    st.display_vars.extend(else_st.display_vars);
                    for k in all_keys {
                        let tv = then_st.env.get(&k);
                        let ev = else_st.env.get(&k);
                        match (tv, ev) {
                            (Some(t), Some(e)) if t == e => {
                                st.env.insert(k, t.clone());
                            }
                            (Some(t), Some(e)) => {
                                st.env.insert(k, Term::Ite(Box::new(cond_f.clone()), Box::new(t.clone()), Box::new(e.clone())));
                            }
                            _ => {}
                        }
                    }
                }
            }
            Stmt::While { cond, invariants, body, span } => {
                self.verify_while(st, cond, invariants, body, *span);
            }
            Stmt::ForRange { var, start, end, inclusive, invariants, body, span } => {
                self.verify_for_range(st, var, start, end, *inclusive, invariants, body, *span);
            }
            Stmt::Sweep(sw) => {
                self.verify_sweep(st, &sw.var, &sw.table_expr, sw.predicate.as_ref(), &sw.invariants, &sw.body, sw.span);
            }
            Stmt::FusedSweep(fw) => {
                let tbl_expr = Expr::new(ExprKind::Ident(fw.table_var.clone()), fw.span);
                for stage in &fw.stages {
                    self.verify_sweep(st, &fw.var, &tbl_expr, stage.predicate.as_ref(), &fw.invariants, &stage.body, fw.span);
                }
            }
            Stmt::Provide { body, .. } => {
                self.exec_block(st, body);
            }
            Stmt::ExprStmt { expr, .. } => {
                let _ = self.eval_term(st, expr, true);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }

    fn verify_while(&mut self, st: &mut SymState, cond: &Expr, invariants: &[Expr], body: &[Stmt], span: Span) {
        // 1. Entry check for invariants
        for inv in invariants {
            let goal = self.eval_formula(st, inv, false).unwrap_or(Formula::True);
            self.push_ob(
                st,
                VcKind::LoopInvEntry,
                format!("loop invariant `{}` not established on entry", expr_to_pretty(inv)),
                inv.span,
                goal,
            );
        }

        // 2. Havoc modified variables
        let mut modified = BTreeSet::new();
        collect_modified_vars(body, &mut modified);

        let mut iter_st = st.clone();
        for m in &modified {
            if let Some(prev) = iter_st.env.get(m).cloned() {
                let s = prev.sort();
                let fresh = self.fresh_sym(&mut iter_st, &format!("loop_{}", m), s, true);
                iter_st.env.insert(m.clone(), fresh);
            }
        }
        // Assume invariants & guard
        for inv in invariants {
            if let Some(f) = self.eval_formula(&mut iter_st, inv, false) {
                iter_st.assumptions.push(f);
            }
        }
        if let Some(gf) = self.eval_formula(&mut iter_st, cond, true) {
            iter_st.assumptions.push(gf);
        }

        // Verify loop body safety
        let prev_row_counts: BTreeMap<String, usize> =
            iter_st.pushed_rows.iter().map(|(k, v)| (k.clone(), v.len())).collect();
        self.exec_block(&mut iter_st, body);

        // Propagate container freshness/push tracking back to outer state
        st.fresh_tables.retain(|t| iter_st.fresh_tables.contains(t));
        st.all_pushes_tracked.retain(|t| iter_st.all_pushes_tracked.contains(t));
        for (k, rows) in &iter_st.pushed_rows {
            let skip = prev_row_counts.get(k).copied().unwrap_or(0);
            if rows.len() > skip {
                st.pushed_rows.entry(k.clone()).or_default().extend(rows[skip..].iter().cloned());
            }
        }

        // 3. Preservation check for invariants
        if !iter_st.terminated {
            for inv in invariants {
                let goal = self.eval_formula(&mut iter_st, inv, false).unwrap_or(Formula::True);
                self.push_ob(
                    &iter_st,
                    VcKind::LoopInvPreserved,
                    format!("loop invariant `{}` not preserved by loop body", expr_to_pretty(inv)),
                    inv.span,
                    goal,
                );
            }
        }

        // 4. Post-loop state: havoc modified, assume invariants + negated guard
        for m in &modified {
            if let Some(prev) = st.env.get(m).cloned() {
                let s = prev.sort();
                let fresh = self.fresh_sym(st, &format!("post_{}", m), s, true);
                st.env.insert(m.clone(), fresh);
            }
        }
        for inv in invariants {
            if let Some(f) = self.eval_formula(st, inv, false) {
                st.assumptions.push(f);
            }
        }
        if let Some(gf) = self.eval_formula(st, cond, false) {
            st.assumptions.push(gf.negate());
        }
        let _ = span;
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_for_range(
        &mut self,
        st: &mut SymState,
        var: &str,
        start: &Expr,
        end: &Expr,
        inclusive: bool,
        invariants: &[Expr],
        body: &[Stmt],
        span: Span,
    ) {
        let start_t = self.eval_term(st, start, true).unwrap_or(Term::IntConst(0));
        let end_t = self.eval_term(st, end, true).unwrap_or(Term::IntConst(0));

        // 1. Entry check for invariants (with var = start)
        if !invariants.is_empty() {
            let mut entry_st = st.clone();
            entry_st.env.insert(var.to_string(), start_t.clone());
            for inv in invariants {
                let goal = self.eval_formula(&mut entry_st, inv, false).unwrap_or(Formula::True);
                self.push_ob(
                    &entry_st,
                    VcKind::LoopInvEntry,
                    format!("loop invariant `{}` not established on entry", expr_to_pretty(inv)),
                    inv.span,
                    goal,
                );
            }
        }

        // 2. Iteration check
        let mut modified = BTreeSet::new();
        collect_modified_vars(body, &mut modified);
        let mut iter_st = st.clone();
        for m in &modified {
            if let Some(prev) = iter_st.env.get(m).cloned() {
                let s = prev.sort();
                let fresh = self.fresh_sym(&mut iter_st, &format!("for_{}", m), s, true);
                iter_st.env.insert(m.clone(), fresh);
            }
        }
        let idx_sym = self.fresh_sym(&mut iter_st, var, Sort::Int, true);
        iter_st.env.insert(var.to_string(), idx_sym.clone());
        iter_st.assumptions.push(Formula::cmp(CmpOp::Ge, idx_sym.clone(), start_t.clone()));
        let upper_op = if inclusive { CmpOp::Le } else { CmpOp::Lt };
        iter_st.assumptions.push(Formula::cmp(upper_op, idx_sym.clone(), end_t.clone()));
        for inv in invariants {
            if let Some(f) = self.eval_formula(&mut iter_st, inv, false) {
                iter_st.assumptions.push(f);
            }
        }

        let prev_row_counts: BTreeMap<String, usize> =
            iter_st.pushed_rows.iter().map(|(k, v)| (k.clone(), v.len())).collect();
        self.exec_block(&mut iter_st, body);

        // Propagate container freshness/push tracking back to outer state
        st.fresh_tables.retain(|t| iter_st.fresh_tables.contains(t));
        st.all_pushes_tracked.retain(|t| iter_st.all_pushes_tracked.contains(t));
        for (k, rows) in &iter_st.pushed_rows {
            let skip = prev_row_counts.get(k).copied().unwrap_or(0);
            if rows.len() > skip {
                st.pushed_rows.entry(k.clone()).or_default().extend(rows[skip..].iter().cloned());
            }
        }

        // 3. Preservation check (after var = var + 1)
        if !iter_st.terminated && !invariants.is_empty() {
            iter_st.env.insert(var.to_string(), Term::Add(Box::new(idx_sym), Box::new(Term::IntConst(1))));
            for inv in invariants {
                let goal = self.eval_formula(&mut iter_st, inv, false).unwrap_or(Formula::True);
                self.push_ob(
                    &iter_st,
                    VcKind::LoopInvPreserved,
                    format!("loop invariant `{}` not preserved by loop body", expr_to_pretty(inv)),
                    inv.span,
                    goal,
                );
            }
        }

        // 4. Post-loop state
        for m in &modified {
            if let Some(prev) = st.env.get(m).cloned() {
                let s = prev.sort();
                let fresh = self.fresh_sym(st, &format!("post_{}", m), s, true);
                st.env.insert(m.clone(), fresh);
            }
        }
        let _ = span;
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_sweep(
        &mut self,
        st: &mut SymState,
        row_var: &str,
        table_expr: &Expr,
        predicate: Option<&Expr>,
        invariants: &[Expr],
        body: &[Stmt],
        span: Span,
    ) {
        let tbl_name = expr_container_name(table_expr).unwrap_or_default();
        let row_struct_name = match st.container_types.get(&tbl_name) {
            Some(TypeExpr::Table(inner)) => Some(inner.display_name()),
            _ => match &table_expr.ty {
                TypeExpr::Table(inner) => Some(inner.display_name()),
                _ => None,
            },
        };

        let mut iter_st = st.clone();
        // Introduce symbolic row fields `p.<field>`
        if let Some(sname) = &row_struct_name {
            if let Some(sinfo) = self.type_env.structs.get(sname) {
                for (fname, fty) in &sinfo.fields {
                    if let Some(fs) = opt_sort(fty) {
                        let key = format!("{}.{}", row_var, fname);
                        let t = iter_st.get_or_init(&key, fs, true);
                        if is_unsigned(fty) {
                            iter_st.assumptions.push(Formula::cmp(CmpOp::Ge, t, Term::IntConst(0)));
                        }
                    }
                }
            }
        }

        // Instantiate any matching `forall` facts on this table for `row_var`
        let matching: Vec<ForallFact> = iter_st
            .foralls
            .iter()
            .filter(|ff| ff.table_name == tbl_name)
            .cloned()
            .collect();
        for ff in matching {
            let mut renamed = ff.body_expr.clone();
            if ff.var != row_var {
                rename_expr_ident(&mut renamed, &ff.var, row_var);
            }
            if let Some(f) = self.eval_formula(&mut iter_st, &renamed, false) {
                iter_st.assumptions.push(f);
            }
        }

        // Entry check for sweep invariants
        for inv in invariants {
            let goal = self.eval_formula(&mut iter_st, inv, false).unwrap_or(Formula::True);
            self.push_ob(
                &iter_st,
                VcKind::LoopInvEntry,
                format!("sweep invariant `{}` not established on entry", expr_to_pretty(inv)),
                inv.span,
                goal,
            );
        }

        // Assume `where` predicate if present
        if let Some(pred) = predicate {
            if let Some(pf) = self.eval_formula(&mut iter_st, pred, true) {
                iter_st.assumptions.push(pf);
            }
        }

        let prev_sw = self.active_sweep_var.replace((row_var.to_string(), tbl_name.clone()));
        self.exec_block(&mut iter_st, body);
        self.active_sweep_var = prev_sw;

        // Preservation check for sweep invariants
        for inv in invariants {
            let goal = self.eval_formula(&mut iter_st, inv, false).unwrap_or(Formula::True);
            self.push_ob(
                &iter_st,
                VcKind::LoopInvPreserved,
                format!("sweep invariant `{}` not preserved by sweep body", expr_to_pretty(inv)),
                inv.span,
                goal,
            );
        }

        // Propagate mutated forall invalidation to outer state
        st.foralls = iter_st.foralls;
        let _ = span;
    }

    fn target_key(&self, expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Ident(n) => Some(n.clone()),
            ExprKind::FieldAccess { object, field } => {
                if let ExprKind::Ident(obj) = &object.kind {
                    Some(format!("{}.{}", obj, field))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn check_int_overflow(&mut self, st: &SymState, op: &BinOp, l: &Term, r: &Term, ty: &TypeExpr, span: Span) {
        if self.skip_overflow_checks {
            return;
        }
        let (min_b, max_b) = match ty {
            TypeExpr::I32 => (i32::MIN as i128, i32::MAX as i128),
            TypeExpr::U32 => (0i128, u32::MAX as i128),
            TypeExpr::I64 => (i64::MIN as i128, i64::MAX as i128),
            TypeExpr::U64 => (0i128, u64::MAX as i128),
            _ => return,
        };
        // Only check overflow when at least one operand is a concrete literal or provably bounded near the limit
        // to avoid noisy false positives on ordinary unconstrained arithmetic.
        let l_c = eval_const_int(l);
        let r_c = eval_const_int(r);
        let check_needed = match (l_c, r_c) {
            (Some(a), Some(b)) => {
                let res = match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    _ => Some(0),
                };
                res.map(|v| v < min_b || v > max_b).unwrap_or(true)
            }
            (Some(a), None) => a.abs() >= (max_b / 2),
            (None, Some(b)) => b.abs() >= (max_b / 2),
            (None, None) => false,
        };
        if !check_needed {
            return;
        }
        let res_t = match op {
            BinOp::Add => Term::Add(Box::new(l.clone()), Box::new(r.clone())),
            BinOp::Sub => Term::Sub(Box::new(l.clone()), Box::new(r.clone())),
            BinOp::Mul => Term::Mul(Box::new(l.clone()), Box::new(r.clone())),
            _ => return,
        };
        let goal = Formula::and(vec![
            Formula::cmp(CmpOp::Ge, res_t.clone(), Term::IntConst(min_b)),
            Formula::cmp(CmpOp::Le, res_t, Term::IntConst(max_b)),
        ]);
        self.push_ob(
            st,
            VcKind::IntOverflow,
            format!("possible `{}` integer overflow", ty.display_name()),
            span,
            goal,
        );
    }

    fn eval_formula(&mut self, st: &mut SymState, expr: &Expr, check_safety: bool) -> Option<Formula> {
        match &expr.kind {
            ExprKind::Bool(b) => Some(if *b { Formula::True } else { Formula::False }),
            ExprKind::Unary { op: UnaryOp::Not, expr: inner } => {
                self.eval_formula(st, inner, check_safety).map(|f| f.negate())
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                let l = self.eval_formula(st, left, check_safety)?;
                let r = self.eval_formula(st, right, check_safety)?;
                Some(Formula::and(vec![l, r]))
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                let l = self.eval_formula(st, left, check_safety)?;
                let r = self.eval_formula(st, right, check_safety)?;
                Some(Formula::or(vec![l, r]))
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
            {
                let lt = self.eval_term(st, left, check_safety)?;
                let rt = self.eval_term(st, right, check_safety)?;
                let cop = match op {
                    BinOp::Eq => CmpOp::Eq,
                    BinOp::Ne => CmpOp::Ne,
                    BinOp::Lt => CmpOp::Lt,
                    BinOp::Le => CmpOp::Le,
                    BinOp::Gt => CmpOp::Gt,
                    BinOp::Ge => CmpOp::Ge,
                    _ => unreachable!(),
                };
                Some(Formula::cmp(cop, lt, rt))
            }
            ExprKind::Ident(n) => {
                if let Some(Term::BoolConst(b)) = st.env.get(n) {
                    Some(if *b { Formula::True } else { Formula::False })
                } else if let Some(Term::Var(v, Sort::Bool)) = st.env.get(n) {
                    Some(Formula::Var(v.clone()))
                } else {
                    st.declare(n, Sort::Bool, true);
                    Some(Formula::Var(n.clone()))
                }
            }
            ExprKind::Forall { var, table, body } => {
                // Check if we know this forall holds statically (either assumed, table is fresh, or all pushed rows satisfy body)
                let tbl_name = expr_container_name(table).unwrap_or_default();
                if st.fresh_tables.contains(&tbl_name) {
                    return Some(Formula::True);
                }
                for ff in &st.foralls {
                    if ff.table_name == tbl_name && expr_equiv_alpha(&ff.body_expr, &ff.var, body, var) {
                        return Some(Formula::True);
                    }
                }
                if st.all_pushes_tracked.contains(&tbl_name) {
                    if let Some(rows) = st.pushed_rows.get(&tbl_name).cloned() {
                        if !rows.is_empty() {
                            let mut checks = Vec::with_capacity(rows.len());
                            for row in rows {
                                let mut row_st = st.clone();
                                for (fname, fterm) in row {
                                    let key = format!("{}.{}", var, fname);
                                    row_st.declare(&key, fterm.sort(), true);
                                    row_st.env.insert(key, fterm);
                                }
                                if let Some(f) = self.eval_formula(&mut row_st, body, false) {
                                    checks.push(f);
                                } else {
                                    checks.clear();
                                    break;
                                }
                            }
                            if !checks.is_empty() {
                                return Some(Formula::and(checks));
                            }
                        }
                    }
                }
                // Otherwise instantiate as a symbolic formula over a fresh element so SMT/prover can disprove with counterexample
                let row_struct_name = match st.container_types.get(&tbl_name) {
                    Some(TypeExpr::Table(inner)) => Some(inner.display_name()),
                    _ => match &table.ty {
                        TypeExpr::Table(inner) => Some(inner.display_name()),
                        _ => None,
                    },
                };
                if let Some(sname) = row_struct_name {
                    if let Some(sinfo) = self.type_env.structs.get(&sname) {
                        for (fname, fty) in &sinfo.fields {
                            if let Some(fs) = opt_sort(fty) {
                                let key = format!("{}.{}", var, fname);
                                let _ = st.get_or_init(&key, fs, true);
                            }
                        }
                    }
                }
                self.eval_formula(st, body, false)
            }
            ExprKind::Old(inner) => {
                let prev = self.in_ensures_old;
                self.in_ensures_old = true;
                let res = self.eval_formula(st, inner, false);
                self.in_ensures_old = prev;
                res
            }
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                if let Some(Term::Var(v, Sort::Bool)) = self.eval_term(st, expr, check_safety) {
                    Some(Formula::Var(v))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn eval_term(&mut self, st: &mut SymState, expr: &Expr, check_safety: bool) -> Option<Term> {
        match &expr.kind {
            ExprKind::Int(n) => Some(Term::IntConst(*n as i128)),
            ExprKind::Float(f) => Some(Term::RealConst(*f)),
            ExprKind::Bool(b) => Some(Term::BoolConst(*b)),
            ExprKind::Old(inner) => {
                let prev = self.in_ensures_old;
                self.in_ensures_old = true;
                let res = self.eval_term(st, inner, false);
                self.in_ensures_old = prev;
                res
            }
            ExprKind::Ident(n) => {
                if let Some((ref binder, ref val)) = self.in_ensures_binder {
                    if n == binder {
                        return Some(val.clone());
                    }
                }
                let src_map = if self.in_ensures_old { &st.old_env } else { &st.env };
                if let Some(t) = src_map.get(n) {
                    Some(t.clone())
                } else if let Some(s) = opt_sort(&expr.ty) {
                    let key = if self.in_ensures_old { format!("old({})", n) } else { n.clone() };
                    st.declare(&key, s, true);
                    Some(Term::Var(key, s))
                } else {
                    None
                }
            }
            ExprKind::FieldAccess { object, field } => {
                if matches!(object.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) && field == "len" {
                    if let Some(cn) = expr_container_name(object) {
                        return Some(st.get_len(&cn));
                    }
                }
                if let ExprKind::Ident(obj) = &object.kind {
                    let key = format!("{}.{}", obj, field);
                    let src_map = if self.in_ensures_old { &st.old_env } else { &st.env };
                    if let Some(t) = src_map.get(&key) {
                        return Some(t.clone());
                    }
                    if let Some(s) = opt_sort(&expr.ty) {
                        let dkey = if self.in_ensures_old { format!("old({})", key) } else { key };
                        st.declare(&dkey, s, true);
                        return Some(Term::Var(dkey, s));
                    }
                }
                if let ExprKind::Index { object: tbl_obj, index: idx_e } = &object.kind {
                    // Check bounds for `tbl[i].col`
                    if check_safety {
                        self.check_index_bounds(st, tbl_obj, idx_e, expr.span);
                    }
                    if let Some(s) = opt_sort(&expr.ty) {
                        return Some(self.fresh_sym(st, field, s, false));
                    }
                }
                None
            }
            ExprKind::Index { object, index } => {
                if check_safety {
                    self.check_index_bounds(st, object, index, expr.span);
                }
                let s = opt_sort(&expr.ty)?;
                Some(self.fresh_sym(st, "elem", s, false))
            }
            ExprKind::Unary { op: UnaryOp::Neg, expr: inner } => {
                let t = self.eval_term(st, inner, check_safety)?;
                Some(Term::Neg(Box::new(t)))
            }
            ExprKind::Cast { expr: inner, ty } => {
                let t = self.eval_term(st, inner, check_safety)?;
                if ty.is_float() && t.sort() == Sort::Int {
                    Some(Term::ToReal(Box::new(t)))
                } else if ty.is_int() && t.sort() == Sort::Real {
                    Some(Term::ToInt(Box::new(t)))
                } else {
                    Some(t)
                }
            }
            ExprKind::Binary { op, left, right } => {
                let lt = self.eval_term(st, left, check_safety)?;
                let rt = self.eval_term(st, right, check_safety)?;
                match op {
                    BinOp::Add => {
                        if check_safety && expr.ty.is_int() {
                            self.check_int_overflow(st, op, &lt, &rt, &expr.ty, expr.span);
                        }
                        Some(Term::Add(Box::new(lt), Box::new(rt)))
                    }
                    BinOp::Sub => {
                        if check_safety && expr.ty.is_int() {
                            self.check_int_overflow(st, op, &lt, &rt, &expr.ty, expr.span);
                        }
                        Some(Term::Sub(Box::new(lt), Box::new(rt)))
                    }
                    BinOp::Mul => {
                        if check_safety && expr.ty.is_int() {
                            self.check_int_overflow(st, op, &lt, &rt, &expr.ty, expr.span);
                        }
                        Some(Term::Mul(Box::new(lt), Box::new(rt)))
                    }
                    BinOp::Div | BinOp::Mod => {
                        if check_safety {
                            let zero = if rt.sort() == Sort::Real {
                                Term::RealConst(0.0)
                            } else {
                                Term::IntConst(0)
                            };
                            let desc = if *op == BinOp::Div {
                                format!("possible division by zero: `{}` may be 0", expr_to_pretty(right))
                            } else {
                                format!("possible modulo by zero: `{}` may be 0", expr_to_pretty(right))
                            };
                            self.push_ob(
                                st,
                                VcKind::DivByZero,
                                desc,
                                expr.span,
                                Formula::cmp(CmpOp::Ne, rt.clone(), zero),
                            );
                        }
                        if *op == BinOp::Div {
                            Some(Term::Div(Box::new(lt), Box::new(rt)))
                        } else {
                            Some(Term::Mod(Box::new(lt), Box::new(rt)))
                        }
                    }
                    _ => None,
                }
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    // Built-in math domain checks & pure math modeling
                    match fname.as_str() {
                        "sqrt" if !args.is_empty() => {
                            let arg_t = self.eval_term(st, &args[0], check_safety)?;
                            if check_safety {
                                self.push_ob(
                                    st,
                                    VcKind::MathDomain,
                                    format!("`sqrt({})` requires non-negative argument (may produce NaN)", expr_to_pretty(&args[0])),
                                    expr.span,
                                    Formula::cmp(CmpOp::Ge, arg_t.clone(), Term::RealConst(0.0)),
                                );
                            }
                            return Some(Term::App("sqrt".into(), vec![arg_t], Sort::Real));
                        }
                        "log" | "log2" | "log10" if !args.is_empty() => {
                            let arg_t = self.eval_term(st, &args[0], check_safety)?;
                            if check_safety {
                                self.push_ob(
                                    st,
                                    VcKind::MathDomain,
                                    format!("`{}({})` requires strictly positive argument (may produce NaN/-Inf)", fname, expr_to_pretty(&args[0])),
                                    expr.span,
                                    Formula::cmp(CmpOp::Gt, arg_t.clone(), Term::RealConst(0.0)),
                                );
                            }
                            return Some(Term::App(fname.clone(), vec![arg_t], Sort::Real));
                        }
                        "abs_f64" | "exp" | "sin" | "cos" | "tanh" | "tan" | "floor" | "ceil" if !args.is_empty() => {
                            let arg_t = self.eval_term(st, &args[0], check_safety)?;
                            return Some(Term::App(fname.clone(), vec![arg_t], Sort::Real));
                        }
                        "min_f64" | "max_f64" | "pow" if args.len() >= 2 => {
                            let a = self.eval_term(st, &args[0], check_safety)?;
                            let b = self.eval_term(st, &args[1], check_safety)?;
                            return Some(Term::App(fname.clone(), vec![a, b], Sort::Real));
                        }
                        "clamp_f64" if args.len() >= 3 => {
                            let x = self.eval_term(st, &args[0], check_safety)?;
                            let lo = self.eval_term(st, &args[1], check_safety)?;
                            let hi = self.eval_term(st, &args[2], check_safety)?;
                            return Some(Term::App("clamp_f64".into(), vec![x, lo, hi], Sort::Real));
                        }
                        "to_f64" if !args.is_empty() => {
                            let a = self.eval_term(st, &args[0], check_safety)?;
                            return Some(if a.sort() == Sort::Real { a } else { Term::ToReal(Box::new(a)) });
                        }
                        "to_i64" | "to_u64" if !args.is_empty() => {
                            let a = self.eval_term(st, &args[0], check_safety)?;
                            return Some(if a.sort() == Sort::Int { a } else { Term::ToInt(Box::new(a)) });
                        }
                        _ => {}
                    }

                    // Inter-procedural contract checking (`E0802`) & postcondition assumption
                    if let Some(callee_def) = self.fn_defs.get(fname).copied() {
                        return self.handle_fn_call(st, callee_def, args, check_safety, expr.span);
                    }
                }
                for a in args {
                    let _ = self.eval_term(st, a, check_safety);
                }
                opt_sort(&expr.ty).map(|s| self.fresh_sym(st, "call", s, false))
            }
            ExprKind::MethodCall { receiver, method, args, .. } => {
                if matches!(receiver.ty, TypeExpr::Vec(_) | TypeExpr::Table(_)) {
                    if let Some(cn) = expr_container_name(receiver) {
                        match method.as_str() {
                            "len" => return Some(st.get_len(&cn)),
                            "push" => {
                                let cur = st.get_len(&cn);
                                st.set_len(&cn, Term::Add(Box::new(cur), Box::new(Term::IntConst(1))));
                                st.fresh_tables.remove(&cn);
                                if let Some(ExprKind::StructInit { fields, .. }) = args.first().map(|a| &a.kind) {
                                    let mut row = BTreeMap::new();
                                    for (fname, fexpr) in fields {
                                        if let Some(ft) = self.eval_term(st, fexpr, check_safety) {
                                            row.insert(fname.clone(), ft);
                                        }
                                    }
                                    st.pushed_rows.entry(cn).or_default().push(row);
                                } else {
                                    st.all_pushes_tracked.remove(&cn);
                                }
                                return None;
                            }
                            "clear" => {
                                st.set_len(&cn, Term::IntConst(0));
                                st.fresh_tables.insert(cn.clone());
                                st.all_pushes_tracked.insert(cn.clone());
                                st.pushed_rows.remove(&cn);
                                return None;
                            }
                            "get" if !args.is_empty() => {
                                if check_safety {
                                    self.check_index_bounds(st, receiver, &args[0], expr.span);
                                }
                                return opt_sort(&expr.ty).map(|s| self.fresh_sym(st, "elem", s, false));
                            }
                            _ => {}
                        }
                    }
                }
                if let TypeExpr::Named(sname) = &receiver.ty {
                    let full = format!("{}.{}", sname, method);
                    if let Some(callee_def) = self.fn_defs.get(&full).copied() {
                        let mut all_args = Vec::with_capacity(args.len() + 1);
                        all_args.push((**receiver).clone());
                        all_args.extend(args.iter().cloned());
                        return self.handle_fn_call(st, callee_def, &all_args, check_safety, expr.span);
                    }
                }
                for a in args {
                    let _ = self.eval_term(st, a, check_safety);
                }
                opt_sort(&expr.ty).map(|s| self.fresh_sym(st, "mcall", s, false))
            }
            ExprKind::Match { scrutinee, arms } => {
                if arms.len() == 2 && matches!(arms[0].pattern, Pattern::Bool(true)) && matches!(arms[1].pattern, Pattern::Bool(false)) {
                    let cf = self.eval_formula(st, scrutinee, check_safety)?;
                    let mut then_st = st.clone();
                    then_st.assumptions.push(cf.clone());
                    let tv = self.eval_term(&mut then_st, &arms[0].body, check_safety)?;
                    let mut else_st = st.clone();
                    else_st.assumptions.push(cf.clone().negate());
                    let ev = self.eval_term(&mut else_st, &arms[1].body, check_safety)?;
                    return Some(Term::Ite(Box::new(cf), Box::new(tv), Box::new(ev)));
                }
                let _ = self.eval_term(st, scrutinee, check_safety);
                opt_sort(&expr.ty).map(|s| self.fresh_sym(st, "match", s, false))
            }
            ExprKind::MutArg(inner) => self.eval_term(st, inner, check_safety),
            ExprKind::SweepReduce { var, table_expr, predicate, body, .. } => {
                let tbl_name = expr_container_name(table_expr).unwrap_or_default();
                let mut iter_st = st.clone();
                let matching: Vec<ForallFact> = iter_st
                    .foralls
                    .iter()
                    .filter(|ff| ff.table_name == tbl_name)
                    .cloned()
                    .collect();
                for ff in matching {
                    let mut r = ff.body_expr.clone();
                    if ff.var != *var {
                        rename_expr_ident(&mut r, &ff.var, var);
                    }
                    if let Some(f) = self.eval_formula(&mut iter_st, &r, false) {
                        iter_st.assumptions.push(f);
                    }
                }
                if let Some(p) = predicate {
                    if let Some(pf) = self.eval_formula(&mut iter_st, p, true) {
                        iter_st.assumptions.push(pf);
                    }
                }
                let _ = self.eval_term(&mut iter_st, body, true);
                opt_sort(&expr.ty).map(|s| self.fresh_sym(st, "reduce", s, false))
            }
            _ => None,
        }
    }

    fn handle_fn_call(
        &mut self,
        st: &mut SymState,
        callee: &FnDef,
        args: &[Expr],
        check_safety: bool,
        span: Span,
    ) -> Option<Term> {
        let mut subst_terms: HashMap<String, Term> = HashMap::new();
        let mut subst_containers: HashMap<String, String> = HashMap::new();
        for (p, a) in callee.params.iter().zip(args.iter()) {
            let inner = match &a.kind {
                ExprKind::MutArg(e) => e.as_ref(),
                _ => a,
            };
            if let Some(cn) = expr_container_name(inner) {
                subst_containers.insert(p.name.clone(), cn);
            }
            if let Some(at) = self.eval_term(st, inner, check_safety) {
                subst_terms.insert(p.name.clone(), at);
            }
        }

        // Check every callee `requires` clause at the call site (`E0802`)
        if check_safety {
            for req in &callee.requires {
                let mut call_st = st.clone();
                let goal = self.eval_subst_formula(&mut call_st, req, &subst_terms, &subst_containers).unwrap_or(Formula::True);
                let desc = format!(
                    "call to `{}` may violate precondition `{}`",
                    callee.full_name(),
                    expr_to_pretty(req)
                );
                self.push_ob(&call_st, VcKind::Precondition, desc, span, goal);
            }
        }

        // Allocate fresh result symbol and assume callee `ensures`
        let ret_sym = opt_sort(&callee.ret).map(|s| self.fresh_sym(st, &callee.name, s, false));
        for (binder, ens) in &callee.ensures {
            let mut local_subst = subst_terms.clone();
            if let Some(rs) = &ret_sym {
                if binder != "_" {
                    local_subst.insert(binder.clone(), rs.clone());
                }
            }
            if let Some(ef) = self.eval_subst_formula(st, ens, &local_subst, &subst_containers) {
                st.assumptions.push(ef);
            }
        }
        ret_sym
    }

    fn eval_subst_formula(
        &mut self,
        st: &mut SymState,
        expr: &Expr,
        subst: &HashMap<String, Term>,
        subst_containers: &HashMap<String, String>,
    ) -> Option<Formula> {
        let mut cloned = expr.clone();
        for (from, to) in subst_containers {
            rename_expr_ident(&mut cloned, from, to);
        }
        self.eval_formula_with_subst(st, &cloned, subst)
    }

    fn eval_formula_with_subst(&mut self, st: &mut SymState, expr: &Expr, subst: &HashMap<String, Term>) -> Option<Formula> {
        match &expr.kind {
            ExprKind::Bool(b) => Some(if *b { Formula::True } else { Formula::False }),
            ExprKind::Unary { op: UnaryOp::Not, expr: inner } => {
                self.eval_formula_with_subst(st, inner, subst).map(|f| f.negate())
            }
            ExprKind::Binary { op: BinOp::And, left, right } => {
                Some(Formula::and(vec![
                    self.eval_formula_with_subst(st, left, subst)?,
                    self.eval_formula_with_subst(st, right, subst)?,
                ]))
            }
            ExprKind::Binary { op: BinOp::Or, left, right } => {
                Some(Formula::or(vec![
                    self.eval_formula_with_subst(st, left, subst)?,
                    self.eval_formula_with_subst(st, right, subst)?,
                ]))
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
            {
                let lt = self.eval_term_with_subst(st, left, subst)?;
                let rt = self.eval_term_with_subst(st, right, subst)?;
                let cop = match op {
                    BinOp::Eq => CmpOp::Eq,
                    BinOp::Ne => CmpOp::Ne,
                    BinOp::Lt => CmpOp::Lt,
                    BinOp::Le => CmpOp::Le,
                    BinOp::Gt => CmpOp::Gt,
                    BinOp::Ge => CmpOp::Ge,
                    _ => unreachable!(),
                };
                Some(Formula::cmp(cop, lt, rt))
            }
            ExprKind::Forall { .. } => self.eval_formula(st, expr, false),
            _ => None,
        }
    }

    fn eval_term_with_subst(&mut self, st: &mut SymState, expr: &Expr, subst: &HashMap<String, Term>) -> Option<Term> {
        match &expr.kind {
            ExprKind::Int(n) => Some(Term::IntConst(*n as i128)),
            ExprKind::Float(f) => Some(Term::RealConst(*f)),
            ExprKind::Bool(b) => Some(Term::BoolConst(*b)),
            ExprKind::Ident(n) => subst.get(n).cloned().or_else(|| self.eval_term(st, expr, false)),
            ExprKind::Unary { op: UnaryOp::Neg, expr: inner } => {
                Some(Term::Neg(Box::new(self.eval_term_with_subst(st, inner, subst)?)))
            }
            ExprKind::Cast { expr: inner, ty } => {
                let t = self.eval_term_with_subst(st, inner, subst)?;
                if ty.is_float() && t.sort() == Sort::Int {
                    Some(Term::ToReal(Box::new(t)))
                } else if ty.is_int() && t.sort() == Sort::Real {
                    Some(Term::ToInt(Box::new(t)))
                } else {
                    Some(t)
                }
            }
            ExprKind::Binary { op, left, right } => {
                let lt = self.eval_term_with_subst(st, left, subst)?;
                let rt = self.eval_term_with_subst(st, right, subst)?;
                match op {
                    BinOp::Add => Some(Term::Add(Box::new(lt), Box::new(rt))),
                    BinOp::Sub => Some(Term::Sub(Box::new(lt), Box::new(rt))),
                    BinOp::Mul => Some(Term::Mul(Box::new(lt), Box::new(rt))),
                    BinOp::Div => Some(Term::Div(Box::new(lt), Box::new(rt))),
                    BinOp::Mod => Some(Term::Mod(Box::new(lt), Box::new(rt))),
                    _ => None,
                }
            }
            _ => self.eval_term(st, expr, false),
        }
    }

    fn check_index_bounds(&mut self, st: &mut SymState, container: &Expr, idx_expr: &Expr, span: Span) {
        let Some(cname) = expr_container_name(container) else {
            return;
        };
        let Some(idx_t) = self.eval_term(st, idx_expr, true) else {
            return;
        };
        let len_t = st.get_len(&cname);
        let goal = Formula::and(vec![
            Formula::cmp(CmpOp::Ge, idx_t.clone(), Term::IntConst(0)),
            Formula::cmp(CmpOp::Lt, idx_t, len_t),
        ]);
        self.push_ob(
            st,
            VcKind::BoundsCheck,
            format!("possible out-of-bounds index `{}[{}]`", cname, expr_to_pretty(idx_expr)),
            span,
            goal,
        );
    }
}

fn type_to_sort(ty: &TypeExpr) -> Option<Sort> {
    opt_sort(ty)
}

fn opt_sort(ty: &TypeExpr) -> Option<Sort> {
    match ty {
        TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32 => Some(Sort::Int),
        TypeExpr::F64 | TypeExpr::F32 => Some(Sort::Real),
        TypeExpr::Bool => Some(Sort::Bool),
        _ => None,
    }
}

fn is_unsigned(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::U64 | TypeExpr::U32)
}

fn expr_container_name(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(n) => Some(n.clone()),
        ExprKind::MutArg(inner) => expr_container_name(inner),
        _ => None,
    }
}

fn expr_mentions_field(expr: &Expr, var: &str, field: &str) -> bool {
    match &expr.kind {
        ExprKind::FieldAccess { object, field: f } => {
            f == field && matches!(&object.kind, ExprKind::Ident(n) if n == var)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_field(left, var, field) || expr_mentions_field(right, var, field)
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::Old(e) => {
            expr_mentions_field(e, var, field)
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_mentions_field(a, var, field)),
        _ => false,
    }
}

fn expr_equiv_alpha(a: &Expr, va: &str, b: &Expr, vb: &str) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
        (ExprKind::Float(x), ExprKind::Float(y)) => (x - y).abs() < 1e-12,
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
        (ExprKind::Ident(x), ExprKind::Ident(y)) => (x == va && y == vb) || (x == y),
        (ExprKind::FieldAccess { object: o1, field: f1 }, ExprKind::FieldAccess { object: o2, field: f2 }) => {
            f1 == f2 && expr_equiv_alpha(o1, va, o2, vb)
        }
        (ExprKind::Binary { op: op1, left: l1, right: r1 }, ExprKind::Binary { op: op2, left: l2, right: r2 }) => {
            op1 == op2 && expr_equiv_alpha(l1, va, l2, vb) && expr_equiv_alpha(r1, va, r2, vb)
        }
        (ExprKind::Unary { op: op1, expr: e1 }, ExprKind::Unary { op: op2, expr: e2 }) => {
            op1 == op2 && expr_equiv_alpha(e1, va, e2, vb)
        }
        _ => false,
    }
}

fn rename_expr_ident(expr: &mut Expr, from: &str, to: &str) {
    match &mut expr.kind {
        ExprKind::Ident(n) if n == from => *n = to.to_string(),
        ExprKind::FieldAccess { object, .. } => rename_expr_ident(object, from, to),
        ExprKind::Index { object, index } => {
            rename_expr_ident(object, from, to);
            rename_expr_ident(index, from, to);
        }
        ExprKind::Binary { left, right, .. } => {
            rename_expr_ident(left, from, to);
            rename_expr_ident(right, from, to);
        }
        ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::Old(e) | ExprKind::MutArg(e) => {
            rename_expr_ident(e, from, to);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                rename_expr_ident(a, from, to);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            rename_expr_ident(receiver, from, to);
            for a in args {
                rename_expr_ident(a, from, to);
            }
        }
        ExprKind::Forall { var, table, body } => {
            rename_expr_ident(table, from, to);
            if var != from {
                rename_expr_ident(body, from, to);
            }
        }
        _ => {}
    }
}

fn collect_modified_vars(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Assign { target, .. } => {
                if let ExprKind::Ident(n) = &target.kind {
                    out.insert(n.clone());
                } else if let ExprKind::FieldAccess { object, field } = &target.kind {
                    if let ExprKind::Ident(o) = &object.kind {
                        out.insert(format!("{}.{}", o, field));
                    }
                }
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_modified_vars(then_body, out);
                if let Some(eb) = else_body {
                    collect_modified_vars(eb, out);
                }
            }
            Stmt::While { body, .. } | Stmt::ForRange { body, .. } | Stmt::Provide { body, .. } => {
                collect_modified_vars(body, out);
            }
            Stmt::Sweep(sw) => collect_modified_vars(&sw.body, out),
            _ => {}
        }
    }
}

fn eval_const_int(t: &Term) -> Option<i128> {
    match t {
        Term::IntConst(n) => Some(*n),
        Term::Neg(a) => eval_const_int(a).map(|x| -x),
        Term::Add(a, b) => Some(eval_const_int(a)?.checked_add(eval_const_int(b)?)?),
        Term::Sub(a, b) => Some(eval_const_int(a)?.checked_sub(eval_const_int(b)?)?),
        Term::Mul(a, b) => Some(eval_const_int(a)?.checked_mul(eval_const_int(b)?)?),
        _ => None,
    }
}

fn expr_to_pretty(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(f) => format!("{}", f),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Ident(n) => n.clone(),
        ExprKind::Old(inner) => format!("old({})", expr_to_pretty(inner)),
        ExprKind::FieldAccess { object, field } => format!("{}.{}", expr_to_pretty(object), field),
        ExprKind::Index { object, index } => format!("{}[{}]", expr_to_pretty(object), expr_to_pretty(index)),
        ExprKind::Unary { op: UnaryOp::Neg, expr: i } => format!("-{}", expr_to_pretty(i)),
        ExprKind::Unary { op: UnaryOp::Not, expr: i } => format!("!{}", expr_to_pretty(i)),
        ExprKind::Binary { op, left, right } => {
            let s = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
            };
            format!("{} {} {}", expr_to_pretty(left), s, expr_to_pretty(right))
        }
        ExprKind::Forall { var, table, body } => {
            format!("forall {} in {}: {}", var, expr_to_pretty(table), expr_to_pretty(body))
        }
        ExprKind::Call { callee, args, .. } => {
            let ps: Vec<String> = args.iter().map(expr_to_pretty).collect();
            format!("{}({})", expr_to_pretty(callee), ps.join(", "))
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let ps: Vec<String> = args.iter().map(expr_to_pretty).collect();
            format!("{}.{}({})", expr_to_pretty(receiver), method, ps.join(", "))
        }
        ExprKind::Cast { expr: i, ty } => format!("{} as {}", expr_to_pretty(i), ty.display_name()),
        _ => "<expr>".into(),
    }
}

// ---------------------------------------------------------------------------
// Dual-Engine Prover: Zero-Dependency Symbolic/Interval/DBM/FM + Z3 fallback
// ---------------------------------------------------------------------------

fn verify_fn(
    f: &FnDef,
    env: &TypeEnv,
    fn_defs: &HashMap<String, &FnDef>,
    opts: VerifyOptions,
    diags: &mut Vec<Diagnostic>,
) -> FnVerifyReport {
    let strict = opts.strict;
    let mut gen = VcGen {
        fn_name: f.full_name(),
        fn_def: f,
        type_env: env,
        fn_defs,
        obligations: Vec::new(),
        counter: 0,
        active_sweep_var: None,
        in_ensures_old: false,
        in_ensures_binder: None,
        skip_overflow_checks: false,
    };
    gen.verify_body();

    let mut results = Vec::with_capacity(gen.obligations.len());
    let mut all_proved = true;
    for ob in gen.obligations {
        let enriched = enrich_with_domain_axioms(&ob);
        let fp_status = if opts.fp_strict {
            smt::run_z3_fp(&ob)
        } else {
            None
        };
        let mut status = match fp_status {
            Some(st) => st,
            None => prove_obligation_symbolic(&ob),
        };
        if matches!(status, ProofStatus::Unknown { .. }) {
            if let Some(z3_st) = smt::run_z3(&enriched) {
                status = z3_st;
            }
        }
        match &status {
            ProofStatus::Proved { .. } => {}
            ProofStatus::Disproved { engine, counterexample } => {
                all_proved = false;
                let mut d = Diagnostic::error(
                    ob.kind.code(),
                    format!("{} [disproved by {}]", ob.description, engine),
                    ob.span,
                );
                if !counterexample.is_empty() {
                    let cex_str: Vec<String> = counterexample
                        .iter()
                        .map(|(k, v)| format!("{} = {}", k, v))
                        .collect();
                    d = d.with_note(format!("counterexample: {}", cex_str.join(", ")));
                }
                diags.push(d);
            }
            ProofStatus::Unknown { reason } => {
                all_proved = false;
                let sev = if strict { Severity::Error } else { Severity::Warning };
                let mut d = Diagnostic {
                    severity: sev,
                    code: ob.kind.code(),
                    message: format!("unproved obligation: {} ({})", ob.description, reason),
                    span: ob.span,
                    note: None,
                    secondary: None,
                };
                if !smt::z3_available() {
                    d.note = Some("install Z3 (`z3`) on PATH to discharge complex nonlinear obligations".into());
                }
                diags.push(d);
            }
        }
        results.push(ObligationResult { obligation: ob, status });
    }

    FnVerifyReport {
        name: f.full_name(),
        verified: all_proved,
        obligations: results,
    }
}

fn enrich_with_domain_axioms(ob: &Obligation) -> Obligation {
    let mut out = ob.clone();
    let mut scan = ob.assumptions.clone();
    scan.push(ob.goal.clone());
    let mut apps = Vec::new();
    for f in &scan {
        collect_apps_formula(f, &mut apps);
    }
    for app in apps {
        if let Term::App(name, args, _) = &app {
            match name.as_str() {
                "abs_f64" if args.len() == 1 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), Term::RealConst(0.0)));
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), args[0].clone()));
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), Term::Neg(Box::new(args[0].clone()))));
                }
                "exp" if args.len() == 1 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Gt, app.clone(), Term::RealConst(0.0)));
                    out.assumptions.push(Formula::Implies(
                        Box::new(Formula::cmp(CmpOp::Le, args[0].clone(), Term::RealConst(0.0))),
                        Box::new(Formula::cmp(CmpOp::Le, app.clone(), Term::RealConst(1.0))),
                    ));
                }
                "sqrt" if args.len() == 1 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), Term::RealConst(0.0)));
                }
                "min_f64" if args.len() == 2 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Le, app.clone(), args[0].clone()));
                    out.assumptions.push(Formula::cmp(CmpOp::Le, app.clone(), args[1].clone()));
                }
                "max_f64" if args.len() == 2 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), args[0].clone()));
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), args[1].clone()));
                }
                "clamp_f64" if args.len() == 3 => {
                    out.assumptions.push(Formula::cmp(CmpOp::Ge, app.clone(), args[1].clone()));
                    out.assumptions.push(Formula::cmp(CmpOp::Le, app.clone(), args[2].clone()));
                }
                _ => {}
            }
        }
    }
    let mut divs = Vec::new();
    for f in &scan {
        collect_int_divs_formula(f, &mut divs);
    }
    for (d_term, a, b) in divs {
        out.assumptions.push(Formula::Implies(
            Box::new(Formula::and(vec![
                Formula::cmp(CmpOp::Ge, a.clone(), Term::IntConst(0)),
                Formula::cmp(CmpOp::Gt, b.clone(), Term::IntConst(0)),
            ])),
            Box::new(Formula::and(vec![
                Formula::cmp(CmpOp::Ge, d_term.clone(), Term::IntConst(0)),
                Formula::cmp(CmpOp::Le, Term::Mul(Box::new(d_term), Box::new(b)), a),
            ])),
        ));
    }
    out
}

pub fn prove_obligation_symbolic(ob: &Obligation) -> ProofStatus {
    // 1. Enrich with math domain axioms and expand ITE terms into pure branches
    let enriched = enrich_with_domain_axioms(ob);
    let mut all_forms = enriched.assumptions;
    all_forms.push(enriched.goal.negate());

    let mut branches = vec![Vec::<Formula>::new()];
    for f in all_forms {
        let expanded = expand_ite_formula(&f);
        let mut next = Vec::new();
        for b in &branches {
            for clause in to_dnf(&expanded, 64) {
                let mut nb = b.clone();
                nb.extend(clause);
                next.push(nb);
                if next.len() >= 64 {
                    break;
                }
            }
            if next.len() >= 64 {
                break;
            }
        }
        branches = next;
    }

    let mut all_unsat = true;
    for branch in &branches {
        if branch_is_unsat(branch, &ob.decls) {
            continue;
        }
        all_unsat = false;
        // Try to find a CONCRETE, VERIFIED counterexample on this satisfiable branch
        if let Some(model) = find_verified_counterexample(ob, branch) {
            return ProofStatus::Disproved {
                engine: "symbolic",
                counterexample: model,
            };
        }
    }

    if all_unsat {
        ProofStatus::Proved { engine: "symbolic" }
    } else {
        ProofStatus::Unknown {
            reason: "outside linear/interval fragment".into(),
        }
    }
}

fn collect_apps_formula(f: &Formula, out: &mut Vec<Term>) {
    match f {
        Formula::Cmp(_, l, r) => {
            collect_apps_term(l, out);
            collect_apps_term(r, out);
        }
        Formula::Not(i) => collect_apps_formula(i, out),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_apps_formula(s, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_apps_formula(a, out);
            collect_apps_formula(b, out);
        }
        _ => {}
    }
}

fn collect_apps_term(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::App(_, args, _) => {
            if !out.contains(t) {
                out.push(t.clone());
            }
            for a in args {
                collect_apps_term(a, out);
            }
        }
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => collect_apps_term(a, out),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_apps_term(a, out);
            collect_apps_term(b, out);
        }
        Term::Ite(c, th, el) => {
            collect_apps_formula(c, out);
            collect_apps_term(th, out);
            collect_apps_term(el, out);
        }
        _ => {}
    }
}

fn collect_int_divs_formula(f: &Formula, out: &mut Vec<(Term, Term, Term)>) {
    match f {
        Formula::Cmp(_, l, r) => {
            collect_int_divs_term(l, out);
            collect_int_divs_term(r, out);
        }
        Formula::Not(i) => collect_int_divs_formula(i, out),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_int_divs_formula(s, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_int_divs_formula(a, out);
            collect_int_divs_formula(b, out);
        }
        _ => {}
    }
}

fn collect_int_divs_term(t: &Term, out: &mut Vec<(Term, Term, Term)>) {
    match t {
        Term::Div(a, b) if t.sort() == Sort::Int => {
            out.push((t.clone(), (**a).clone(), (**b).clone()));
            collect_int_divs_term(a, out);
            collect_int_divs_term(b, out);
        }
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => collect_int_divs_term(a, out),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_int_divs_term(a, out);
            collect_int_divs_term(b, out);
        }
        Term::Ite(c, th, el) => {
            collect_int_divs_formula(c, out);
            collect_int_divs_term(th, out);
            collect_int_divs_term(el, out);
        }
        _ => {}
    }
}

fn expand_ite_formula(f: &Formula) -> Formula {
    match f {
        Formula::Cmp(op, l, r) => {
            if let Some((c, t1, t2)) = find_ite(l) {
                let fl = replace_ite(l, &t1);
                let fr = replace_ite(l, &t2);
                return Formula::or(vec![
                    Formula::and(vec![expand_ite_formula(&c), expand_ite_formula(&Formula::cmp(*op, fl, (**r).clone()))]),
                    Formula::and(vec![expand_ite_formula(&c.negate()), expand_ite_formula(&Formula::cmp(*op, fr, (**r).clone()))]),
                ]);
            }
            if let Some((c, t1, t2)) = find_ite(r) {
                let fl = replace_ite(r, &t1);
                let fr = replace_ite(r, &t2);
                return Formula::or(vec![
                    Formula::and(vec![expand_ite_formula(&c), expand_ite_formula(&Formula::cmp(*op, (**l).clone(), fl))]),
                    Formula::and(vec![expand_ite_formula(&c.negate()), expand_ite_formula(&Formula::cmp(*op, (**l).clone(), fr))]),
                ]);
            }
            f.clone()
        }
        Formula::Not(i) => expand_ite_formula(i).negate(),
        Formula::And(fs) => Formula::and(fs.iter().map(expand_ite_formula).collect()),
        Formula::Or(fs) => Formula::or(fs.iter().map(expand_ite_formula).collect()),
        Formula::Implies(a, b) => Formula::or(vec![expand_ite_formula(a).negate(), expand_ite_formula(b)]),
        other => other.clone(),
    }
}

fn find_ite(t: &Term) -> Option<(Formula, Term, Term)> {
    match t {
        Term::Ite(c, th, el) => Some(((**c).clone(), (**th).clone(), (**el).clone())),
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => find_ite(a),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            find_ite(a).or_else(|| find_ite(b))
        }
        _ => None,
    }
}

fn replace_ite(t: &Term, chosen: &Term) -> Term {
    match t {
        Term::Ite(_, _, _) => chosen.clone(),
        Term::Neg(a) => Term::Neg(Box::new(replace_ite(a, chosen))),
        Term::ToReal(a) => Term::ToReal(Box::new(replace_ite(a, chosen))),
        Term::ToInt(a) => Term::ToInt(Box::new(replace_ite(a, chosen))),
        Term::Add(a, b) => Term::Add(Box::new(replace_ite(a, chosen)), Box::new(replace_ite(b, chosen))),
        Term::Sub(a, b) => Term::Sub(Box::new(replace_ite(a, chosen)), Box::new(replace_ite(b, chosen))),
        Term::Mul(a, b) => Term::Mul(Box::new(replace_ite(a, chosen)), Box::new(replace_ite(b, chosen))),
        Term::Div(a, b) => Term::Div(Box::new(replace_ite(a, chosen)), Box::new(replace_ite(b, chosen))),
        Term::Mod(a, b) => Term::Mod(Box::new(replace_ite(a, chosen)), Box::new(replace_ite(b, chosen))),
        other => other.clone(),
    }
}

fn to_nnf(f: &Formula, neg: bool) -> Formula {
    match f {
        Formula::True => if neg { Formula::False } else { Formula::True },
        Formula::False => if neg { Formula::True } else { Formula::False },
        Formula::Var(v) => if neg { Formula::Not(Box::new(Formula::Var(v.clone()))) } else { Formula::Var(v.clone()) },
        Formula::Cmp(op, l, r) => {
            if neg {
                Formula::Cmp(op.negate(), l.clone(), r.clone())
            } else {
                f.clone()
            }
        }
        Formula::Not(inner) => to_nnf(inner, !neg),
        Formula::And(fs) => {
            if neg {
                Formula::or(fs.iter().map(|x| to_nnf(x, true)).collect())
            } else {
                Formula::and(fs.iter().map(|x| to_nnf(x, false)).collect())
            }
        }
        Formula::Or(fs) => {
            if neg {
                Formula::and(fs.iter().map(|x| to_nnf(x, true)).collect())
            } else {
                Formula::or(fs.iter().map(|x| to_nnf(x, false)).collect())
            }
        }
        Formula::Implies(a, b) => {
            if neg {
                Formula::and(vec![to_nnf(a, false), to_nnf(b, true)])
            } else {
                Formula::or(vec![to_nnf(a, true), to_nnf(b, false)])
            }
        }
    }
}

fn to_dnf(f: &Formula, limit: usize) -> Vec<Vec<Formula>> {
    let nnf = to_nnf(f, false);
    dnf_rec(&nnf, limit)
}

fn dnf_rec(f: &Formula, limit: usize) -> Vec<Vec<Formula>> {
    match f {
        Formula::True => vec![vec![]],
        Formula::False => vec![],
        Formula::And(fs) => {
            let mut acc = vec![vec![]];
            for sub in fs {
                let s_dnf = dnf_rec(sub, limit);
                let mut next = Vec::new();
                for a in &acc {
                    for b in &s_dnf {
                        let mut m = a.clone();
                        m.extend(b.clone());
                        next.push(m);
                        if next.len() >= limit {
                            return next;
                        }
                    }
                }
                acc = next;
                if acc.is_empty() {
                    break;
                }
            }
            acc
        }
        Formula::Or(fs) => {
            let mut out = Vec::new();
            for sub in fs {
                out.extend(dnf_rec(sub, limit));
                if out.len() >= limit {
                    out.truncate(limit);
                    break;
                }
            }
            out
        }
        other => vec![vec![other.clone()]],
    }
}

/// Affine linear expression: `const_val + sum(coeffs[v] * v)`.
#[derive(Debug, Clone)]
struct Affine {
    c: f64,
    terms: BTreeMap<String, f64>,
}

impl Affine {
    fn from_term(t: &Term) -> Option<Self> {
        match t {
            Term::IntConst(n) => Some(Affine { c: *n as f64, terms: BTreeMap::new() }),
            Term::RealConst(f) => Some(Affine { c: *f, terms: BTreeMap::new() }),
            Term::Var(v, s) if *s != Sort::Bool => {
                let mut terms = BTreeMap::new();
                terms.insert(v.clone(), 1.0);
                Some(Affine { c: 0.0, terms })
            }
            Term::App(n, args, _) => {
                // Treat pure function applications as opaque linear atoms so axioms apply
                let key = format!("{}({})", n, args.iter().map(term_key).collect::<Vec<_>>().join(","));
                let mut terms = BTreeMap::new();
                terms.insert(key, 1.0);
                Some(Affine { c: 0.0, terms })
            }
            Term::Neg(a) => {
                let mut af = Affine::from_term(a)?;
                af.c = -af.c;
                for v in af.terms.values_mut() {
                    *v = -*v;
                }
                Some(af)
            }
            Term::ToReal(a) | Term::ToInt(a) => Affine::from_term(a),
            Term::Add(a, b) => {
                let mut x = Affine::from_term(a)?;
                let y = Affine::from_term(b)?;
                x.c += y.c;
                for (k, v) in y.terms {
                    *x.terms.entry(k).or_insert(0.0) += v;
                }
                x.cleanup();
                Some(x)
            }
            Term::Sub(a, b) => {
                let mut x = Affine::from_term(a)?;
                let y = Affine::from_term(b)?;
                x.c -= y.c;
                for (k, v) in y.terms {
                    *x.terms.entry(k).or_insert(0.0) -= v;
                }
                x.cleanup();
                Some(x)
            }
            Term::Mul(a, b) => {
                if let Some(af) = Affine::from_term(a) {
                    if let Some(bf) = Affine::from_term(b) {
                        if af.terms.is_empty() {
                            let mut r = bf;
                            r.c *= af.c;
                            for v in r.terms.values_mut() {
                                *v *= af.c;
                            }
                            r.cleanup();
                            return Some(r);
                        }
                        if bf.terms.is_empty() {
                            let mut r = af;
                            r.c *= bf.c;
                            for v in r.terms.values_mut() {
                                *v *= bf.c;
                            }
                            r.cleanup();
                            return Some(r);
                        }
                    }
                }
                None
            }
            Term::Div(a, b) => {
                if let (Some(af), Some(bf)) = (Affine::from_term(a), Affine::from_term(b)) {
                    if bf.terms.is_empty() && bf.c != 0.0 && a.sort() == Sort::Real {
                        let mut r = af;
                        r.c /= bf.c;
                        for v in r.terms.values_mut() {
                            *v /= bf.c;
                        }
                        r.cleanup();
                        return Some(r);
                    }
                }
                // Treat integer division as opaque atom so axioms apply
                if t.sort() == Sort::Int {
                    let key = format!("div({},{})", term_key(a), term_key(b));
                    let mut terms = BTreeMap::new();
                    terms.insert(key, 1.0);
                    return Some(Affine { c: 0.0, terms });
                }
                None
            }
            _ => None,
        }
    }

    fn cleanup(&mut self) {
        self.terms.retain(|_, v| v.abs() > 1e-12);
    }

    fn sub(&self, other: &Affine) -> Affine {
        let mut r = self.clone();
        r.c -= other.c;
        for (k, v) in &other.terms {
            *r.terms.entry(k.clone()).or_insert(0.0) -= v;
        }
        r.cleanup();
        r
    }

    fn negate(&self) -> Affine {
        let mut r = self.clone();
        r.c = -r.c;
        for v in r.terms.values_mut() {
            *v = -*v;
        }
        r
    }
}

fn term_key(t: &Term) -> String {
    match t {
        Term::IntConst(n) => n.to_string(),
        Term::RealConst(f) => format!("{}", f),
        Term::BoolConst(b) => b.to_string(),
        Term::Var(v, _) => v.clone(),
        Term::Neg(a) => format!("(-{})", term_key(a)),
        Term::Add(a, b) => format!("({}+{})", term_key(a), term_key(b)),
        Term::Sub(a, b) => format!("({}-{})", term_key(a), term_key(b)),
        Term::Mul(a, b) => format!("({}*{})", term_key(a), term_key(b)),
        Term::Div(a, b) => format!("({}/{})", term_key(a), term_key(b)),
        Term::Mod(a, b) => format!("({}%{})", term_key(a), term_key(b)),
        Term::ToReal(a) | Term::ToInt(a) => term_key(a),
        Term::App(n, args, _) => format!("{}({})", n, args.iter().map(term_key).collect::<Vec<_>>().join(",")),
        Term::Ite(_, _, _) => "ite".into(),
    }
}

/// Checks whether a conjunctive branch of formulas is UNSAT (contradictory).
fn branch_is_unsat(branch: &[Formula], decls: &BTreeMap<String, Sort>) -> bool {
    let mut bool_pos: BTreeSet<String> = BTreeSet::new();
    let mut bool_neg: BTreeSet<String> = BTreeSet::new();
    let mut le_constraints: Vec<(Affine, bool)> = Vec::new(); // (diff <= 0, strict)
    let mut ne_constraints: Vec<Affine> = Vec::new(); // diff != 0
    let mut nonlin_ineqs: Vec<(CmpOp, Term, Term)> = Vec::new();

    for f in branch {
        match f {
            Formula::False => return true,
            Formula::True => {}
            Formula::Var(v) => {
                if bool_neg.contains(v) {
                    return true;
                }
                bool_pos.insert(v.clone());
            }
            Formula::Not(inner) => {
                if let Formula::Var(v) = inner.as_ref() {
                    if bool_pos.contains(v) {
                        return true;
                    }
                    bool_neg.insert(v.clone());
                }
            }
            Formula::Cmp(op, l, r) => {
                if let (Some(al), Some(ar)) = (Affine::from_term(l), Affine::from_term(r)) {
                    let diff = al.sub(&ar);
                    if diff.terms.is_empty() {
                        let holds = match op {
                            CmpOp::Eq => diff.c.abs() < 1e-12,
                            CmpOp::Ne => diff.c.abs() >= 1e-12,
                            CmpOp::Lt => diff.c < -1e-12,
                            CmpOp::Le => diff.c <= 1e-12,
                            CmpOp::Gt => diff.c > 1e-12,
                            CmpOp::Ge => diff.c >= -1e-12,
                        };
                        if !holds {
                            return true;
                        }
                        continue;
                    }
                    match op {
                        CmpOp::Eq => {
                            le_constraints.push((diff.clone(), false));
                            le_constraints.push((diff.negate(), false));
                        }
                        CmpOp::Ne => {
                            ne_constraints.push(diff);
                        }
                        CmpOp::Lt => le_constraints.push((diff, true)),
                        CmpOp::Le => le_constraints.push((diff, false)),
                        CmpOp::Gt => le_constraints.push((diff.negate(), true)),
                        CmpOp::Ge => le_constraints.push((diff.negate(), false)),
                    }
                } else {
                    nonlin_ineqs.push((*op, (**l).clone(), (**r).clone()));
                }
            }
            _ => {}
        }
    }

    // 1. Tighten pure-integer strict inequalities: `expr < 0` => `expr <= -1` (when all coeffs & const are integers)
    for (af, strict) in le_constraints.iter_mut() {
        if *strict && is_all_int_affine(af, decls) {
            af.c += 1.0;
            *strict = false;
        }
    }

    // 2. Eliminate equalities to simplify constraints before DBM / FM
    let mut eq_subst: BTreeMap<String, Affine> = BTreeMap::new();
    for _pass in 0..8 {
        let mut found = None;
        for (i, (af1, s1)) in le_constraints.iter().enumerate() {
            if *s1 {
                continue;
            }
            let neg1 = af1.negate();
            if le_constraints.iter().enumerate().any(|(j, (af2, s2))| j != i && !*s2 && affine_eq(af2, &neg1)) {
                if let Some((v, &coeff)) = af1.terms.iter().find(|(k, c)| c.abs() > 1e-12 && !eq_subst.contains_key(*k)) {
                    let mut rhs = Affine { c: -af1.c / coeff, terms: BTreeMap::new() };
                    for (ok, &ov) in &af1.terms {
                        if ok != v {
                            rhs.terms.insert(ok.clone(), -ov / coeff);
                        }
                    }
                    rhs.cleanup();
                    found = Some((v.clone(), rhs));
                    break;
                }
            }
        }
        let Some((var, rhs)) = found else {
            break;
        };
        for (af, _) in le_constraints.iter_mut() {
            subst_affine(af, &var, &rhs);
        }
        for af in ne_constraints.iter_mut() {
            subst_affine(af, &var, &rhs);
        }
        eq_subst.insert(var, rhs);
    }

    // Check trivial contradictions after equality substitution
    for (af, strict) in &le_constraints {
        if af.terms.is_empty() {
            if (*strict && af.c >= -1e-12) || (!*strict && af.c > 1e-12) {
                return true;
            }
        }
    }
    for af in &ne_constraints {
        if af.terms.is_empty() && af.c.abs() < 1e-12 {
            return true;
        }
    }

    // 3. Difference-Bound Matrix (Floyd-Warshall transitive closure) + disequality check
    let mut intervals: BTreeMap<String, (f64, bool, f64, bool)> = BTreeMap::new(); // (lo, lo_strict, hi, hi_strict)
    if dbm_is_unsat(&le_constraints, &ne_constraints, decls, &mut intervals) {
        return true;
    }

    // 4. Fourier-Motzkin check for remaining multi-variable linear constraints
    if le_constraints.len() <= 24 && fm_is_unsat(&le_constraints) {
        return true;
    }

    // 5. Interval / sign reasoning for nonlinear constraints (e.g. x * x >= 0, a > 0 && b > 0 => a * b > 0)
    // Also substitute equality mappings into nonlinear constraints
    for (op, l, r) in &nonlin_ineqs {
        let li = term_interval(l, &intervals, &eq_subst);
        let ri = term_interval(r, &intervals, &eq_subst);
        if interval_cmp_unsat(*op, li, ri) {
            return true;
        }
        // Special identity: x * x >= 0 (contradicts x * x < 0), and x != 0 => x * x > 0 (contradicts x * x <= 0)
        if let Term::Mul(a, b) = l {
            if a == b {
                if *op == CmpOp::Lt && matches!(r, Term::RealConst(v) if *v == 0.0) {
                    return true;
                }
                if *op == CmpOp::Lt && matches!(r, Term::IntConst(0)) {
                    return true;
                }
                if *op == CmpOp::Le && matches!(r, Term::RealConst(v) if *v == 0.0) {
                    if let Term::Var(vn, _) = a.as_ref() {
                        let is_ne0 = ne_constraints.iter().any(|nf| nf.c.abs() < 1e-12 && nf.terms.len() == 1 && nf.terms.contains_key(vn));
                        if is_ne0 {
                            return true;
                        }
                    }
                }
            }
        }
    }

    false
}

fn is_all_int_affine(af: &Affine, decls: &BTreeMap<String, Sort>) -> bool {
    if (af.c - af.c.round()).abs() > 1e-12 {
        return false;
    }
    for (k, &v) in &af.terms {
        if (v - v.round()).abs() > 1e-12 {
            return false;
        }
        if let Some(s) = decls.get(k) {
            if *s != Sort::Int {
                return false;
            }
        } else if !k.starts_with("div(") {
            return false;
        }
    }
    true
}

fn affine_eq(a: &Affine, b: &Affine) -> bool {
    if (a.c - b.c).abs() > 1e-12 || a.terms.len() != b.terms.len() {
        return false;
    }
    for (k, &v) in &a.terms {
        match b.terms.get(k) {
            Some(&bv) if (v - bv).abs() <= 1e-12 => {}
            _ => return false,
        }
    }
    true
}

fn subst_affine(af: &mut Affine, var: &str, rhs: &Affine) {
    if let Some(coeff) = af.terms.remove(var) {
        af.c += coeff * rhs.c;
        for (k, &v) in &rhs.terms {
            *af.terms.entry(k.clone()).or_insert(0.0) += coeff * v;
        }
        af.cleanup();
    }
}

#[derive(Debug, Clone, Copy)]
struct Bound {
    val: f64,
    strict: bool,
}

impl Bound {
    fn inf() -> Self {
        Bound { val: f64::INFINITY, strict: false }
    }
    fn tighter(self, other: Bound) -> Bound {
        if other.val < self.val - 1e-12 {
            other
        } else if (other.val - self.val).abs() <= 1e-12 {
            Bound { val: self.val, strict: self.strict || other.strict }
        } else {
            self
        }
    }
    fn add(self, other: Bound) -> Bound {
        if self.val.is_infinite() || other.val.is_infinite() {
            Bound::inf()
        } else {
            Bound { val: self.val + other.val, strict: self.strict || other.strict }
        }
    }
}

fn dbm_is_unsat(
    les: &[(Affine, bool)],
    nes: &[Affine],
    decls: &BTreeMap<String, Sort>,
    out_intervals: &mut BTreeMap<String, (f64, bool, f64, bool)>,
) -> bool {
    let mut var_idx: BTreeMap<String, usize> = BTreeMap::new();
    var_idx.insert("__ZERO__".into(), 0);
    let mut vars = vec!["__ZERO__".to_string()];

    for (af, _) in les {
        if af.terms.len() <= 2 {
            for k in af.terms.keys() {
                if !var_idx.contains_key(k) {
                    var_idx.insert(k.clone(), vars.len());
                    vars.push(k.clone());
                }
            }
        }
    }
    let n = vars.len();
    if n > 80 {
        return false;
    }
    let mut d = vec![vec![Bound::inf(); n]; n];
    for i in 0..n {
        d[i][i] = Bound { val: 0.0, strict: false };
    }

    for (af, strict) in les {
        let mut s = *strict;
        let c = af.c;
        match af.terms.len() {
            1 => {
                let (k, &a) = af.terms.iter().next().unwrap();
                let i = var_idx[k];
                if a > 0.0 {
                    // a*x + c <= 0  =>  x - 0 <= -c/a
                    let mut bv = -c / a;
                    if decls.get(k) == Some(&Sort::Int) && s {
                        bv = (bv - 1e-9).floor();
                        s = false;
                    }
                    d[i][0] = d[i][0].tighter(Bound { val: bv, strict: s });
                } else {
                    // -|a|*x + c <= 0  =>  0 - x <= c/|a|
                    let mut bv = c / (-a);
                    if decls.get(k) == Some(&Sort::Int) && s {
                        bv = (bv - 1e-9).floor();
                        s = false;
                    }
                    d[0][i] = d[0][i].tighter(Bound { val: bv, strict: s });
                }
            }
            2 => {
                let mut it = af.terms.iter();
                let (k1, &a1) = it.next().unwrap();
                let (k2, &a2) = it.next().unwrap();
                if (a1 + a2).abs() < 1e-12 && a1.abs() > 1e-12 {
                    let (u, v, scale) = if a1 > 0.0 { (var_idx[k1], var_idx[k2], a1) } else { (var_idx[k2], var_idx[k1], a2) };
                    let bv = -c / scale;
                    d[u][v] = d[u][v].tighter(Bound { val: bv, strict: s });
                }
            }
            _ => {}
        }
    }

    // Floyd-Warshall closure
    for k in 0..n {
        for i in 0..n {
            if d[i][k].val.is_infinite() {
                continue;
            }
            for j in 0..n {
                if d[k][j].val.is_infinite() {
                    continue;
                }
                let cand = d[i][k].add(d[k][j]);
                d[i][j] = d[i][j].tighter(cand);
            }
            if d[i][i].val < -1e-12 || (d[i][i].val.abs() <= 1e-12 && d[i][i].strict) {
                return true;
            }
        }
    }

    // Check `ne_constraints` against implied equalities from DBM
    for nf in nes {
        if nf.terms.len() == 1 {
            let (k, &a) = nf.terms.iter().next().unwrap();
            if let Some(&i) = var_idx.get(k) {
                let target = -nf.c / a;
                let hi = d[i][0];
                let lo_neg = d[0][i];
                if !hi.val.is_infinite() && !lo_neg.val.is_infinite() {
                    let lo = -lo_neg.val;
                    if (hi.val - target).abs() < 1e-12 && (lo - target).abs() < 1e-12 {
                        return true;
                    }
                    // If `x != hi` and `hi` is non-strict, tighten to strict
                    if !hi.strict && (hi.val - target).abs() < 1e-12 && lo_neg.val + hi.val < 1e-12 {
                        return true;
                    }
                }
            }
        } else if nf.terms.len() == 2 {
            let mut it = nf.terms.iter();
            let (k1, &a1) = it.next().unwrap();
            let (k2, &a2) = it.next().unwrap();
            if (a1 + a2).abs() < 1e-12 && a1.abs() > 1e-12 {
                if let (Some(&u), Some(&v)) = (var_idx.get(k1), var_idx.get(k2)) {
                    let (u, v, scale) = if a1 > 0.0 { (u, v, a1) } else { (v, u, a2) };
                    let target = -nf.c / scale;
                    let hi = d[u][v];
                    let lo_neg = d[v][u];
                    if !hi.val.is_infinite() && !lo_neg.val.is_infinite() {
                        if (hi.val - target).abs() < 1e-12 && (-lo_neg.val - target).abs() < 1e-12 {
                            return true;
                        }
                    }
                }
            }
        }
    }

    for i in 1..n {
        let lo = if d[0][i].val.is_infinite() { f64::NEG_INFINITY } else { -d[0][i].val };
        let hi = d[i][0].val;
        out_intervals.insert(vars[i].clone(), (lo, d[0][i].strict, hi, d[i][0].strict));
    }
    false
}

fn fm_is_unsat(les: &[(Affine, bool)]) -> bool {
    let mut sys: Vec<(Affine, bool)> = les.to_vec();
    let mut vars: BTreeSet<String> = BTreeSet::new();
    for (af, _) in &sys {
        for k in af.terms.keys() {
            vars.insert(k.clone());
        }
    }
    for v in vars {
        let mut pos = Vec::new();
        let mut neg = Vec::new();
        let mut zero = Vec::new();
        for (af, strict) in sys.drain(..) {
            if let Some(&c) = af.terms.get(&v) {
                if c > 0.0 {
                    pos.push((af, strict, c));
                } else {
                    neg.push((af, strict, -c));
                }
            } else {
                zero.push((af, strict));
            }
        }
        sys = zero;
        if pos.is_empty() || neg.is_empty() {
            continue;
        }
        for (p, ps, pc) in &pos {
            for (n, ns, nc) in &neg {
                let mut combined = Affine {
                    c: p.c / pc + n.c / nc,
                    terms: BTreeMap::new(),
                };
                for (k, &val) in &p.terms {
                    if k != &v {
                        *combined.terms.entry(k.clone()).or_insert(0.0) += val / pc;
                    }
                }
                for (k, &val) in &n.terms {
                    if k != &v {
                        *combined.terms.entry(k.clone()).or_insert(0.0) += val / nc;
                    }
                }
                combined.cleanup();
                let strict = *ps || *ns;
                if combined.terms.is_empty() {
                    if (strict && combined.c >= -1e-12) || (!strict && combined.c > 1e-12) {
                        return true;
                    }
                } else {
                    sys.push((combined, strict));
                    if sys.len() > 96 {
                        return false;
                    }
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone, Copy)]
struct Interval {
    lo: f64,
    lo_strict: bool,
    hi: f64,
    hi_strict: bool,
}

impl Interval {
    fn top() -> Self {
        Interval { lo: f64::NEG_INFINITY, lo_strict: false, hi: f64::INFINITY, hi_strict: false }
    }
    fn point(v: f64) -> Self {
        Interval { lo: v, lo_strict: false, hi: v, hi_strict: false }
    }
}

fn term_interval(
    t: &Term,
    intervals: &BTreeMap<String, (f64, bool, f64, bool)>,
    eq_subst: &BTreeMap<String, Affine>,
) -> Interval {
    match t {
        Term::IntConst(n) => Interval::point(*n as f64),
        Term::RealConst(f) => Interval::point(*f),
        Term::Var(v, _) => {
            if let Some(&(lo, ls, hi, hs)) = intervals.get(v) {
                Interval { lo, lo_strict: ls, hi, hi_strict: hs }
            } else if let Some(af) = eq_subst.get(v) {
                affine_interval(af, intervals)
            } else {
                Interval::top()
            }
        }
        Term::Neg(a) => {
            let x = term_interval(a, intervals, eq_subst);
            Interval { lo: -x.hi, lo_strict: x.hi_strict, hi: -x.lo, hi_strict: x.lo_strict }
        }
        Term::ToReal(a) | Term::ToInt(a) => term_interval(a, intervals, eq_subst),
        Term::Add(a, b) => {
            let x = term_interval(a, intervals, eq_subst);
            let y = term_interval(b, intervals, eq_subst);
            Interval {
                lo: x.lo + y.lo,
                lo_strict: x.lo_strict || y.lo_strict,
                hi: x.hi + y.hi,
                hi_strict: x.hi_strict || y.hi_strict,
            }
        }
        Term::Sub(a, b) => {
            let x = term_interval(a, intervals, eq_subst);
            let y = term_interval(b, intervals, eq_subst);
            Interval {
                lo: x.lo - y.hi,
                lo_strict: x.lo_strict || y.hi_strict,
                hi: x.hi - y.lo,
                hi_strict: x.hi_strict || y.lo_strict,
            }
        }
        Term::Mul(a, b) => {
            if a == b {
                let x = term_interval(a, intervals, eq_subst);
                if x.lo > 0.0 || (x.lo == 0.0 && x.lo_strict) {
                    return Interval { lo: x.lo * x.lo, lo_strict: x.lo_strict, hi: x.hi * x.hi, hi_strict: x.hi_strict };
                }
                if x.hi < 0.0 || (x.hi == 0.0 && x.hi_strict) {
                    return Interval { lo: x.hi * x.hi, lo_strict: x.hi_strict, hi: x.lo * x.lo, hi_strict: x.lo_strict };
                }
                return Interval { lo: 0.0, lo_strict: false, hi: f64::INFINITY, hi_strict: false };
            }
            let x = term_interval(a, intervals, eq_subst);
            let y = term_interval(b, intervals, eq_subst);
            if x.lo >= 0.0 && y.lo >= 0.0 {
                return Interval {
                    lo: x.lo * y.lo,
                    lo_strict: x.lo_strict || y.lo_strict,
                    hi: if x.hi.is_infinite() || y.hi.is_infinite() { f64::INFINITY } else { x.hi * y.hi },
                    hi_strict: x.hi_strict || y.hi_strict,
                };
            }
            Interval::top()
        }
        Term::App(n, args, _) => match n.as_str() {
            "sqrt" => Interval { lo: 0.0, lo_strict: false, hi: f64::INFINITY, hi_strict: false },
            "exp" => Interval { lo: 0.0, lo_strict: true, hi: f64::INFINITY, hi_strict: false },
            "abs_f64" => Interval { lo: 0.0, lo_strict: false, hi: f64::INFINITY, hi_strict: false },
            "clamp_f64" if args.len() == 3 => {
                let lo = term_interval(&args[1], intervals, eq_subst);
                let hi = term_interval(&args[2], intervals, eq_subst);
                Interval { lo: lo.lo, lo_strict: lo.lo_strict, hi: hi.hi, hi_strict: hi.hi_strict }
            }
            _ => Interval::top(),
        },
        _ => Interval::top(),
    }
}

fn affine_interval(af: &Affine, intervals: &BTreeMap<String, (f64, bool, f64, bool)>) -> Interval {
    let mut res = Interval::point(af.c);
    for (k, &coeff) in &af.terms {
        let Some(&(lo, ls, hi, hs)) = intervals.get(k) else {
            return Interval::top();
        };
        if coeff > 0.0 {
            res.lo += coeff * lo;
            res.lo_strict |= ls;
            res.hi += coeff * hi;
            res.hi_strict |= hs;
        } else {
            res.lo += coeff * hi;
            res.lo_strict |= hs;
            res.hi += coeff * lo;
            res.hi_strict |= ls;
        }
    }
    res
}

fn interval_cmp_unsat(op: CmpOp, l: Interval, r: Interval) -> bool {
    match op {
        CmpOp::Ge => l.hi < r.lo || ((l.hi - r.lo).abs() < 1e-12 && (l.hi_strict || r.lo_strict)),
        CmpOp::Gt => l.hi < r.lo || (l.hi - r.lo).abs() < 1e-12,
        CmpOp::Le => l.lo > r.hi || ((l.lo - r.hi).abs() < 1e-12 && (l.lo_strict || r.hi_strict)),
        CmpOp::Lt => l.lo > r.hi || (l.lo - r.hi).abs() < 1e-12,
        CmpOp::Eq => interval_cmp_unsat(CmpOp::Le, l, r) || interval_cmp_unsat(CmpOp::Ge, l, r),
        CmpOp::Ne => l.lo == l.hi && r.lo == r.hi && (l.lo - r.lo).abs() < 1e-12,
    }
}

// ---------------------------------------------------------------------------
// Verified Counterexample Finder
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Val {
    Int(i128),
    Real(f64),
    Bool(bool),
}

impl Val {
    fn as_f64(&self) -> f64 {
        match self {
            Val::Int(n) => *n as f64,
            Val::Real(f) => *f,
            Val::Bool(b) => if *b { 1.0 } else { 0.0 },
        }
    }
    fn fmt_clean(&self) -> String {
        match self {
            Val::Int(n) => n.to_string(),
            Val::Real(f) => {
                if (f - f.round()).abs() < 1e-12 && f.abs() < 1e15 {
                    format!("{:.1}", f)
                } else {
                    format!("{}", f)
                }
            }
            Val::Bool(b) => b.to_string(),
        }
    }
}

fn find_verified_counterexample(ob: &Obligation, branch: &[Formula]) -> Option<BTreeMap<String, String>> {
    // Collect candidate values from constants in assumptions + negated goal
    let mut vars: Vec<(String, Sort)> = ob.decls.iter().map(|(k, v)| (k.clone(), *v)).collect();
    // Ensure any var referenced in the branch is included
    for f in ob.assumptions.iter().chain(std::iter::once(&ob.goal)) {
        collect_vars_formula(f, &mut vars);
    }
    if vars.len() > 10 {
        return None;
    }

    let mut consts: Vec<f64> = vec![0.0, 1.0, -1.0, 2.0, -2.0];
    for f in ob.assumptions.iter().chain(std::iter::once(&ob.goal)) {
        collect_consts_formula(f, &mut consts);
    }
    // Add neighbor values (±1) around each constant to catch off-by-one bugs instantly
    let base = consts.clone();
    for c in base {
        if c.abs() < 1e15 {
            consts.push(c + 1.0);
            consts.push(c - 1.0);
        } else if c > 0.0 {
            consts.push(c / 2.0);
        } else {
            consts.push(c / 2.0);
        }
    }
    consts.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    consts.dedup_by(|a, b| (*a - *b).abs() < 1e-12);

    // Derive tight per-var intervals from branch to prune search
    let mut cand_lists: Vec<Vec<Val>> = Vec::with_capacity(vars.len());
    for (_vname, sort) in &vars {
        match sort {
            Sort::Bool => cand_lists.push(vec![Val::Bool(false), Val::Bool(true)]),
            Sort::Int => {
                let mut vs = Vec::new();
                for &c in &consts {
                    if c.abs() <= (i128::MAX as f64) / 2.0 {
                        let iv = c.round() as i128;
                        if !vs.iter().any(|x| matches!(x, Val::Int(k) if *k == iv)) {
                            vs.push(Val::Int(iv));
                        }
                    }
                }
                // Cap per-var candidates for speed
                vs.sort_by_key(|v| match v {
                    Val::Int(n) => n.abs(),
                    _ => 0,
                });
                vs.truncate(10);
                // Make sure 0, -1, 1 stay if present, plus any exact literal from branch
                cand_lists.push(vs);
            }
            Sort::Real => {
                let mut vs = Vec::new();
                for &c in &consts {
                    if c.is_finite() {
                        if !vs.iter().any(|x| matches!(x, Val::Real(r) if (*r - c).abs() < 1e-12)) {
                            vs.push(Val::Real(c));
                        }
                    }
                }
                vs.sort_by(|a, b| a.as_f64().abs().partial_cmp(&b.as_f64().abs()).unwrap_or(std::cmp::Ordering::Equal));
                vs.truncate(8);
                cand_lists.push(vs);
            }
        }
    }
    let _ = branch;

    let mut env: BTreeMap<String, Val> = BTreeMap::new();
    let mut budget = 15_000usize;
    if search_model(0, &vars, &cand_lists, &mut env, ob, &mut budget) {
        let mut out = BTreeMap::new();
        for (k, v) in &env {
            if ob.display_vars.contains(k) {
                out.insert(k.clone(), v.fmt_clean());
            }
        }
        if out.is_empty() {
            for (k, v) in &env {
                out.insert(k.clone(), v.fmt_clean());
            }
        }
        Some(out)
    } else {
        None
    }
}

fn search_model(
    idx: usize,
    vars: &[(String, Sort)],
    cands: &[Vec<Val>],
    env: &mut BTreeMap<String, Val>,
    ob: &Obligation,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    if idx == vars.len() {
        *budget -= 1;
        // Verify ALL original assumptions hold and goal is FALSE
        for a in &ob.assumptions {
            if eval_formula_val(a, env) != Some(true) {
                return false;
            }
        }
        return eval_formula_val(&ob.goal, env) == Some(false);
    }
    let name = &vars[idx].0;
    for val in &cands[idx] {
        env.insert(name.clone(), val.clone());
        // Quick pruning: reject if any fully-bound assumption is already false
        let mut ok = true;
        for a in &ob.assumptions {
            if eval_formula_val(a, env) == Some(false) {
                ok = false;
                break;
            }
        }
        if ok && eval_formula_val(&ob.goal, env) == Some(true) {
            ok = false;
        }
        if ok && search_model(idx + 1, vars, cands, env, ob, budget) {
            return true;
        }
    }
    env.remove(name);
    false
}

fn eval_formula_val(f: &Formula, env: &BTreeMap<String, Val>) -> Option<bool> {
    match f {
        Formula::True => Some(true),
        Formula::False => Some(false),
        Formula::Var(v) => match env.get(v) {
            Some(Val::Bool(b)) => Some(*b),
            _ => None,
        },
        Formula::Not(i) => eval_formula_val(i, env).map(|b| !b),
        Formula::And(fs) => {
            let mut unknown = false;
            for s in fs {
                match eval_formula_val(s, env) {
                    Some(false) => return Some(false),
                    None => unknown = true,
                    Some(true) => {}
                }
            }
            if unknown { None } else { Some(true) }
        }
        Formula::Or(fs) => {
            let mut unknown = false;
            for s in fs {
                match eval_formula_val(s, env) {
                    Some(true) => return Some(true),
                    None => unknown = true,
                    Some(false) => {}
                }
            }
            if unknown { None } else { Some(false) }
        }
        Formula::Implies(a, b) => {
            match eval_formula_val(a, env) {
                Some(false) => Some(true),
                Some(true) => eval_formula_val(b, env),
                None => {
                    if eval_formula_val(b, env) == Some(true) {
                        Some(true)
                    } else {
                        None
                    }
                }
            }
        }
        Formula::Cmp(op, l, r) => {
            let lv = eval_term_val(l, env)?;
            let rv = eval_term_val(r, env)?;
            match (&lv, &rv) {
                (Val::Int(a), Val::Int(b)) => Some(match op {
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                    CmpOp::Lt => a < b,
                    CmpOp::Le => a <= b,
                    CmpOp::Gt => a > b,
                    CmpOp::Ge => a >= b,
                }),
                _ => {
                    let a = lv.as_f64();
                    let b = rv.as_f64();
                    Some(match op {
                        CmpOp::Eq => (a - b).abs() < 1e-12,
                        CmpOp::Ne => (a - b).abs() >= 1e-12,
                        CmpOp::Lt => a < b,
                        CmpOp::Le => a <= b,
                        CmpOp::Gt => a > b,
                        CmpOp::Ge => a >= b,
                    })
                }
            }
        }
    }
}

fn eval_term_val(t: &Term, env: &BTreeMap<String, Val>) -> Option<Val> {
    match t {
        Term::IntConst(n) => Some(Val::Int(*n)),
        Term::RealConst(f) => Some(Val::Real(*f)),
        Term::BoolConst(b) => Some(Val::Bool(*b)),
        Term::Var(v, _) => env.get(v).cloned(),
        Term::Neg(a) => match eval_term_val(a, env)? {
            Val::Int(n) => Some(Val::Int(-n)),
            Val::Real(f) => Some(Val::Real(-f)),
            _ => None,
        },
        Term::ToReal(a) => Some(Val::Real(eval_term_val(a, env)?.as_f64())),
        Term::ToInt(a) => Some(Val::Int(eval_term_val(a, env)?.as_f64() as i128)),
        Term::Add(a, b) => match (eval_term_val(a, env)?, eval_term_val(b, env)?) {
            (Val::Int(x), Val::Int(y)) => Some(Val::Int(x.checked_add(y)?)),
            (x, y) => Some(Val::Real(x.as_f64() + y.as_f64())),
        },
        Term::Sub(a, b) => match (eval_term_val(a, env)?, eval_term_val(b, env)?) {
            (Val::Int(x), Val::Int(y)) => Some(Val::Int(x.checked_sub(y)?)),
            (x, y) => Some(Val::Real(x.as_f64() - y.as_f64())),
        },
        Term::Mul(a, b) => match (eval_term_val(a, env)?, eval_term_val(b, env)?) {
            (Val::Int(x), Val::Int(y)) => Some(Val::Int(x.checked_mul(y)?)),
            (x, y) => Some(Val::Real(x.as_f64() * y.as_f64())),
        },
        Term::Div(a, b) => match (eval_term_val(a, env)?, eval_term_val(b, env)?) {
            (Val::Int(x), Val::Int(y)) => {
                if y == 0 {
                    None
                } else {
                    Some(Val::Int(x / y))
                }
            }
            (x, y) => {
                let d = y.as_f64();
                if d == 0.0 { None } else { Some(Val::Real(x.as_f64() / d)) }
            }
        },
        Term::Mod(a, b) => match (eval_term_val(a, env)?, eval_term_val(b, env)?) {
            (Val::Int(x), Val::Int(y)) => {
                if y == 0 { None } else { Some(Val::Int(x % y)) }
            }
            _ => None,
        },
        Term::App(n, args, _) => {
            let av: Option<Vec<f64>> = args.iter().map(|x| eval_term_val(x, env).map(|v| v.as_f64())).collect();
            let av = av?;
            match n.as_str() {
                "abs_f64" if av.len() == 1 => Some(Val::Real(av[0].abs())),
                "sqrt" if av.len() == 1 && av[0] >= 0.0 => Some(Val::Real(av[0].sqrt())),
                "exp" if av.len() == 1 => Some(Val::Real(av[0].exp())),
                "min_f64" if av.len() == 2 => Some(Val::Real(av[0].min(av[1]))),
                "max_f64" if av.len() == 2 => Some(Val::Real(av[0].max(av[1]))),
                "clamp_f64" if av.len() == 3 => Some(Val::Real(av[0].max(av[1]).min(av[2]))),
                "log" if av.len() == 1 && av[0] > 0.0 => Some(Val::Real(av[0].ln())),
                _ => None,
            }
        }
        Term::Ite(c, th, el) => {
            if eval_formula_val(c, env)? {
                eval_term_val(th, env)
            } else {
                eval_term_val(el, env)
            }
        }
    }
}

fn collect_vars_formula(f: &Formula, out: &mut Vec<(String, Sort)>) {
    match f {
        Formula::Var(v) => {
            if !out.iter().any(|(n, _)| n == v) {
                out.push((v.clone(), Sort::Bool));
            }
        }
        Formula::Cmp(_, l, r) => {
            collect_vars_term(l, out);
            collect_vars_term(r, out);
        }
        Formula::Not(i) => collect_vars_formula(i, out),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_vars_formula(s, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_vars_formula(a, out);
            collect_vars_formula(b, out);
        }
        _ => {}
    }
}

fn collect_vars_term(t: &Term, out: &mut Vec<(String, Sort)>) {
    match t {
        Term::Var(v, s) => {
            if !out.iter().any(|(n, _)| n == v) {
                out.push((v.clone(), *s));
            }
        }
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => collect_vars_term(a, out),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_vars_term(a, out);
            collect_vars_term(b, out);
        }
        Term::App(_, args, _) => {
            for a in args {
                collect_vars_term(a, out);
            }
        }
        Term::Ite(c, th, el) => {
            collect_vars_formula(c, out);
            collect_vars_term(th, out);
            collect_vars_term(el, out);
        }
        _ => {}
    }
}

fn collect_consts_formula(f: &Formula, out: &mut Vec<f64>) {
    match f {
        Formula::Cmp(_, l, r) => {
            collect_consts_term(l, out);
            collect_consts_term(r, out);
        }
        Formula::Not(i) => collect_consts_formula(i, out),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_consts_formula(s, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_consts_formula(a, out);
            collect_consts_formula(b, out);
        }
        _ => {}
    }
}

fn collect_consts_term(t: &Term, out: &mut Vec<f64>) {
    match t {
        Term::IntConst(n) => out.push(*n as f64),
        Term::RealConst(f) => out.push(*f),
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => collect_consts_term(a, out),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_consts_term(a, out);
            collect_consts_term(b, out);
        }
        Term::App(_, args, _) => {
            for a in args {
                collect_consts_term(a, out);
            }
        }
        Term::Ite(c, th, el) => {
            collect_consts_formula(c, out);
            collect_consts_term(th, out);
            collect_consts_term(el, out);
        }
        _ => {}
    }
}
