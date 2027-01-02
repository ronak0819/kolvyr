//! Upgrade 2: Plain-English Spec Synthesizer + 5-Line Proof Receipt & PR Badge.
//!
//! Zero external crate dependencies.

use crate::agent_json::json_esc;
use crate::ast::*;
use crate::cert;
use crate::codegen;
use crate::cuda_gen;
use crate::mcp::{self, JsonVal};
use crate::mono;
use crate::parser;
use crate::sema::{self, CapabilityPolicy, CapabilityReport, TypeEnv};
use crate::smt::ProofStatus;
use crate::soa_opt::{self, InspectReport};
use crate::verify::{self, VerifyReport};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// ---------------------------------------------------------------------------
// Public types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
pub struct SpecPolicyHints {
    pub require_pure: bool,
    pub deny_effects: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct FnSpecSuggestion {
    pub name: String,
    pub suggested_requires: Vec<String>,
    pub suggested_ensures: Vec<String>,
    /// `(for_loop_span_start, invariant_expr)`
    pub suggested_invariants: Vec<(usize, String)>,
    pub suggest_pure: bool,
    pub plain_english: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct SpecReport {
    pub file: String,
    pub functions: Vec<FnSpecSuggestion>,
    pub policy_hints: SpecPolicyHints,
    pub before_total: usize,
    pub before_proved: usize,
    pub before_disproved: usize,
    pub before_unknown: usize,
    pub after_total: usize,
    pub after_proved: usize,
    pub after_disproved: usize,
    pub after_unknown: usize,
    pub patched_source: String,
    pub verified_after_patch: bool,
}

#[derive(Debug, Clone)]
pub struct FnExplain {
    pub name: String,
    pub verified: bool,
    pub proved: usize,
    pub total: usize,
    pub plain_english: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ExplainReport {
    pub file: String,
    pub certified: bool,
    pub total: usize,
    pub proved: usize,
    pub disproved: usize,
    pub unknown: usize,
    pub symbolic_proved: usize,
    pub z3_proved: usize,
    pub elapsed_ms: f64,
    pub strict: bool,
    pub pure: bool,
    pub denied_effects: Vec<String>,
    pub needs: Vec<String>,
    pub soa_tables: usize,
    pub sweeps: usize,
    pub max_bw_saved_pct: f64,
    pub certificate_sha256: String,
    pub receipt_lines: [String; 5],
    pub functions: Vec<FnExplain>,
}

// ---------------------------------------------------------------------------
// Helpers: expression formatting & normalization
// ---------------------------------------------------------------------------

fn norm_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn fmt_float(f: f64) -> String {
    let s = format!("{}", f);
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{}.0", s)
    }
}

pub fn format_expr(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(f) => fmt_float(*f),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Char(c) => format!("'{}'", c),
        ExprKind::Str(s) => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
        ExprKind::Ident(n) => n.clone(),
        ExprKind::Unary { op: UnaryOp::Neg, expr } => format!("-{}", format_expr_atom(expr)),
        ExprKind::Unary { op: UnaryOp::Not, expr } => format!("!{}", format_expr_atom(expr)),
        ExprKind::Binary { op, left, right } => {
            let sym = match op {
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
            format!("{} {} {}", format_expr(left), sym, format_expr(right))
        }
        ExprKind::FieldAccess { object, field } => format!("{}.{}", format_expr(object), field),
        ExprKind::Index { object, index } => format!("{}[{}]", format_expr(object), format_expr(index)),
        ExprKind::Call { callee, args, .. } => {
            let a: Vec<String> = args.iter().map(format_expr).collect();
            format!("{}({})", format_expr(callee), a.join(", "))
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let a: Vec<String> = args.iter().map(format_expr).collect();
            format!("{}.{}({})", format_expr(receiver), method, a.join(", "))
        }
        ExprKind::Cast { expr, ty } => format!("({} as {})", format_expr(expr), ty.display_name()),
        ExprKind::Old(inner) => format!("old({})", format_expr(inner)),
        ExprKind::Forall { var, table, body } => {
            format!("forall {} in {}: {}", var, format_expr(table), format_expr(body))
        }
        ExprKind::MutArg(inner) => format!("mut {}", format_expr(inner)),
        ExprKind::Move(n) => format!("move {}", n),
        _ => "<expr>".into(),
    }
}

fn format_expr_atom(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Binary { .. } => format!("({})", format_expr(e)),
        _ => format_expr(e),
    }
}

fn push_unique(list: &mut Vec<String>, existing_norm: &mut BTreeSet<String>, clause: String) {
    let key = norm_ws(&clause);
    if !key.is_empty() && existing_norm.insert(key) {
        list.push(clause);
    }
}

// ---------------------------------------------------------------------------
// Plain-English rule parser
// ---------------------------------------------------------------------------

fn normalize_ops(s: &str) -> String {
    let mut out = Vec::new();
    for tok in s.split_whitespace() {
        match tok.to_lowercase().as_str() {
            "and" => out.push("&&".to_string()),
            "or" => out.push("||".to_string()),
            "not" => out.push("!".to_string()),
            _ => out.push(tok.to_string()),
        }
    }
    out.join(" ")
}

fn format_bound_for_ty(raw: &str, is_float: bool) -> String {
    let t = raw.trim().trim_end_matches(&[',', ';', '.', ']', ')'][..]);
    if is_float {
        if let Ok(v) = t.parse::<f64>() {
            return fmt_float(v);
        }
    }
    t.to_string()
}

fn contains_standalone_ident(s: &str, ident: &str) -> bool {
    let bytes = s.as_bytes();
    let ib = ident.as_bytes();
    if ib.is_empty() || bytes.len() < ib.len() {
        return false;
    }
    let mut i = 0;
    while i + ib.len() <= bytes.len() {
        if &bytes[i..i + ib.len()] == ib {
            let left_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let right_idx = i + ib.len();
            let right_ok = right_idx == bytes.len()
                || !(bytes[right_idx].is_ascii_alphanumeric() || bytes[right_idx] == b'_');
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Parses plain-English rules into `(requires, ensures, policy_hints)` for a function.
pub fn parse_english_rules(
    rules: &[String],
    f: &FnDef,
) -> (Vec<String>, Vec<String>, SpecPolicyHints) {
    let mut reqs = Vec::new();
    let mut enss = Vec::new();
    let mut hints = SpecPolicyHints::default();

    let pmap: BTreeMap<String, &Param> = f.params.iter().map(|p| (p.name.clone(), p)).collect();
    let table_params: Vec<&Param> = f
        .params
        .iter()
        .filter(|p| matches!(p.ty, TypeExpr::Table(_)))
        .collect();
    let ret_is_float = f.ret.is_float();

    for rule in rules {
        let trimmed = rule.trim();
        if trimmed.is_empty() {
            continue;
        }
        let low = trimmed.to_lowercase();

        // Capability policy phrases
        if low.contains("no network") || low.contains("deny net") || low == "offline" || low.contains("no http") {
            hints.deny_effects.insert("Net".into());
            continue;
        }
        if low.contains("no filesystem")
            || low.contains("no disk")
            || low.contains("no files")
            || low.contains("no file io")
            || low.contains("deny filesystem")
        {
            hints.deny_effects.insert("FileSystem".into());
            continue;
        }
        if low.contains("no process") || low.contains("no shell") || low.contains("deny process") {
            hints.deny_effects.insert("Process".into());
            continue;
        }
        if low == "pure" || low.contains("no side effects") || low.contains("must be pure") || low.contains("side-effect free") {
            hints.require_pure = true;
            continue;
        }

        // Return / output probability or interval rules
        if low.contains("probability") {
            if f.ret != TypeExpr::Void {
                enss.push(if ret_is_float {
                    "r => r >= 0.0 && r <= 1.0".into()
                } else {
                    "r => r >= 0 && r <= 1".into()
                });
            }
            continue;
        }
        if (low.starts_with("result") || low.starts_with("output") || low.starts_with("return"))
            && (low.contains("between") || low.contains(" in ["))
        {
            if let Some((a, b)) = extract_range_bounds(&low) {
                let lo = format_bound_for_ty(&a, ret_is_float);
                let hi = format_bound_for_ty(&b, ret_is_float);
                enss.push(format!("r => r >= {} && r <= {}", lo, hi));
                continue;
            }
        }
        if (low.contains("result") || low.contains("output") || low.contains("return"))
            && (low.contains("non-negative") || low.contains("nonnegative") || low.contains(">= 0") || low.contains("never negative"))
            || low.contains("no negative result")
            || low.contains("no negative output")
        {
            if f.ret != TypeExpr::Void {
                enss.push(if ret_is_float {
                    "r => r >= 0.0".into()
                } else {
                    "r => r >= 0".into()
                });
            }
            continue;
        }

        // Universal table rule: "all <v>.<fld> positive" / "every <v>.<fld> > 0"
        if low.starts_with("all ") || low.starts_with("every ") {
            let tokens: Vec<&str> = trimmed.split_whitespace().collect();
            if tokens.len() >= 3 {
                let target = tokens[1];
                if let Some((var, fld)) = target.split_once('.') {
                    let rest = tokens[2..].join(" ").to_lowercase();
                    let tbl_name = table_params.first().map(|p| p.name.as_str()).unwrap_or("tbl");
                    let cond = if rest.contains("positive") || rest.contains("> 0") {
                        format!("{}.{} > 0.0", var, fld)
                    } else if rest.contains("non-negative") || rest.contains(">= 0") {
                        format!("{}.{} >= 0.0", var, fld)
                    } else if rest.contains("non-zero") || rest.contains("nonzero") || rest.contains("!= 0") {
                        format!("{}.{} != 0.0", var, fld)
                    } else {
                        let rhs = normalize_ops(&tokens[2..].join(" "));
                        format!("{}.{} {}", var, fld, rhs)
                    };
                    reqs.push(format!("forall {} in {}: {}", var, tbl_name, cond));
                    continue;
                }
            }
        }

        // "no negative <param>"
        if let Some(rest) = low.strip_prefix("no negative ") {
            let cand = rest.trim().trim_end_matches('.');
            if let Some((pname, param)) = pmap.iter().find(|(k, _)| k.to_lowercase() == cand) {
                let zero = if param.ty.is_float() { "0.0" } else { "0" };
                reqs.push(format!("{} >= {}", pname, zero));
                continue;
            }
        }

        // Parameter rules: "<name> must be positive", "<name> non-zero", "<name> at least 1", "<name> at most 10"
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        if tokens.len() >= 2 {
            let first = tokens[0];
            if let Some((pname, param)) = pmap.iter().find(|(k, _)| k.to_lowercase() == first.to_lowercase()) {
                let is_fl = param.ty.is_float();
                let zero = if is_fl { "0.0" } else { "0" };
                let rest = tokens[1..].join(" ").to_lowercase();
                if rest.contains("positive") {
                    reqs.push(format!("{} > {}", pname, zero));
                    continue;
                }
                if rest.contains("non-negative") || rest.contains("nonnegative") || rest.contains("not negative") {
                    reqs.push(format!("{} >= {}", pname, zero));
                    continue;
                }
                if rest.contains("non-zero") || rest.contains("nonzero") || rest.contains("cannot be zero") || rest.contains("not zero") {
                    reqs.push(format!("{} != {}", pname, zero));
                    continue;
                }
                if let Some(pos) = rest.find("at least ") {
                    let val_raw = rest[pos + 9..].split_whitespace().next().unwrap_or("0");
                    reqs.push(format!("{} >= {}", pname, format_bound_for_ty(val_raw, is_fl)));
                    continue;
                }
                if let Some(pos) = rest.find("at most ") {
                    let val_raw = rest[pos + 8..].split_whitespace().next().unwrap_or("0");
                    reqs.push(format!("{} <= {}", pname, format_bound_for_ty(val_raw, is_fl)));
                    continue;
                }
                if let Some(pos) = rest.find("between ") {
                    if let Some((a, b)) = extract_range_bounds(&rest[pos..]) {
                        let lo = format_bound_for_ty(&a, is_fl);
                        let hi = format_bound_for_ty(&b, is_fl);
                        reqs.push(format!("{} >= {} && {} <= {}", pname, lo, pname, hi));
                        continue;
                    }
                }
            }
        }

        // Raw expression fallback
        let norm = normalize_ops(trimmed);
        if norm.contains("=>") {
            enss.push(norm);
        } else if norm.contains("old(") || contains_standalone_ident(&norm, "r") {
            if f.ret == TypeExpr::Void {
                enss.push(format!("_ => {}", norm));
            } else {
                enss.push(format!("r => {}", norm));
            }
        } else {
            reqs.push(norm);
        }
    }

    (reqs, enss, hints)
}

fn extract_range_bounds(low: &str) -> Option<(String, String)> {
    if let Some(idx) = low.find("between ") {
        let rest = &low[idx + 8..];
        let parts: Vec<&str> = rest.split(" and ").collect();
        if parts.len() == 2 {
            let a = parts[0].split_whitespace().next()?;
            let b = parts[1].split_whitespace().next()?;
            return Some((a.to_string(), b.to_string()));
        }
    }
    if let Some(open) = low.find('[') {
        if let Some(close) = low[open + 1..].find(']') {
            let inner = &low[open + 1..open + 1 + close];
            let (a, b) = inner.split_once(',')?;
            return Some((a.trim().to_string(), b.trim().to_string()));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Static spec synthesizer
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct ActiveSweep {
    var: String,
    table: String,
}

#[derive(Clone)]
struct ActiveLoop {
    var: String,
    start_str: String,
    end_str: String,
    start_param: Option<String>,
    end_param: Option<String>,
    span_start: usize,
}

struct SynthCtx<'a> {
    params: BTreeMap<String, &'a Param>,
    reqs: Vec<String>,
    req_set: BTreeSet<String>,
    enss: Vec<String>,
    ens_set: BTreeSet<String>,
    invs: Vec<(usize, String)>,
    inv_set: BTreeSet<(usize, String)>,
    sweeps: Vec<ActiveSweep>,
    loops: Vec<ActiveLoop>,
}

impl<'a> SynthCtx<'a> {
    fn add_req(&mut self, clause: String) {
        push_unique(&mut self.reqs, &mut self.req_set, clause);
    }
    fn add_ens(&mut self, clause: String) {
        push_unique(&mut self.enss, &mut self.ens_set, clause);
    }
    fn add_inv(&mut self, loop_start: usize, clause: String) {
        let key = (loop_start, norm_ws(&clause));
        if self.inv_set.insert(key) {
            self.invs.push((loop_start, clause));
        }
    }

    fn zero_lit(&self, param_name: &str) -> &'static str {
        match self.params.get(param_name) {
            Some(p) if p.ty.is_float() => "0.0",
            _ => "0",
        }
    }

    fn is_exp_call(e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Call { callee, .. } if matches!(&callee.kind, ExprKind::Ident(n) if n == "exp"))
    }

    fn active_sweep_field(&self, e: &Expr) -> Option<(String, String, String)> {
        if let ExprKind::FieldAccess { object, field } = &e.kind {
            if let ExprKind::Ident(v) = &object.kind {
                if let Some(sw) = self.sweeps.iter().rev().find(|s| s.var == *v) {
                    return Some((sw.var.clone(), sw.table.clone(), field.clone()));
                }
            }
        }
        None
    }

    fn scan_expr(&mut self, e: &Expr, is_return: bool) {
        match &e.kind {
            ExprKind::Binary { op: BinOp::Div | BinOp::Mod, left, right } => {
                // Softmax pattern: exp(a - b) / (c + d)
                if is_return {
                    if let ExprKind::Call { callee, args, .. } = &left.kind {
                        if matches!(&callee.kind, ExprKind::Ident(n) if n == "exp") && args.len() == 1 {
                            if let ExprKind::Binary { op: BinOp::Sub, left: a, right: b } = &args[0].kind {
                                if let (ExprKind::Ident(an), ExprKind::Ident(bn)) = (&a.kind, &b.kind) {
                                    if self.params.contains_key(an) && self.params.contains_key(bn) {
                                        self.add_req(format!("{} <= {}", an, bn));
                                    }
                                }
                            }
                            if let ExprKind::Binary { op: BinOp::Add, left: c, right: d } = &right.kind {
                                if let (ExprKind::Ident(cn), ExprKind::Ident(dn)) = (&c.kind, &d.kind) {
                                    if self.params.contains_key(cn) && self.params.contains_key(dn) {
                                        self.add_req(format!("{} >= 1.0", cn));
                                        self.add_req(format!("{} > 0.0", dn));
                                        self.add_ens("r => r >= 0.0 && r <= 1.0".into());
                                    }
                                }
                            }
                        }
                    }
                }

                // General denominator safety
                if let ExprKind::Ident(p) = &right.kind {
                    if self.params.contains_key(p) {
                        self.add_req(format!("{} != {}", p, self.zero_lit(p)));
                    }
                } else if let Some((sv, tbl, fld)) = self.active_sweep_field(right) {
                    let is_fl = right.ty.is_float() || matches!(left.ty, TypeExpr::F64 | TypeExpr::F32);
                    if is_fl {
                        self.add_req(format!("forall {} in {}: {}.{} > 0.0", sv, tbl, sv, fld));
                    } else {
                        self.add_req(format!("forall {} in {}: {}.{} != 0", sv, tbl, sv, fld));
                    }
                } else if let ExprKind::Binary { op: BinOp::Add, left: rl, right: rr } = &right.kind {
                    if let (ExprKind::Ident(an), ExprKind::Ident(bn)) = (&rl.kind, &rr.kind) {
                        if self.params.contains_key(an) && self.params.contains_key(bn) {
                            let is_fl = self.params[an].ty.is_float() || self.params[bn].ty.is_float();
                            if is_fl {
                                if Self::is_exp_call(left) {
                                    self.add_req(format!("{} >= 1.0", an));
                                } else {
                                    self.add_req(format!("{} >= 0.0", an));
                                }
                                self.add_req(format!("{} > 0.0", bn));
                            }
                        }
                    }
                }

                self.scan_expr(left, false);
                self.scan_expr(right, false);
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if fname == "sqrt" && args.len() == 1 {
                        if let ExprKind::Ident(p) = &args[0].kind {
                            if self.params.contains_key(p) {
                                self.add_req(format!("{} >= 0.0", p));
                            }
                        } else if let Some((sv, tbl, fld)) = self.active_sweep_field(&args[0]) {
                            self.add_req(format!("forall {} in {}: {}.{} >= 0.0", sv, tbl, sv, fld));
                        }
                        if is_return {
                            self.add_ens("r => r >= 0.0".into());
                        }
                    } else if fname == "log" && args.len() == 1 {
                        if let ExprKind::Ident(p) = &args[0].kind {
                            if self.params.contains_key(p) {
                                self.add_req(format!("{} > 0.0", p));
                            }
                        } else if let Some((sv, tbl, fld)) = self.active_sweep_field(&args[0]) {
                            self.add_req(format!("forall {} in {}: {}.{} > 0.0", sv, tbl, sv, fld));
                        }
                    } else if is_return && (fname == "abs_f64" || fname == "exp") {
                        self.add_ens("r => r >= 0.0".into());
                    } else if is_return && fname == "max_f64" && args.len() == 2 {
                        let is_zero = |x: &Expr| matches!(x.kind, ExprKind::Float(v) if v == 0.0);
                        if is_zero(&args[0]) || is_zero(&args[1]) {
                            self.add_ens("r => r >= 0.0".into());
                        }
                    } else if is_return && fname == "clamp_f64" && args.len() == 3 {
                        self.add_ens(format!(
                            "r => r >= {} && r <= {}",
                            format_expr(&args[1]),
                            format_expr(&args[2])
                        ));
                    }
                }
                for a in args {
                    self.scan_expr(a, false);
                }
            }
            ExprKind::Index { object, index } => {
                if let ExprKind::Ident(vec_name) = &object.kind {
                    if self.params.contains_key(vec_name) {
                        if let ExprKind::Ident(idx_name) = &index.kind {
                            if self.params.contains_key(idx_name) {
                                self.add_req(format!("{} >= 0", idx_name));
                                self.add_req(format!("{} < {}.len()", idx_name, vec_name));
                            } else if let Some(lp) = self.loops.iter().rev().find(|l| l.var == *idx_name).cloned() {
                                self.add_inv(lp.span_start, format!("{} >= {}", lp.var, lp.start_str));
                                self.add_inv(lp.span_start, format!("{} <= {}", lp.var, lp.end_str));
                                if let Some(sp) = &lp.start_param {
                                    self.add_req(format!("{} >= 0", sp));
                                }
                                if let Some(ep) = &lp.end_param {
                                    self.add_req(format!("{} >= 0", ep));
                                    self.add_req(format!("{} <= {}.len()", ep, vec_name));
                                }
                            }
                        }
                    }
                }
                self.scan_expr(object, false);
                self.scan_expr(index, false);
            }
            ExprKind::Binary { left, right, .. } => {
                self.scan_expr(left, false);
                self.scan_expr(right, false);
            }
            ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::Try(expr) | ExprKind::MutArg(expr) => {
                self.scan_expr(expr, false);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.scan_expr(receiver, false);
                for a in args {
                    self.scan_expr(a, false);
                }
            }
            ExprKind::FieldAccess { object, .. } => {
                self.scan_expr(object, false);
            }
            ExprKind::SweepReduce { var, table_expr, predicate, body, .. } => {
                let tbl = format_expr(table_expr);
                self.sweeps.push(ActiveSweep { var: var.clone(), table: tbl });
                if let Some(p) = predicate {
                    self.scan_expr(p, false);
                }
                self.scan_expr(body, false);
                self.sweeps.pop();
            }
            ExprKind::Block(stmts, tail) => {
                self.scan_stmts(stmts);
                if let Some(t) = tail {
                    self.scan_expr(t, is_return);
                }
            }
            _ => {}
        }
    }

    fn scan_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Let { value, .. } => self.scan_expr(value, false),
                Stmt::Assign { target, op, value, .. } => {
                    // Account/balance subtraction pattern: `s.field = s.field - amt` or `s.field -= amt`
                    if let ExprKind::FieldAccess { object, field } = &target.kind {
                        if let ExprKind::Ident(obj_name) = &object.kind {
                            let is_mut_param = self
                                .params
                                .get(obj_name)
                                .map(|p| p.mode == ParamMode::Mut)
                                .unwrap_or(false);
                            if is_mut_param {
                                let amt_param = match (op, &value.kind) {
                                    (AssignOp::SubAssign, ExprKind::Ident(a)) if self.params.contains_key(a) => {
                                        Some(a.clone())
                                    }
                                    (
                                        AssignOp::Assign,
                                        ExprKind::Binary { op: BinOp::Sub, left, right },
                                    ) => {
                                        let same_target = matches!(
                                            &left.kind,
                                            ExprKind::FieldAccess { object: lo, field: lf }
                                            if matches!(&lo.kind, ExprKind::Ident(n) if n == obj_name) && lf == field
                                        );
                                        if same_target {
                                            if let ExprKind::Ident(a) = &right.kind {
                                                if self.params.contains_key(a) {
                                                    Some(a.clone())
                                                } else {
                                                    None
                                                }
                                            } else {
                                                None
                                            }
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(amt) = amt_param {
                                    let zero = self.zero_lit(&amt);
                                    self.add_req(format!("{} >= {}", amt, zero));
                                    self.add_req(format!("{}.{} >= {}", obj_name, field, amt));
                                    self.add_ens(format!(
                                        "_ => {}.{} == old({}.{}) - {}",
                                        obj_name, field, obj_name, field, amt
                                    ));
                                    self.add_ens(format!("_ => {}.{} >= {}", obj_name, field, zero));
                                }
                            }
                        }
                    }
                    self.scan_expr(target, false);
                    self.scan_expr(value, false);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.scan_expr(cond, false);
                    self.scan_stmts(then_body);
                    if let Some(eb) = else_body {
                        self.scan_stmts(eb);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr(cond, false);
                    self.scan_stmts(body);
                }
                Stmt::ForRange { var, start, end, body, span, .. } => {
                    let start_str = format_expr(start);
                    let end_str = format_expr(end);
                    let start_param = match &start.kind {
                        ExprKind::Ident(n) if self.params.contains_key(n) => Some(n.clone()),
                        _ => None,
                    };
                    let end_param = match &end.kind {
                        ExprKind::Ident(n) if self.params.contains_key(n) => Some(n.clone()),
                        _ => None,
                    };
                    self.loops.push(ActiveLoop {
                        var: var.clone(),
                        start_str,
                        end_str,
                        start_param,
                        end_param,
                        span_start: span.start,
                    });
                    self.scan_stmts(body);
                    self.loops.pop();
                }
                Stmt::Sweep(sw) => {
                    let tbl = format_expr(&sw.table_expr);
                    self.sweeps.push(ActiveSweep { var: sw.var.clone(), table: tbl });
                    if let Some(p) = &sw.predicate {
                        self.scan_expr(p, false);
                    }
                    self.scan_stmts(&sw.body);
                    self.sweeps.pop();
                }
                Stmt::FusedSweep(fs) => {
                    self.sweeps.push(ActiveSweep {
                        var: fs.var.clone(),
                        table: fs.table_var.clone(),
                    });
                    for st in &fs.stages {
                        if let Some(p) = &st.predicate {
                            self.scan_expr(p, false);
                        }
                        self.scan_stmts(&st.body);
                    }
                    self.sweeps.pop();
                }
                Stmt::Return { value: Some(v), .. } => self.scan_expr(v, true),
                Stmt::Assert { cond, .. } => self.scan_expr(cond, false),
                Stmt::Provide { body, .. } => self.scan_stmts(body),
                Stmt::ExprStmt { expr, .. } => self.scan_expr(expr, false),
                _ => {}
            }
        }
    }
}

fn find_fn_body_brace(source: &str, start: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut i = start.min(bytes.len());
    let mut paren_depth: i32 = 0;
    let mut last_kw = String::new();
    while i < bytes.len() {
        let b = bytes[i];
        // Skip line comments
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'(' {
            paren_depth += 1;
            i += 1;
            continue;
        }
        if b == b')' {
            paren_depth = (paren_depth - 1).max(0);
            i += 1;
            continue;
        }
        if paren_depth == 0 && (b.is_ascii_alphabetic() || b == b'_') {
            let ks = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            last_kw = source[ks..i].to_string();
            continue;
        }
        if paren_depth == 0 && b == b'{' {
            if matches!(last_kw.as_str(), "requires" | "ensures" | "needs") {
                // Skip balanced clause block
                let mut depth = 1i32;
                i += 1;
                while i < bytes.len() && depth > 0 {
                    if bytes[i] == b'{' {
                        depth += 1;
                    } else if bytes[i] == b'}' {
                        depth -= 1;
                    }
                    i += 1;
                }
                last_kw.clear();
                continue;
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_loop_body_brace(source: &str, start: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let mut i = start.min(bytes.len());
    let mut last_kw = String::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let ks = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            last_kw = source[ks..i].to_string();
            continue;
        }
        if b == b'{' {
            if last_kw == "invariant" {
                let mut depth = 1i32;
                i += 1;
                while i < bytes.len() && depth > 0 {
                    if bytes[i] == b'{' {
                        depth += 1;
                    } else if bytes[i] == b'}' {
                        depth -= 1;
                    }
                    i += 1;
                }
                last_kw.clear();
                continue;
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

fn line_indent_at(source: &str, pos: usize) -> String {
    let line_start = source[..pos].rfind('\n').map(|p| p + 1).unwrap_or(0);
    source[line_start..pos]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

pub fn apply_spec_patch(source: &str, program: &Program, suggestions: &[FnSpecSuggestion]) -> String {
    // `(byte_offset, insertion_text)`
    let mut edits: Vec<(usize, String)> = Vec::new();
    let sug_map: BTreeMap<&str, &FnSpecSuggestion> =
        suggestions.iter().map(|s| (s.name.as_str(), s)).collect();

    for item in &program.items {
        if let Item::Fn(f) = item {
            let Some(sug) = sug_map.get(f.full_name().as_str()) else { continue };
            if !sug.suggested_requires.is_empty() || !sug.suggested_ensures.is_empty() {
                if let Some(brace_pos) = find_fn_body_brace(source, f.span.start) {
                    let mut block = String::new();
                    for r in &sug.suggested_requires {
                        let _ = writeln!(block, "    requires {{ {} }}", r);
                    }
                    for e in &sug.suggested_ensures {
                        let _ = writeln!(block, "    ensures {{ {} }}", e);
                    }
                    // If `{` is on the same line as the signature, put clauses on new lines before `{`.
                    let prev_line_start = source[..brace_pos].rfind('\n').map(|p| p + 1).unwrap_or(0);
                    let prefix = &source[prev_line_start..brace_pos];
                    if prefix.trim().is_empty() {
                        edits.push((prev_line_start, block));
                    } else {
                        edits.push((brace_pos, format!("\n{}", block)));
                    }
                }
            }
            // Loop invariants
            let mut by_loop: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
            for (lstart, inv) in &sug.suggested_invariants {
                by_loop.entry(*lstart).or_default().push(inv.as_str());
            }
            for (lstart, invs) in by_loop {
                if let Some(brace_pos) = find_loop_body_brace(source, lstart) {
                    let indent = line_indent_at(source, lstart);
                    let mut block = String::new();
                    for inv in invs {
                        let _ = writeln!(block, "{}    invariant {{ {} }}", indent, inv);
                    }
                    let prev_line_start = source[..brace_pos].rfind('\n').map(|p| p + 1).unwrap_or(0);
                    let prefix = &source[prev_line_start..brace_pos];
                    if prefix.trim().is_empty() {
                        edits.push((prev_line_start, block));
                    } else {
                        edits.push((brace_pos, format!("\n{}{}", block, indent)));
                    }
                }
            }
        }
    }

    edits.sort_by(|a, b| b.0.cmp(&a.0));
    let mut patched = source.to_string();
    for (pos, text) in edits {
        if pos <= patched.len() {
            patched.insert_str(pos, &text);
        }
    }
    patched
}

/// Synthesizes contracts, loop invariants, and optional plain-English rule translations,
/// patches the source, and re-runs strict verification to prove before -> after impact.
pub fn synthesize_spec(
    file: &str,
    source: &str,
    program: &Program,
    env: &TypeEnv,
    caps: &CapabilityReport,
    rules: &[String],
) -> SpecReport {
    let before_vr = verify::verify_program(program, env, true);
    let mut policy_hints = SpecPolicyHints::default();
    let mut suggestions = Vec::new();

    for item in &program.items {
        let Item::Fn(f) = item else { continue };
        let fname = f.full_name();
        let params: BTreeMap<String, &Param> = f.params.iter().map(|p| (p.name.clone(), p)).collect();

        let req_set: BTreeSet<String> = f.requires.iter().map(|e| norm_ws(&format_expr(e))).collect();
        let mut ens_set: BTreeSet<String> = f
            .ensures
            .iter()
            .map(|(b, e)| norm_ws(&format!("{} => {}", b, format_expr(e))))
            .collect();
        // Also store binderless ensures expressions for dedup
        for (_, e) in &f.ensures {
            ens_set.insert(norm_ws(&format_expr(e)));
        }

        let mut inv_set: BTreeSet<(usize, String)> = BTreeSet::new();
        collect_existing_invariants(&f.body, &mut inv_set);

        let mut ctx = SynthCtx {
            params,
            reqs: Vec::new(),
            req_set,
            enss: Vec::new(),
            ens_set,
            invs: Vec::new(),
            inv_set,
            sweeps: Vec::new(),
            loops: Vec::new(),
        };

        // 1. Static synthesis
        ctx.scan_stmts(&f.body);

        // 2. Plain-English rules
        if !rules.is_empty() {
            let (er, ee, hints) = parse_english_rules(rules, f);
            if hints.require_pure {
                policy_hints.require_pure = true;
            }
            for d in hints.deny_effects {
                policy_hints.deny_effects.insert(d);
            }
            for r in er {
                ctx.add_req(r);
            }
            for e in ee {
                ctx.add_ens(e);
            }
        }

        // Remove unused warning if req_set moved
        let _ = &mut ctx.req_set;

        let suggest_pure = !f.is_pure
            && f.needs.is_empty()
            && caps.functions.iter().any(|fc| fc.name == fname && fc.pure);

        let mut plain_english = Vec::new();
        for r in &ctx.reqs {
            plain_english.push(clause_to_english("requires", r));
        }
        for e in &ctx.enss {
            plain_english.push(clause_to_english("ensures", e));
        }
        for (_, inv) in &ctx.invs {
            plain_english.push(format!("Maintains loop invariant {}", inv));
        }
        if suggest_pure {
            plain_english.push("Can be marked `pure` (zero I/O or side effects detected)".into());
        }

        suggestions.push(FnSpecSuggestion {
            name: fname,
            suggested_requires: ctx.reqs,
            suggested_ensures: ctx.enss,
            suggested_invariants: ctx.invs,
            suggest_pure,
            plain_english,
        });
    }

    let patched_source = apply_spec_patch(source, program, &suggestions);
    let (after_total, after_proved, after_disproved, after_unknown, verified_after_patch) =
        verify_patched(&patched_source, &policy_hints);

    SpecReport {
        file: file.to_string(),
        functions: suggestions,
        policy_hints,
        before_total: before_vr.total,
        before_proved: before_vr.proved,
        before_disproved: before_vr.disproved,
        before_unknown: before_vr.unknown,
        after_total,
        after_proved,
        after_disproved,
        after_unknown,
        patched_source,
        verified_after_patch,
    }
}

fn collect_existing_invariants(stmts: &[Stmt], out: &mut BTreeSet<(usize, String)>) {
    for s in stmts {
        match s {
            Stmt::ForRange { invariants, body, span, .. } => {
                for inv in invariants {
                    out.insert((span.start, norm_ws(&format_expr(inv))));
                }
                collect_existing_invariants(body, out);
            }
            Stmt::While { invariants, body, span, .. } => {
                for inv in invariants {
                    out.insert((span.start, norm_ws(&format_expr(inv))));
                }
                collect_existing_invariants(body, out);
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_existing_invariants(then_body, out);
                if let Some(eb) = else_body {
                    collect_existing_invariants(eb, out);
                }
            }
            Stmt::Sweep(sw) => collect_existing_invariants(&sw.body, out),
            Stmt::Provide { body, .. } => collect_existing_invariants(body, out),
            _ => {}
        }
    }
}

fn verify_patched(patched: &str, hints: &SpecPolicyHints) -> (usize, usize, usize, usize, bool) {
    let Ok(mut prog) = parser::parse(patched) else {
        return (0, 0, 1, 0, false);
    };
    mono::monomorphize(&mut prog);
    let policy = CapabilityPolicy {
        require_pure: hints.require_pure,
        deny_effects: hints.deny_effects.clone(),
    };
    let Ok(env) = sema::check_with_policy(&mut prog, &policy) else {
        return (0, 0, 1, 0, false);
    };
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    let ok = vr.disproved == 0 && vr.unknown == 0;
    (vr.total, vr.proved, vr.disproved, vr.unknown, ok)
}

pub fn render_spec_human(rep: &SpecReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "=== Kolvyr Spec Synthesizer: {} ===", rep.file);
    let _ = writeln!(
        out,
        "Before: {}/{} proved ({} disproved, {} unknown)",
        rep.before_proved, rep.before_total, rep.before_disproved, rep.before_unknown
    );
    let _ = writeln!(
        out,
        "After:  {}/{} proved ({} disproved, {} unknown) | {}",
        rep.after_proved,
        rep.after_total,
        rep.after_disproved,
        rep.after_unknown,
        if rep.verified_after_patch { "VERIFIED" } else { "NEEDS REVIEW" }
    );
    if rep.policy_hints.require_pure || !rep.policy_hints.deny_effects.is_empty() {
        let denied: Vec<&str> = rep.policy_hints.deny_effects.iter().map(|s| s.as_str()).collect();
        let _ = writeln!(
            out,
            "Policy hints: require_pure={} | deny_effects=[{}]",
            rep.policy_hints.require_pure,
            denied.join(", ")
        );
    }
    for f in &rep.functions {
        if f.suggested_requires.is_empty()
            && f.suggested_ensures.is_empty()
            && f.suggested_invariants.is_empty()
            && !f.suggest_pure
        {
            continue;
        }
        let _ = writeln!(out, "\n  fn {}:", f.name);
        for line in &f.plain_english {
            let _ = writeln!(out, "    - {}", line);
        }
    }
    out
}

pub fn render_spec_json(rep: &SpecReport) -> String {
    let denied: Vec<String> = rep
        .policy_hints
        .deny_effects
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    let mut fns_json = Vec::new();
    for f in &rep.functions {
        let reqs: Vec<String> = f.suggested_requires.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        let enss: Vec<String> = f.suggested_ensures.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        let invs: Vec<String> = f
            .suggested_invariants
            .iter()
            .map(|(off, s)| format!("{{\"offset\":{},\"invariant\":\"{}\"}}", off, json_esc(s)))
            .collect();
        let eng: Vec<String> = f.plain_english.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        fns_json.push(format!(
            "    {{\"name\":\"{}\",\"suggest_pure\":{},\"suggested_requires\":[{}],\"suggested_ensures\":[{}],\"suggested_invariants\":[{}],\"plain_english\":[{}]}}",
            json_esc(&f.name),
            f.suggest_pure,
            reqs.join(","),
            enss.join(","),
            invs.join(","),
            eng.join(",")
        ));
    }
    format!(
        "{{\n  \"command\": \"spec\",\n  \"file\": \"{}\",\n  \"ok\": {},\n  \"verified_after_patch\": {},\n  \"before\": {{\"total\":{},\"proved\":{},\"disproved\":{},\"unknown\":{}}},\n  \"after\": {{\"total\":{},\"proved\":{},\"disproved\":{},\"unknown\":{}}},\n  \"policy_hints\": {{\"require_pure\":{},\"deny_effects\":[{}]}},\n  \"functions\": [\n{}\n  ],\n  \"patched_source\": \"{}\"\n}}\n",
        json_esc(&rep.file),
        rep.verified_after_patch,
        rep.verified_after_patch,
        rep.before_total,
        rep.before_proved,
        rep.before_disproved,
        rep.before_unknown,
        rep.after_total,
        rep.after_proved,
        rep.after_disproved,
        rep.after_unknown,
        rep.policy_hints.require_pure,
        denied.join(","),
        fns_json.join(",\n"),
        json_esc(&rep.patched_source)
    )
}

// ---------------------------------------------------------------------------
// Plain-English contract & obligation explainer
// ---------------------------------------------------------------------------

pub fn clause_to_english(kind: &str, raw: &str) -> String {
    let s = norm_ws(raw);
    if kind == "requires" {
        if let Some(rest) = s.strip_prefix("forall ") {
            if let Some((bind, pred)) = rest.split_once(':') {
                if let Some((v, tbl)) = bind.trim().split_once(" in ") {
                    let p = pred.trim();
                    let target = p.split_whitespace().next().unwrap_or(v.trim());
                    return format!("Requires every {} in {} satisfies {}", target, tbl.trim(), p);
                }
            }
        }
        return format!("Requires {}", s);
    }
    // ensures
    let body = s.split_once("=>").map(|(_, b)| b.trim()).unwrap_or(s.as_str());
    if body == "r >= 0.0 && r <= 1.0" || body == "r >= 0 && r <= 1" {
        return "Guarantees return value is in [0.0, 1.0]".into();
    }
    if let Some((lhs, rhs)) = body.split_once("== old(") {
        if let Some((old_inner, tail)) = rhs.split_once(')') {
            return format!(
                "Guarantees {} equals initial {}{}",
                lhs.trim(),
                old_inner.trim(),
                tail
            );
        }
    }
    format!("Guarantees {}", body)
}

pub fn expr_to_english(kind: &str, e: &Expr) -> String {
    clause_to_english(kind, &format_expr(e))
}

fn build_receipt_lines(
    file: &str,
    certified: bool,
    proved: usize,
    total: usize,
    disproved: usize,
    unknown: usize,
    sym: usize,
    z3: usize,
    elapsed_ms: f64,
    strict: bool,
    fp_strict: bool,
    pure: bool,
    denied: &[String],
    soa_tables: usize,
    sweeps: usize,
    max_bw: f64,
    sha: &str,
) -> [String; 5] {
    let badge = if certified { "[CERTIFIED]" } else { "[FAILED]" };
    let safety_str = if certified {
        "ZERO div-by-zero/bounds/domain bugs".to_string()
    } else {
        format!("{} failing ({} disproved, {} unknown)", disproved + unknown, disproved, unknown)
    };
    let denied_str = if denied.is_empty() { "none".into() } else { denied.join(", ") };
    let perf_str = if sweeps > 0 || soa_tables > 0 {
        format!(
            "{} SoA table(s), {} sweep(s), up to {:.1}% BW pruned | check-elided native/Wasm ready",
            soa_tables, sweeps, max_bw
        )
    } else {
        "Scalar/Vec kernel | check-elided native/Wasm ready".into()
    };
    let model_note = if fp_strict {
        "IEEE-754 QF_FP + scalar FFI guards"
    } else {
        "real-arith f64 model; scalar FFI guards active"
    };
    let short_sha: String = sha.chars().take(16).collect();
    [
        format!("KOLVYR PROOF RECEIPT  {}  {}", badge, file),
        format!(
            "Proof:   {}/{} obligations proved (symbolic: {}, Z3: {}) in {:.2} ms | strict={}",
            proved, total, sym, z3, elapsed_ms, strict
        ),
        format!("Safety:  {} | pure={} | denied=[{}]", safety_str, pure, denied_str),
        format!("Perf:    {}", perf_str),
        format!("Receipt: sha256:{}  ({})", short_sha, model_note),
    ]
}

pub fn explain_program(
    file: &str,
    source: &str,
    program: &Program,
    env: &TypeEnv,
    report: &VerifyReport,
    caps: &CapabilityReport,
    soa: &InspectReport,
    strict: bool,
    fp_strict: bool,
    policy: &CapabilityPolicy,
) -> ExplainReport {
    let certified = report.disproved == 0 && (!strict || report.unknown == 0);
    let mut sym = 0usize;
    let mut z3 = 0usize;
    for fr in &report.functions {
        for o in &fr.obligations {
            if let ProofStatus::Proved { engine } = &o.status {
                if engine.to_lowercase().contains("z3") {
                    z3 += 1;
                } else {
                    sym += 1;
                }
            }
        }
    }

    let c_code = codegen::emit_c_with_opts(
        program,
        env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(report),
            shared_lib: false,
        },
    );
    let cu_code = cuda_gen::emit_cuda(program, env);
    let cert_json = cert::build_certificate_json(
        file,
        source,
        &c_code,
        &cu_code,
        program,
        report,
        caps,
        soa,
        &cert::CertOptions {
            strict,
            fp_strict,
            policy: policy.clone(),
            binary_sha256: None,
        },
    );
    let cert_sha = mcp::parse_json(&cert_json)
        .ok()
        .and_then(|v| v.get("certificate_sha256").and_then(JsonVal::as_str).map(String::from))
        .unwrap_or_else(|| cert::sha256_hex(cert_json.as_bytes()));

    let mut fn_defs: BTreeMap<String, &FnDef> = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            fn_defs.insert(f.full_name(), f);
        }
    }

    let mut functions = Vec::new();
    for fr in &report.functions {
        let proved_cnt = fr
            .obligations
            .iter()
            .filter(|o| matches!(o.status, ProofStatus::Proved { .. }))
            .count();
        let mut plain = Vec::new();
        if let Some(f) = fn_defs.get(&fr.name) {
            for r in &f.requires {
                plain.push(expr_to_english("requires", r));
            }
            for (b, e) in &f.ensures {
                let raw = format!("{} => {}", b, format_expr(e));
                plain.push(clause_to_english("ensures", &raw));
            }
            if f.is_pure {
                plain.push("Pure function (zero side effects or I/O)".into());
            }
        }
        functions.push(FnExplain {
            name: fr.name.clone(),
            verified: fr.verified,
            proved: proved_cnt,
            total: fr.obligations.len(),
            plain_english: plain,
        });
    }

    let denied_effects: Vec<String> = policy.deny_effects.iter().cloned().collect();
    let max_bw = soa
        .sweeps
        .iter()
        .map(|sw| sw.plan.bandwidth_saved_pct)
        .fold(0.0_f64, f64::max);

    let receipt_lines = build_receipt_lines(
        file,
        certified,
        report.proved,
        report.total,
        report.disproved,
        report.unknown,
        sym,
        z3,
        report.elapsed_ms,
        strict,
        fp_strict,
        caps.pure,
        &denied_effects,
        soa.soa_structs.len(),
        soa.sweeps.len(),
        max_bw,
        &cert_sha,
    );

    ExplainReport {
        file: file.to_string(),
        certified,
        total: report.total,
        proved: report.proved,
        disproved: report.disproved,
        unknown: report.unknown,
        symbolic_proved: sym,
        z3_proved: z3,
        elapsed_ms: report.elapsed_ms,
        strict,
        pure: caps.pure,
        denied_effects,
        needs: caps.needs.clone(),
        soa_tables: soa.soa_structs.len(),
        sweeps: soa.sweeps.len(),
        max_bw_saved_pct: max_bw,
        certificate_sha256: cert_sha,
        receipt_lines,
        functions,
    }
}

/// Builds a 5-line proof receipt & PR badge directly from a `kolvyr.proof.cert.v1` JSON string.
pub fn explain_cert_json(json_str: &str) -> Result<ExplainReport, String> {
    let val = mcp::parse_json(json_str)?;
    let schema = val.get("schema").and_then(JsonVal::as_str).unwrap_or("");
    if schema != "kolvyr.proof.cert.v1" {
        return Err(format!("expected schema `kolvyr.proof.cert.v1`, got `{}`", schema));
    }
    let file = val.get("source_file").and_then(JsonVal::as_str).unwrap_or("<cert>").to_string();
    let status = val.get("status").and_then(JsonVal::as_str).unwrap_or("certified");
    let certified = status == "certified";
    let elapsed_ms = val.get("elapsed_ms").and_then(JsonVal::as_f64).unwrap_or(0.0);
    let cert_sha = val
        .get("certificate_sha256")
        .and_then(JsonVal::as_str)
        .unwrap_or("")
        .to_string();

    let pol = val.get("policy");
    let strict = pol.and_then(|p| p.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = pol.and_then(|p| p.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let denied_effects: Vec<String> = pol
        .and_then(|p| p.get("deny_effects"))
        .and_then(JsonVal::as_arr)
        .map(|arr| arr.iter().filter_map(|v| v.as_str().map(String::from)).collect())
        .unwrap_or_default();

    let caps = val.get("capabilities");
    let pure = caps.and_then(|c| c.get("pure")).and_then(JsonVal::as_bool).unwrap_or(false);
    let needs: Vec<String> = caps
        .and_then(|c| c.get("needs"))
        .and_then(JsonVal::as_arr)
        .map(|arr| arr.iter().filter_map(|v| v.as_str().map(String::from)).collect())
        .unwrap_or_default();

    let soa = val.get("soa_metrics");
    let soa_tables = soa
        .and_then(|s| s.get("soa_structs"))
        .and_then(JsonVal::as_arr)
        .map(|a| a.len())
        .unwrap_or(0);
    let sweeps_arr = soa.and_then(|s| s.get("sweeps")).and_then(JsonVal::as_arr);
    let sweeps = sweeps_arr.map(|a| a.len()).unwrap_or(0);
    let max_bw = sweeps_arr
        .map(|arr| {
            arr.iter()
                .filter_map(|sw| sw.get("bandwidth_saved_pct").and_then(JsonVal::as_f64))
                .fold(0.0_f64, f64::max)
        })
        .unwrap_or(0.0);

    let ver = val.get("verification");
    let total = ver.and_then(|v| v.get("total")).and_then(JsonVal::as_u64).unwrap_or(0) as usize;
    let proved = ver.and_then(|v| v.get("proved")).and_then(JsonVal::as_u64).unwrap_or(0) as usize;
    let disproved = ver.and_then(|v| v.get("disproved")).and_then(JsonVal::as_u64).unwrap_or(0) as usize;
    let unknown = ver.and_then(|v| v.get("unknown")).and_then(JsonVal::as_u64).unwrap_or(0) as usize;

    let mut sym = 0usize;
    let mut z3 = 0usize;
    let mut functions = Vec::new();
    if let Some(farr) = ver.and_then(|v| v.get("functions")).and_then(JsonVal::as_arr) {
        for fv in farr {
            let name = fv.get("name").and_then(JsonVal::as_str).unwrap_or("?").to_string();
            let verified = fv.get("verified").and_then(JsonVal::as_bool).unwrap_or(false);
            let mut fproved = 0usize;
            let mut ftotal = 0usize;
            let mut plain = Vec::new();
            if let Some(obs) = fv.get("obligations").and_then(JsonVal::as_arr) {
                ftotal = obs.len();
                for ob in obs {
                    let st = ob.get("status").and_then(JsonVal::as_str).unwrap_or("");
                    let eng = ob.get("engine").and_then(JsonVal::as_str).unwrap_or("");
                    let desc = ob.get("description").and_then(JsonVal::as_str).unwrap_or("");
                    if st == "proved" {
                        fproved += 1;
                        if eng.to_lowercase().contains("z3") {
                            z3 += 1;
                        } else {
                            sym += 1;
                        }
                    }
                    if !desc.is_empty() && plain.len() < 4 {
                        plain.push(format!("[{}] {}", st.to_uppercase(), desc));
                    }
                }
            }
            functions.push(FnExplain { name, verified, proved: fproved, total: ftotal, plain_english: plain });
        }
    }

    let receipt_lines = build_receipt_lines(
        &file,
        certified,
        proved,
        total,
        disproved,
        unknown,
        sym,
        z3,
        elapsed_ms,
        strict,
        fp_strict,
        pure,
        &denied_effects,
        soa_tables,
        sweeps,
        max_bw,
        &cert_sha,
    );

    Ok(ExplainReport {
        file,
        certified,
        total,
        proved,
        disproved,
        unknown,
        symbolic_proved: sym,
        z3_proved: z3,
        elapsed_ms,
        strict,
        pure,
        denied_effects,
        needs,
        soa_tables,
        sweeps,
        max_bw_saved_pct: max_bw,
        certificate_sha256: cert_sha,
        receipt_lines,
        functions,
    })
}

pub fn render_explain_receipt(rep: &ExplainReport) -> String {
    format!("{}\n", rep.receipt_lines.join("\n"))
}

pub fn render_explain_badge(rep: &ExplainReport) -> String {
    if rep.certified {
        format!(
            "![Kolvyr Verified](https://img.shields.io/badge/Kolvyr_Verified-{}_of_{}_Proved-2ea44f)",
            rep.proved, rep.total
        )
    } else {
        format!(
            "![Kolvyr Verified](https://img.shields.io/badge/Kolvyr_Failed-{}_Issues-d73a49)",
            rep.disproved + rep.unknown
        )
    }
}

pub fn render_explain_markdown(rep: &ExplainReport) -> String {
    let badge = render_explain_badge(rep);
    let short_sha: String = rep.certificate_sha256.chars().take(16).collect();
    let denied = if rep.denied_effects.is_empty() {
        "none".into()
    } else {
        rep.denied_effects.join(", ")
    };
    let status = if rep.certified { "CERTIFIED" } else { "FAILED" };
    let mut out = String::new();
    let _ = writeln!(out, "{}\n", badge);
    let _ = writeln!(out, "| Metric | Value |");
    let _ = writeln!(out, "|---|---|");
    let _ = writeln!(out, "| **Source** | `{}` |", rep.file);
    let _ = writeln!(out, "| **Status** | **{}** (strict=`{}`) |", status, rep.strict);
    let _ = writeln!(
        out,
        "| **Proofs** | **{}/{}** proved (symbolic: `{}`, Z3: `{}`) in `{:.2} ms` |",
        rep.proved, rep.total, rep.symbolic_proved, rep.z3_proved, rep.elapsed_ms
    );
    let _ = writeln!(
        out,
        "| **Capabilities** | `pure={}`, denied=`[{}]` |",
        rep.pure, denied
    );
    let _ = writeln!(
        out,
        "| **SoA / Perf** | {} table(s), {} sweep(s), up to `{:.1}%` BW pruned |",
        rep.soa_tables, rep.sweeps, rep.max_bw_saved_pct
    );
    let _ = writeln!(out, "| **SHA-256** | `sha256:{}...` |", short_sha);
    let _ = writeln!(out, "\n<details><summary>Plain-English guarantees per function</summary>\n");
    for f in &rep.functions {
        let icon = if f.verified { "PASS" } else { "FAIL" };
        let _ = writeln!(out, "- **`{}`** (`{}`, {}/{})", f.name, icon, f.proved, f.total);
        for p in &f.plain_english {
            let _ = writeln!(out, "  - {}", p);
        }
    }
    let _ = writeln!(
        out,
        "\n> *Trust boundary:* `f64`/`f32` proofs use Real arithmetic (`QF_LIRA`/`QF_NIRA`) with domain axioms (not IEEE-754 `QF_FP` bit-blasting); scalar `requires` preconditions are re-checked at Python/TS/C FFI boundaries while `forall` invariants over raw pointers remain caller obligations."
    );
    let _ = writeln!(out, "</details>");
    out
}

pub fn render_explain_json(rep: &ExplainReport) -> String {
    let lines: Vec<String> = rep.receipt_lines.iter().map(|l| format!("\"{}\"", json_esc(l))).collect();
    let denied: Vec<String> = rep.denied_effects.iter().map(|d| format!("\"{}\"", json_esc(d))).collect();
    let needs: Vec<String> = rep.needs.iter().map(|d| format!("\"{}\"", json_esc(d))).collect();
    let badge = render_explain_badge(rep);
    let md = render_explain_markdown(rep);
    let mut fns_json = Vec::new();
    for f in &rep.functions {
        let pe: Vec<String> = f.plain_english.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        fns_json.push(format!(
            "    {{\"name\":\"{}\",\"verified\":{},\"proved\":{},\"total\":{},\"plain_english\":[{}]}}",
            json_esc(&f.name),
            f.verified,
            f.proved,
            f.total,
            pe.join(",")
        ));
    }
    format!(
        "{{\n  \"command\": \"explain\",\n  \"ok\": {},\n  \"certified\": {},\n  \"file\": \"{}\",\n  \"certificate_sha256\": \"{}\",\n  \"receipt_lines\": [{}],\n  \"badge_markdown\": \"{}\",\n  \"markdown\": \"{}\",\n  \"summary\": {{\"total\":{},\"proved\":{},\"disproved\":{},\"unknown\":{},\"symbolic_proved\":{},\"z3_proved\":{},\"elapsed_ms\":{:.3},\"strict\":{}}},\n  \"capabilities\": {{\"pure\":{},\"needs\":[{}],\"denied_effects\":[{}]}},\n  \"functions\": [\n{}\n  ]\n}}\n",
        rep.certified,
        rep.certified,
        json_esc(&rep.file),
        json_esc(&rep.certificate_sha256),
        lines.join(","),
        json_esc(&badge),
        json_esc(&md),
        rep.total,
        rep.proved,
        rep.disproved,
        rep.unknown,
        rep.symbolic_proved,
        rep.z3_proved,
        rep.elapsed_ms,
        rep.strict,
        rep.pure,
        needs.join(","),
        denied.join(","),
        fns_json.join(",\n")
    )
}
