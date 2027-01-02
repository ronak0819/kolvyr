#![allow(dead_code)]

use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sort {
    Int,
    Real,
    Bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn flip(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Ne,
            CmpOp::Ne => CmpOp::Eq,
            CmpOp::Lt => CmpOp::Ge,
            CmpOp::Le => CmpOp::Gt,
            CmpOp::Gt => CmpOp::Le,
            CmpOp::Ge => CmpOp::Lt,
        }
    }

    pub fn sym(self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }

    pub fn smt_sym(self) -> &'static str {
        match self {
            CmpOp::Eq => "=",
            CmpOp::Ne => "distinct",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    IntConst(i128),
    RealConst(f64),
    BoolConst(bool),
    Var(String, Sort),
    Neg(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Sub(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Div(Box<Term>, Box<Term>),
    Mod(Box<Term>, Box<Term>),
    ToReal(Box<Term>),
    ToInt(Box<Term>),
    App(String, Vec<Term>, Sort),
    Ite(Box<Formula>, Box<Term>, Box<Term>),
}

impl Term {
    pub fn sort(&self) -> Sort {
        match self {
            Term::IntConst(_) => Sort::Int,
            Term::RealConst(_) => Sort::Real,
            Term::BoolConst(_) => Sort::Bool,
            Term::Var(_, s) => *s,
            Term::ToReal(_) => Sort::Real,
            Term::ToInt(_) => Sort::Int,
            Term::App(_, _, s) => *s,
            Term::Neg(a) => a.sort(),
            Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
                if a.sort() == Sort::Real || b.sort() == Sort::Real {
                    Sort::Real
                } else {
                    Sort::Int
                }
            }
            Term::Ite(_, t, e) => {
                if t.sort() == Sort::Real || e.sort() == Sort::Real {
                    Sort::Real
                } else {
                    t.sort()
                }
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Formula {
    True,
    False,
    Var(String),
    Cmp(CmpOp, Box<Term>, Box<Term>),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
}

impl Formula {
    pub fn and(items: Vec<Formula>) -> Formula {
        let mut flat = Vec::new();
        for it in items {
            match it {
                Formula::True => {}
                Formula::False => return Formula::False,
                Formula::And(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::True,
            1 => flat.pop().unwrap(),
            _ => Formula::And(flat),
        }
    }

    pub fn or(items: Vec<Formula>) -> Formula {
        let mut flat = Vec::new();
        for it in items {
            match it {
                Formula::False => {}
                Formula::True => return Formula::True,
                Formula::Or(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::False,
            1 => flat.pop().unwrap(),
            _ => Formula::Or(flat),
        }
    }

    pub fn cmp(op: CmpOp, l: Term, r: Term) -> Formula {
        Formula::Cmp(op, Box::new(l), Box::new(r))
    }

    pub fn negate(self) -> Formula {
        match self {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Not(inner) => *inner,
            Formula::Cmp(op, l, r) => Formula::Cmp(op.negate(), l, r),
            other => Formula::Not(Box::new(other)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VcKind {
    Postcondition,
    Precondition,
    DivByZero,
    BoundsCheck,
    MathDomain,
    IntOverflow,
    LoopInvEntry,
    LoopInvPreserved,
}

impl VcKind {
    pub fn code(self) -> &'static str {
        match self {
            VcKind::Postcondition => "E0801",
            VcKind::Precondition => "E0802",
            VcKind::DivByZero | VcKind::BoundsCheck | VcKind::MathDomain | VcKind::IntOverflow => "E0803",
            VcKind::LoopInvEntry | VcKind::LoopInvPreserved => "E0804",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            VcKind::Postcondition => "postcondition",
            VcKind::Precondition => "precondition",
            VcKind::DivByZero => "div_by_zero",
            VcKind::BoundsCheck => "bounds_check",
            VcKind::MathDomain => "math_domain",
            VcKind::IntOverflow => "int_overflow",
            VcKind::LoopInvEntry => "loop_inv_entry",
            VcKind::LoopInvPreserved => "loop_inv_preserved",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Obligation {
    pub id: String,
    pub fn_name: String,
    pub kind: VcKind,
    pub description: String,
    pub span: Span,
    pub assumptions: Vec<Formula>,
    pub goal: Formula,
    pub decls: BTreeMap<String, Sort>,
    pub display_vars: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub enum ProofStatus {
    Proved { engine: &'static str },
    Disproved { engine: &'static str, counterexample: BTreeMap<String, String> },
    Unknown { reason: String },
}

pub fn sanitize_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    for ch in name.chars() {
        match ch {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '_' => out.push(ch),
            '.' => out.push_str("__"),
            '(' => out.push_str("_lp_"),
            ')' => out.push_str("_rp_"),
            '[' => out.push_str("_lb_"),
            ']' => out.push_str("_rb_"),
            ',' => out.push_str("_c_"),
            ' ' => {}
            _ => {
                out.push_str(&format!("_x{:x}_", ch as u32));
            }
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert_str(0, "v_");
    }
    // Avoid SMT-LIB2 reserved words
    match out.as_str() {
        "as" | "let" | "exists" | "forall" | "assert" | "declare" | "check" | "set" | "get"
        | "true" | "false" | "and" | "or" | "not" | "ite" | "div" | "mod" | "abs" | "Int"
        | "Real" | "Bool" => format!("kv_{}", out),
        _ => out,
    }
}

fn collect_decls_and_logic(ob: &Obligation) -> (BTreeMap<String, Sort>, &'static str) {
    let mut decls = ob.decls.clone();
    let mut has_real = false;
    let mut has_int = false;
    let mut has_nonlinear = false;

    for f in ob.assumptions.iter().chain(std::iter::once(&ob.goal)) {
        scan_formula(f, &mut decls, &mut has_real, &mut has_int, &mut has_nonlinear);
    }

    let logic = if has_nonlinear {
        "QF_NIRA"
    } else if has_real {
        "QF_LIRA"
    } else {
        "QF_LIA"
    };
    (decls, logic)
}

fn scan_formula(
    f: &Formula,
    decls: &mut BTreeMap<String, Sort>,
    has_real: &mut bool,
    has_int: &mut bool,
    has_nonlinear: &mut bool,
) {
    match f {
        Formula::True | Formula::False => {}
        Formula::Var(n) => {
            decls.entry(n.clone()).or_insert(Sort::Bool);
        }
        Formula::Cmp(_, l, r) => {
            scan_term(l, decls, has_real, has_int, has_nonlinear);
            scan_term(r, decls, has_real, has_int, has_nonlinear);
        }
        Formula::Not(inner) => scan_formula(inner, decls, has_real, has_int, has_nonlinear),
        Formula::And(fs) | Formula::Or(fs) => {
            for sub in fs {
                scan_formula(sub, decls, has_real, has_int, has_nonlinear);
            }
        }
        Formula::Implies(a, b) => {
            scan_formula(a, decls, has_real, has_int, has_nonlinear);
            scan_formula(b, decls, has_real, has_int, has_nonlinear);
        }
    }
}

fn term_is_const(t: &Term) -> bool {
    match t {
        Term::IntConst(_) | Term::RealConst(_) => true,
        Term::Neg(inner) => term_is_const(inner),
        _ => false,
    }
}

fn scan_term(
    t: &Term,
    decls: &mut BTreeMap<String, Sort>,
    has_real: &mut bool,
    has_int: &mut bool,
    has_nonlinear: &mut bool,
) {
    match t {
        Term::IntConst(_) => *has_int = true,
        Term::RealConst(_) => *has_real = true,
        Term::BoolConst(_) => {}
        Term::Var(n, s) => {
            match s {
                Sort::Int => *has_int = true,
                Sort::Real => *has_real = true,
                Sort::Bool => {}
            }
            decls.entry(n.clone()).or_insert(*s);
        }
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => {
            if matches!(t, Term::ToReal(_)) {
                *has_real = true;
            }
            if matches!(t, Term::ToInt(_)) {
                *has_int = true;
            }
            scan_term(a, decls, has_real, has_int, has_nonlinear);
        }
        Term::Add(a, b) | Term::Sub(a, b) => {
            scan_term(a, decls, has_real, has_int, has_nonlinear);
            scan_term(b, decls, has_real, has_int, has_nonlinear);
        }
        Term::Mul(a, b) => {
            if !term_is_const(a) && !term_is_const(b) {
                *has_nonlinear = true;
            }
            scan_term(a, decls, has_real, has_int, has_nonlinear);
            scan_term(b, decls, has_real, has_int, has_nonlinear);
        }
        Term::Div(a, b) | Term::Mod(a, b) => {
            if !term_is_const(b) {
                *has_nonlinear = true;
            }
            scan_term(a, decls, has_real, has_int, has_nonlinear);
            scan_term(b, decls, has_real, has_int, has_nonlinear);
        }
        Term::App(_, args, s) => {
            if *s == Sort::Real {
                *has_real = true;
            }
            *has_nonlinear = true;
            for a in args {
                scan_term(a, decls, has_real, has_int, has_nonlinear);
            }
        }
        Term::Ite(c, th, el) => {
            scan_formula(c, decls, has_real, has_int, has_nonlinear);
            scan_term(th, decls, has_real, has_int, has_nonlinear);
            scan_term(el, decls, has_real, has_int, has_nonlinear);
        }
    }
}

pub fn emit_smtlib2(ob: &Obligation) -> (String, BTreeMap<String, String>) {
    let (decls, logic) = collect_decls_and_logic(ob);
    let mut name_map: BTreeMap<String, String> = BTreeMap::new();
    let mut rev_map: BTreeMap<String, String> = BTreeMap::new();
    let mut used: BTreeSet<String> = BTreeSet::new();

    for orig in decls.keys() {
        let base = sanitize_ident(orig);
        let mut sym = base.clone();
        let mut k = 1usize;
        while used.contains(&sym) {
            sym = format!("{}_{}", base, k);
            k += 1;
        }
        used.insert(sym.clone());
        name_map.insert(orig.clone(), sym.clone());
        rev_map.insert(sym, orig.clone());
    }

    // Collect any uninterpreted function apps (e.g. sqrt, log, abs_f64)
    let mut ufs: BTreeMap<String, (Vec<Sort>, Sort)> = BTreeMap::new();
    for f in ob.assumptions.iter().chain(std::iter::once(&ob.goal)) {
        collect_ufs_formula(f, &mut ufs);
    }

    let mut out = String::new();
    out.push_str(&format!("; Kolvyr v0.3 VC: {} ({})\n", ob.id, ob.description));
    out.push_str(&format!("(set-logic {})\n", logic));
    out.push_str("(set-option :produce-models true)\n");

    for (orig, sort) in &decls {
        let sym = &name_map[orig];
        let s_str = match sort {
            Sort::Int => "Int",
            Sort::Real => "Real",
            Sort::Bool => "Bool",
        };
        out.push_str(&format!("(declare-const {} {})\n", sym, s_str));
    }

    for (uf_name, (arg_sorts, ret_sort)) in &ufs {
        let sym = format!("kv_fn_{}", sanitize_ident(uf_name));
        let args: Vec<&str> = arg_sorts
            .iter()
            .map(|s| match s {
                Sort::Int => "Int",
                Sort::Real => "Real",
                Sort::Bool => "Bool",
            })
            .collect();
        let ret = match ret_sort {
            Sort::Int => "Int",
            Sort::Real => "Real",
            Sort::Bool => "Bool",
        };
        out.push_str(&format!("(declare-fun {} ({}) {})\n", sym, args.join(" "), ret));
    }

    for a in &ob.assumptions {
        out.push_str(&format!("(assert {})\n", fmt_formula(a, &name_map)));
    }
    out.push_str(&format!("(assert (not {}))\n", fmt_formula(&ob.goal, &name_map)));
    out.push_str("(check-sat)\n");
    out.push_str("(get-model)\n");

    (out, rev_map)
}

fn collect_ufs_formula(f: &Formula, ufs: &mut BTreeMap<String, (Vec<Sort>, Sort)>) {
    match f {
        Formula::Cmp(_, l, r) => {
            collect_ufs_term(l, ufs);
            collect_ufs_term(r, ufs);
        }
        Formula::Not(inner) => collect_ufs_formula(inner, ufs),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_ufs_formula(s, ufs);
            }
        }
        Formula::Implies(a, b) => {
            collect_ufs_formula(a, ufs);
            collect_ufs_formula(b, ufs);
        }
        _ => {}
    }
}

fn collect_ufs_term(t: &Term, ufs: &mut BTreeMap<String, (Vec<Sort>, Sort)>) {
    match t {
        Term::App(name, args, ret) => {
            let sorts: Vec<Sort> = args.iter().map(|a| a.sort()).collect();
            ufs.entry(name.clone()).or_insert((sorts, *ret));
            for a in args {
                collect_ufs_term(a, ufs);
            }
        }
        Term::Neg(a) | Term::ToReal(a) | Term::ToInt(a) => collect_ufs_term(a, ufs),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) | Term::Mod(a, b) => {
            collect_ufs_term(a, ufs);
            collect_ufs_term(b, ufs);
        }
        Term::Ite(c, th, el) => {
            collect_ufs_formula(c, ufs);
            collect_ufs_term(th, ufs);
            collect_ufs_term(el, ufs);
        }
        _ => {}
    }
}

fn fmt_formula(f: &Formula, names: &BTreeMap<String, String>) -> String {
    match f {
        Formula::True => "true".into(),
        Formula::False => "false".into(),
        Formula::Var(n) => names.get(n).cloned().unwrap_or_else(|| sanitize_ident(n)),
        Formula::Cmp(op, l, r) => {
            let target_real = l.sort() == Sort::Real || r.sort() == Sort::Real;
            let ls = fmt_term_coerced(l, target_real, names);
            let rs = fmt_term_coerced(r, target_real, names);
            format!("({} {} {})", op.smt_sym(), ls, rs)
        }
        Formula::Not(inner) => format!("(not {})", fmt_formula(inner, names)),
        Formula::And(fs) => {
            if fs.is_empty() {
                "true".into()
            } else {
                let ps: Vec<String> = fs.iter().map(|x| fmt_formula(x, names)).collect();
                format!("(and {})", ps.join(" "))
            }
        }
        Formula::Or(fs) => {
            if fs.is_empty() {
                "false".into()
            } else {
                let ps: Vec<String> = fs.iter().map(|x| fmt_formula(x, names)).collect();
                format!("(or {})", ps.join(" "))
            }
        }
        Formula::Implies(a, b) => format!("(=> {} {})", fmt_formula(a, names), fmt_formula(b, names)),
    }
}

fn fmt_term_coerced(t: &Term, as_real: bool, names: &BTreeMap<String, String>) -> String {
    let s = fmt_term(t, names);
    if as_real && t.sort() == Sort::Int {
        format!("(to_real {})", s)
    } else {
        s
    }
}

fn fmt_term(t: &Term, names: &BTreeMap<String, String>) -> String {
    match t {
        Term::IntConst(n) => {
            if *n < 0 {
                format!("(- {})", n.unsigned_abs())
            } else {
                n.to_string()
            }
        }
        Term::RealConst(f) => {
            if *f < 0.0 {
                format!("(- {})", fmt_real_pos(f.abs()))
            } else {
                fmt_real_pos(*f)
            }
        }
        Term::BoolConst(b) => if *b { "true".into() } else { "false".into() },
        Term::Var(n, _) => names.get(n).cloned().unwrap_or_else(|| sanitize_ident(n)),
        Term::Neg(a) => format!("(- {})", fmt_term(a, names)),
        Term::Add(a, b) => {
            let r = a.sort() == Sort::Real || b.sort() == Sort::Real;
            format!("(+ {} {})", fmt_term_coerced(a, r, names), fmt_term_coerced(b, r, names))
        }
        Term::Sub(a, b) => {
            let r = a.sort() == Sort::Real || b.sort() == Sort::Real;
            format!("(- {} {})", fmt_term_coerced(a, r, names), fmt_term_coerced(b, r, names))
        }
        Term::Mul(a, b) => {
            let r = a.sort() == Sort::Real || b.sort() == Sort::Real;
            format!("(* {} {})", fmt_term_coerced(a, r, names), fmt_term_coerced(b, r, names))
        }
        Term::Div(a, b) => {
            let r = a.sort() == Sort::Real || b.sort() == Sort::Real;
            let op = if r { "/" } else { "div" };
            format!("({} {} {})", op, fmt_term_coerced(a, r, names), fmt_term_coerced(b, r, names))
        }
        Term::Mod(a, b) => {
            format!("(mod {} {})", fmt_term(a, names), fmt_term(b, names))
        }
        Term::ToReal(a) => format!("(to_real {})", fmt_term(a, names)),
        Term::ToInt(a) => format!("(to_int {})", fmt_term(a, names)),
        Term::App(name, args, _) => {
            let sym = format!("kv_fn_{}", sanitize_ident(name));
            let ps: Vec<String> = args.iter().map(|a| fmt_term(a, names)).collect();
            format!("({} {})", sym, ps.join(" "))
        }
        Term::Ite(c, th, el) => {
            let r = th.sort() == Sort::Real || el.sort() == Sort::Real;
            format!(
                "(ite {} {} {})",
                fmt_formula(c, names),
                fmt_term_coerced(th, r, names),
                fmt_term_coerced(el, r, names)
            )
        }
    }
}

fn fmt_real_pos(v: f64) -> String {
    let s = format!("{}", v);
    if s.contains('.') || s.contains('e') || s.contains('E') {
        s
    } else {
        format!("{}.0", s)
    }
}

pub fn find_z3() -> Option<PathBuf> {
    static Z3_PATH: OnceLock<Option<PathBuf>> = OnceLock::new();
    Z3_PATH
        .get_or_init(|| {
            if let Ok(env_path) = std::env::var("KOLVYR_Z3") {
                if !env_path.is_empty() {
                    let p = PathBuf::from(env_path);
                    if p.exists() {
                        return Some(p);
                    }
                }
            }
            if Command::new("z3")
                .arg("--version")
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .map(|s| s.success())
                .unwrap_or(false)
            {
                return Some(PathBuf::from("z3"));
            }
            if let Ok(profile) = std::env::var("USERPROFILE") {
                let p = PathBuf::from(profile).join("tools").join("z3").join("bin").join("z3.exe");
                if p.exists() {
                    return Some(p);
                }
            }
            let candidates = [
                r"C:\msys64\ucrt64\bin\z3.exe",
                r"C:\msys64\mingw64\bin\z3.exe",
                "/opt/homebrew/bin/z3",
                "/usr/local/bin/z3",
                "/usr/bin/z3",
            ];
            for c in candidates {
                let p = PathBuf::from(c);
                if p.exists() {
                    return Some(p);
                }
            }
            None
        })
        .clone()
}

pub fn z3_available() -> bool {
    find_z3().is_some()
}

pub fn run_z3(ob: &Obligation) -> Option<ProofStatus> {
    let z3 = find_z3()?;
    let (script, rev_names) = emit_smtlib2(ob);
    let mut child = Command::new(z3)
        .args(["-smt2", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(script.as_bytes());
    }
    let out = child.wait_with_output().ok()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    Some(parse_z3_output(&stdout, &rev_names))
}

// ---------------------------------------------------------------------------
// IEEE-754 Float64 QF_FP Verification (`--fp-strict`)
// ---------------------------------------------------------------------------

fn term_fp_supported(t: &Term) -> bool {
    match t {
        Term::RealConst(f) => f.is_finite(),
        Term::Var(_, Sort::Real) | Term::Var(_, Sort::Bool) | Term::BoolConst(_) => true,
        Term::IntConst(_) | Term::Var(_, Sort::Int) | Term::ToReal(_) | Term::ToInt(_) => false,
        Term::Neg(a) => term_fp_supported(a),
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) => {
            term_fp_supported(a) && term_fp_supported(b)
        }
        Term::Mod(_, _) => false,
        Term::App(name, args, Sort::Real) => match (name.as_str(), args.len()) {
            ("sqrt", 1) | ("abs_f64", 1) | ("fabs", 1) => term_fp_supported(&args[0]),
            ("min_f64", 2) | ("max_f64", 2) => {
                term_fp_supported(&args[0]) && term_fp_supported(&args[1])
            }
            _ => false,
        },
        Term::App(_, _, _) => false,
        Term::Ite(c, th, el) => {
            formula_fp_supported(c) && term_fp_supported(th) && term_fp_supported(el)
        }
    }
}

fn formula_fp_supported(f: &Formula) -> bool {
    match f {
        Formula::True | Formula::False | Formula::Var(_) => true,
        Formula::Cmp(_, l, r) => term_fp_supported(l) && term_fp_supported(r),
        Formula::Not(inner) => formula_fp_supported(inner),
        Formula::And(fs) | Formula::Or(fs) => fs.iter().all(formula_fp_supported),
        Formula::Implies(a, b) => formula_fp_supported(a) && formula_fp_supported(b),
    }
}

fn collect_fp_ops_term(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::Add(a, b) | Term::Sub(a, b) | Term::Mul(a, b) | Term::Div(a, b) => {
            collect_fp_ops_term(a, out);
            collect_fp_ops_term(b, out);
            out.push(t.clone());
        }
        Term::Neg(a) => collect_fp_ops_term(a, out),
        Term::App(name, args, _) => {
            for a in args {
                collect_fp_ops_term(a, out);
            }
            if name == "sqrt" {
                out.push(t.clone());
            }
        }
        Term::Ite(c, th, el) => {
            collect_fp_ops_formula(c, out);
            collect_fp_ops_term(th, out);
            collect_fp_ops_term(el, out);
        }
        _ => {}
    }
}

fn collect_fp_ops_formula(f: &Formula, out: &mut Vec<Term>) {
    match f {
        Formula::Cmp(_, l, r) => {
            collect_fp_ops_term(l, out);
            collect_fp_ops_term(r, out);
        }
        Formula::Not(inner) => collect_fp_ops_formula(inner, out),
        Formula::And(fs) | Formula::Or(fs) => {
            for s in fs {
                collect_fp_ops_formula(s, out);
            }
        }
        Formula::Implies(a, b) => {
            collect_fp_ops_formula(a, out);
            collect_fp_ops_formula(b, out);
        }
        _ => {}
    }
}

fn fmt_term_fp(t: &Term, names: &BTreeMap<String, String>) -> String {
    match t {
        Term::RealConst(f) => {
            if *f < 0.0 {
                format!("(fp.neg ((_ to_fp 11 53) RNE {}))", fmt_real_pos(f.abs()))
            } else {
                format!("((_ to_fp 11 53) RNE {})", fmt_real_pos(*f))
            }
        }
        Term::BoolConst(b) => if *b { "true".into() } else { "false".into() },
        Term::Var(n, _) => names.get(n).cloned().unwrap_or_else(|| sanitize_ident(n)),
        Term::Neg(a) => format!("(fp.neg {})", fmt_term_fp(a, names)),
        Term::Add(a, b) => format!("(fp.add RNE {} {})", fmt_term_fp(a, names), fmt_term_fp(b, names)),
        Term::Sub(a, b) => format!("(fp.sub RNE {} {})", fmt_term_fp(a, names), fmt_term_fp(b, names)),
        Term::Mul(a, b) => format!("(fp.mul RNE {} {})", fmt_term_fp(a, names), fmt_term_fp(b, names)),
        Term::Div(a, b) => format!("(fp.div RNE {} {})", fmt_term_fp(a, names), fmt_term_fp(b, names)),
        Term::App(name, args, _) => match name.as_str() {
            "sqrt" => format!("(fp.sqrt RNE {})", fmt_term_fp(&args[0], names)),
            "abs_f64" | "fabs" => format!("(fp.abs {})", fmt_term_fp(&args[0], names)),
            "min_f64" => format!("(fp.min {} {})", fmt_term_fp(&args[0], names), fmt_term_fp(&args[1], names)),
            "max_f64" => format!("(fp.max {} {})", fmt_term_fp(&args[0], names), fmt_term_fp(&args[1], names)),
            _ => "((_ to_fp 11 53) RNE 0.0)".into(),
        },
        Term::Ite(c, th, el) => format!(
            "(ite {} {} {})",
            fmt_formula_fp(c, names),
            fmt_term_fp(th, names),
            fmt_term_fp(el, names)
        ),
        _ => "((_ to_fp 11 53) RNE 0.0)".into(),
    }
}

fn fmt_formula_fp(f: &Formula, names: &BTreeMap<String, String>) -> String {
    match f {
        Formula::True => "true".into(),
        Formula::False => "false".into(),
        Formula::Var(n) => names.get(n).cloned().unwrap_or_else(|| sanitize_ident(n)),
        Formula::Cmp(op, l, r) => {
            if l.sort() == Sort::Bool || r.sort() == Sort::Bool {
                let ls = fmt_term_fp(l, names);
                let rs = fmt_term_fp(r, names);
                return match op {
                    CmpOp::Eq => format!("(= {} {})", ls, rs),
                    CmpOp::Ne => format!("(distinct {} {})", ls, rs),
                    _ => format!("(= {} {})", ls, rs),
                };
            }
            let ls = fmt_term_fp(l, names);
            let rs = fmt_term_fp(r, names);
            match op {
                CmpOp::Eq => format!("(fp.eq {} {})", ls, rs),
                CmpOp::Ne => format!("(not (fp.eq {} {}))", ls, rs),
                CmpOp::Lt => format!("(fp.lt {} {})", ls, rs),
                CmpOp::Le => format!("(fp.leq {} {})", ls, rs),
                CmpOp::Gt => format!("(fp.gt {} {})", ls, rs),
                CmpOp::Ge => format!("(fp.geq {} {})", ls, rs),
            }
        }
        Formula::Not(inner) => format!("(not {})", fmt_formula_fp(inner, names)),
        Formula::And(fs) => {
            if fs.is_empty() {
                "true".into()
            } else {
                let ps: Vec<String> = fs.iter().map(|x| fmt_formula_fp(x, names)).collect();
                format!("(and {})", ps.join(" "))
            }
        }
        Formula::Or(fs) => {
            if fs.is_empty() {
                "false".into()
            } else {
                let ps: Vec<String> = fs.iter().map(|x| fmt_formula_fp(x, names)).collect();
                format!("(or {})", ps.join(" "))
            }
        }
        Formula::Implies(a, b) => format!("(=> {} {})", fmt_formula_fp(a, names), fmt_formula_fp(b, names)),
    }
}

/// Emits an IEEE-754 `Float64` `QF_FP` SMT-LIB2 script for `--fp-strict` verification.
/// Returns `None` if the obligation has no `Real` terms, mixes `Int` terms, or calls
/// transcendental functions (`exp`, `log`, `sin`, `cos`, `tan`, `tanh`, `pow`).
pub fn emit_smtlib2_fp(ob: &Obligation) -> Option<(String, BTreeMap<String, String>)> {
    let (decls, _logic) = collect_decls_and_logic(ob);
    let has_real = decls.values().any(|s| *s == Sort::Real);
    let has_int = decls.values().any(|s| *s == Sort::Int);
    if !has_real || has_int {
        return None;
    }
    for f in ob.assumptions.iter().chain(std::iter::once(&ob.goal)) {
        if !formula_fp_supported(f) {
            return None;
        }
    }

    let mut name_map: BTreeMap<String, String> = BTreeMap::new();
    let mut rev_map: BTreeMap<String, String> = BTreeMap::new();
    let mut used: BTreeSet<String> = BTreeSet::new();
    for orig in decls.keys() {
        let base = sanitize_ident(orig);
        let mut sym = base.clone();
        let mut k = 1usize;
        while used.contains(&sym) {
            sym = format!("{}_{}", base, k);
            k += 1;
        }
        used.insert(sym.clone());
        name_map.insert(orig.clone(), sym.clone());
        rev_map.insert(sym, orig.clone());
    }

    let mut out = String::new();
    out.push_str(&format!("; Kolvyr v0.6 QF_FP IEEE-754 VC: {} ({})\n", ob.id, ob.description));
    out.push_str("(set-logic QF_FP)\n");
    out.push_str("(set-option :produce-models true)\n");

    let mut fp_vars: Vec<String> = Vec::new();
    for (orig, sort) in &decls {
        let sym = &name_map[orig];
        match sort {
            Sort::Real => {
                out.push_str(&format!("(declare-const {} Float64)\n", sym));
                fp_vars.push(sym.clone());
            }
            Sort::Bool => out.push_str(&format!("(declare-const {} Bool)\n", sym)),
            Sort::Int => return None,
        }
    }

    // Identify derived/output variables defined by `var == <compound_expr>` so we do NOT
    // erroneously assume outputs are finite (otherwise overflow-to-Inf cannot be caught!).
    let mut derived_vars: BTreeSet<String> = BTreeSet::new();
    for a in &ob.assumptions {
        if let Formula::Cmp(CmpOp::Eq, l, r) = a {
            if let Term::Var(n, Sort::Real) = l.as_ref() {
                if !matches!(r.as_ref(), Term::Var(_, _) | Term::RealConst(_)) || n == "r" || n == "out" || n == "_ret" {
                    derived_vars.insert(name_map[n].clone());
                }
            }
            if let Term::Var(n, Sort::Real) = r.as_ref() {
                if !matches!(l.as_ref(), Term::Var(_, _) | Term::RealConst(_)) || n == "r" || n == "out" || n == "_ret" {
                    derived_vars.insert(name_map[n].clone());
                }
            }
        }
    }

    // Match Kolvyr's FFI `isfinite` boundary guards on input Float64 variables only.
    for v in &fp_vars {
        if !derived_vars.contains(v) {
            out.push_str(&format!("(assert (not (fp.isNaN {})))\n", v));
            out.push_str(&format!("(assert (not (fp.isInfinite {})))\n", v));
        }
    }

    // Emit assumptions; use structural `=` for derived variable definitions so Z3 substitutes directly.
    let mut goal_ops: Vec<Term> = Vec::new();
    collect_fp_ops_formula(&ob.goal, &mut goal_ops);
    for a in &ob.assumptions {
        if let Formula::Cmp(CmpOp::Eq, l, r) = a {
            let l_is_derived = matches!(l.as_ref(), Term::Var(n, Sort::Real) if derived_vars.contains(&name_map[n]));
            let r_is_derived = matches!(r.as_ref(), Term::Var(n, Sort::Real) if derived_vars.contains(&name_map[n]));
            if l_is_derived || r_is_derived {
                out.push_str(&format!("(assert (= {} {}))\n", fmt_term_fp(l, &name_map), fmt_term_fp(r, &name_map)));
                continue;
            }
        }
        out.push_str(&format!("(assert {})\n", fmt_formula_fp(a, &name_map)));
    }

    let mut goal_conj: Vec<String> = Vec::new();
    let mut seen_fp: BTreeSet<String> = BTreeSet::new();
    for dv in &derived_vars {
        if seen_fp.insert(dv.clone()) {
            goal_conj.push(format!("(not (fp.isNaN {}))", dv));
            goal_conj.push(format!("(not (fp.isInfinite {}))", dv));
        }
    }
    for op in &goal_ops {
        let s = fmt_term_fp(op, &name_map);
        if seen_fp.insert(s.clone()) {
            goal_conj.push(format!("(not (fp.isNaN {}))", s));
            goal_conj.push(format!("(not (fp.isInfinite {}))", s));
        }
    }
    goal_conj.push(fmt_formula_fp(&ob.goal, &name_map));
    let full_goal = if goal_conj.len() == 1 {
        goal_conj.pop().unwrap()
    } else {
        format!("(and {})", goal_conj.join(" "))
    };
    out.push_str(&format!("(assert (not {}))\n", full_goal));
    out.push_str("(check-sat)\n");
    out.push_str("(get-model)\n");

    Some((out, rev_map))
}

pub fn run_z3_fp(ob: &Obligation) -> Option<ProofStatus> {
    let z3 = find_z3()?;
    let (script, rev_names) = emit_smtlib2_fp(ob)?;
    let mut child = Command::new(z3)
        .args(["-smt2", "-T:15", "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(script.as_bytes());
    }
    let out = child.wait_with_output().ok()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let parsed = parse_z3_output(&stdout, &rev_names);
    match parsed {
        ProofStatus::Proved { .. } => Some(ProofStatus::Proved { engine: "z3-qf_fp" }),
        ProofStatus::Disproved { counterexample, .. } => {
            Some(ProofStatus::Disproved { engine: "z3-qf_fp", counterexample })
        }
        ProofStatus::Unknown { .. } => None,
    }
}

/// Parses `z3 -smt2 -in` stdout (`unsat` -> Proved, `sat` + `(get-model)` -> Disproved with model).
pub fn parse_z3_output(stdout: &str, rev_names: &BTreeMap<String, String>) -> ProofStatus {
    let first = stdout
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty() && !l.starts_with(';'))
        .unwrap_or("");
    match first {
        "unsat" => ProofStatus::Proved { engine: "z3" },
        "sat" => {
            let model = parse_smt_model(stdout, rev_names);
            ProofStatus::Disproved {
                engine: "z3",
                counterexample: model,
            }
        }
        other => ProofStatus::Unknown {
            reason: if other.is_empty() {
                "empty z3 response".into()
            } else {
                format!("z3 returned `{}`", other)
            },
        },
    }
}

#[derive(Debug, Clone)]
enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

fn parse_sexprs(input: &str) -> Vec<SExpr> {
    let mut tokens: Vec<&str> = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b';' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                tokens.push("(");
                i += 1;
            }
            b')' => {
                tokens.push(")");
                i += 1;
            }
            _ => {
                let start = i;
                while i < bytes.len()
                    && !matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';')
                {
                    i += 1;
                }
                tokens.push(&input[start..i]);
            }
        }
    }
    let mut pos = 0;
    let mut out = Vec::new();
    while pos < tokens.len() {
        if let Some(sx) = parse_one_sexpr(&tokens, &mut pos) {
            out.push(sx);
        } else {
            break;
        }
    }
    out
}

fn parse_one_sexpr(tokens: &[&str], pos: &mut usize) -> Option<SExpr> {
    let tok = *tokens.get(*pos)?;
    *pos += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while *pos < tokens.len() && tokens[*pos] != ")" {
            if let Some(it) = parse_one_sexpr(tokens, pos) {
                items.push(it);
            } else {
                break;
            }
        }
        if *pos < tokens.len() && tokens[*pos] == ")" {
            *pos += 1;
        }
        Some(SExpr::List(items))
    } else if tok == ")" {
        None
    } else {
        Some(SExpr::Atom(tok.to_string()))
    }
}

fn parse_smt_model(stdout: &str, rev_names: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let exprs = parse_sexprs(stdout);
    for sx in exprs {
        if let SExpr::List(items) = sx {
            // (model (define-fun ...) ...) OR ((define-fun ...) ...)
            let defs: &[SExpr] = match items.first() {
                Some(SExpr::Atom(a)) if a == "model" => &items[1..],
                _ => &items[..],
            };
            for d in defs {
                if let SExpr::List(parts) = d {
                    if parts.len() == 5 {
                        if let (
                            SExpr::Atom(kw),
                            SExpr::Atom(sym),
                            SExpr::List(args),
                            _sort,
                            val,
                        ) = (&parts[0], &parts[1], &parts[2], &parts[3], &parts[4])
                        {
                            if kw == "define-fun" && args.is_empty() {
                                let orig = rev_names.get(sym).cloned().unwrap_or_else(|| sym.clone());
                                map.insert(orig, format_sexpr_val(val));
                            }
                        }
                    }
                }
            }
        }
    }
    map
}

fn parse_bv_atom(s: &str) -> Option<u64> {
    if let Some(bin) = s.strip_prefix("#b") {
        u64::from_str_radix(bin, 2).ok()
    } else if let Some(hex) = s.strip_prefix("#x") {
        u64::from_str_radix(hex, 16).ok()
    } else {
        None
    }
}

fn format_sexpr_val(sx: &SExpr) -> String {
    match sx {
        SExpr::Atom(a) => a.clone(),
        SExpr::List(parts) => match parts.as_slice() {
            [SExpr::Atom(kw), SExpr::Atom(s), SExpr::Atom(e), SExpr::Atom(m)] if kw == "fp" => {
                if let (Some(sb), Some(eb), Some(mb)) = (parse_bv_atom(s), parse_bv_atom(e), parse_bv_atom(m)) {
                    let bits = ((sb & 1) << 63) | ((eb & 0x7FF) << 52) | (mb & 0xF_FFFF_FFFF_FFFF);
                    let f = f64::from_bits(bits);
                    if f.is_nan() {
                        return "NaN".into();
                    }
                    if f.is_infinite() {
                        return if f.is_sign_positive() { "+Inf".into() } else { "-Inf".into() };
                    }
                    if f.abs() >= 1e6 || (f != 0.0 && f.abs() < 1e-4) {
                        return format!("{:.4e}", f);
                    }
                    return format!("{}", f);
                }
                format!("(fp {} {} {})", s, e, m)
            }
            [SExpr::Atom(us), SExpr::Atom(kind), SExpr::Atom(ew), SExpr::Atom(sw)]
                if us == "_" && ew == "11" && sw == "53" =>
            {
                match kind.as_str() {
                    "+zero" => "0.0".into(),
                    "-zero" => "-0.0".into(),
                    "+oo" => "+Inf".into(),
                    "-oo" => "-Inf".into(),
                    "NaN" => "NaN".into(),
                    _ => format!("(_ {} {} {})", kind, ew, sw),
                }
            }
            [SExpr::Atom(op), arg] if op == "-" => {
                let inner = format_sexpr_val(arg);
                if let Some(rest) = inner.strip_prefix('-') {
                    rest.to_string()
                } else {
                    format!("-{}", inner)
                }
            }
            [SExpr::Atom(op), a, b] if op == "/" => {
                let av = format_sexpr_val(a).parse::<f64>().ok();
                let bv = format_sexpr_val(b).parse::<f64>().ok();
                if let (Some(x), Some(y)) = (av, bv) {
                    if y != 0.0 {
                        let r = x / y;
                        return format!("{}", r);
                    }
                }
                format!("{}/{}", format_sexpr_val(a), format_sexpr_val(b))
            }
            _ => {
                let inner: Vec<String> = parts.iter().map(format_sexpr_val).collect();
                format!("({})", inner.join(" "))
            }
        },
    }
}
