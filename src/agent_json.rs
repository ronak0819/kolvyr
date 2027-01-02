use crate::sema::CapabilityReport;
use crate::smt::ProofStatus;
use crate::span::{Diagnostic, LineIndex, Severity};
use crate::verify::VerifyReport;

#[derive(Debug, Clone)]
pub struct BuildArtifacts {
    pub output: String,
    pub shared: bool,
    pub wasm: bool,
    pub header: Option<String>,
    pub python_wrapper: Option<String>,
    pub ts_wrapper: Option<String>,
    pub js_wrapper: Option<String>,
    pub wat: Option<String>,
    pub verified: bool,
    pub elided_fns: usize,
}

pub fn repair_hint_for_diagnostic(code: &str, message: &str) -> String {
    match code {
        "E0406" => {
            if message.contains("--require-pure") {
                "remove side-effecting calls/services (I/O, PRNG, clock, `needs`, `provide`) or drop `--require-pure`".into()
            } else {
                "remove calls to the forbidden capability or its transitive callees, or relax `--deny-effect`".into()
            }
        }
        "E0405" => "remove `needs`, `provide`, and impure builtins (I/O/PRNG/clock) from the `pure` function, or drop `pure`".into(),
        "E0401" => "add `needs { Service }` to the enclosing function signature or wrap the call in `provide { Layer } { ... }`".into(),
        "E0301" => "call `.clone()` on the owned value before moving it, or pass it by borrow instead of `move`".into(),
        "E0503" => "move `old(...)` inside an `ensures { ... }` postcondition clause".into(),
        "E0504" | "E0505" => "use `forall x in tbl: <bool_pred>` where `tbl` is a `Table<S>` or `Vec<T>`".into(),
        "E0506" => "ensure the loop `invariant { ... }` expression evaluates to `bool`".into(),
        "E0801" => "strengthen `requires` preconditions to exclude the counterexample, or fix the function body/return expression to satisfy `ensures`".into(),
        "E0802" => "guard the call with an `if` check matching the callee's `requires` clause, or strengthen the caller's `requires` (including `forall p in tbl: ...`)".into(),
        "E0803" => {
            let lower = message.to_lowercase();
            if lower.contains("division") || lower.contains("modulo") {
                "add `requires { denom != 0 }` (or `forall p in tbl: p.field > 0.0` for sweeps) or guard with `if denom != 0`".into()
            } else if lower.contains("bounds") {
                "use exclusive upper bound `0..v.len()` or add `requires { idx >= 0 }` and `requires { idx < v.len() }`".into()
            } else if lower.contains("sqrt") {
                "add `requires { x >= 0.0 }` or clamp with `max_f64(x, 0.0)` before calling `sqrt`".into()
            } else if lower.contains("log") {
                "add `requires { x > 0.0 }` or guard with `if x > 0.0` before calling `log`".into()
            } else if lower.contains("overflow") {
                "widen to `i64`/`f64` or add `requires` bounds keeping the arithmetic inside the target integer range".into()
            } else {
                "add a `requires` precondition or runtime guard eliminating the counterexample".into()
            }
        }
        "E0804" => "ensure the loop `invariant` holds on entry before the loop and remains true at the end of every iteration".into(),
        "E0901" => "use only FFI-safe types on `export fn` (scalars `i64`/`u64`/`i32`/`u32`/`f64`/`f32`/`bool`, numeric `Vec<T>`, or `Table<S>` of scalar `soa struct`), with no `needs`, receiver, or generics".into(),
        "E0601" => "change the struct declaration from `struct` to `soa struct` to use it with `Table<T>`".into(),
        "E0701" => "break the circular `import` cycle by extracting shared types/functions into a separate module".into(),
        "E0702" => "verify the relative module path in `import \"...\"` exists".into(),
        c if c.starts_with("E00") || c.starts_with("E01") => "fix the syntax error at the highlighted token location".into(),
        c if c.starts_with("E02") => "fix the type mismatch, missing symbol, or invalid operator at the highlighted location".into(),
        _ => "inspect the diagnostic message and highlighted source span".into(),
    }
}

pub fn render_capabilities_json(caps: &CapabilityReport) -> String {
    let needs_s: Vec<String> = caps.needs.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
    let imp_s: Vec<String> = caps.impure_builtins.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
    let mut fn_items = Vec::new();
    for fc in &caps.functions {
        let fn_needs: Vec<String> = fc.needs.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        let fn_imp: Vec<String> = fc.impure_builtins.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        fn_items.push(format!(
            "      {{ \"name\": \"{}\", \"pure\": {}, \"needs\": [{}], \"impure_builtins\": [{}] }}",
            json_esc(&fc.name),
            fc.pure,
            fn_needs.join(", "),
            fn_imp.join(", ")
        ));
    }
    if fn_items.is_empty() {
        format!(
            "{{ \"pure\": {}, \"needs\": [{}], \"impure_builtins\": [{}], \"functions\": [] }}",
            caps.pure,
            needs_s.join(", "),
            imp_s.join(", ")
        )
    } else {
        format!(
            "{{\n    \"pure\": {},\n    \"needs\": [{}],\n    \"impure_builtins\": [{}],\n    \"functions\": [\n{}\n    ]\n  }}",
            caps.pure,
            needs_s.join(", "),
            imp_s.join(", "),
            fn_items.join(",\n")
        )
    }
}

fn render_diagnostics_json(diags: &[Diagnostic], source: &str) -> String {
    let idx = LineIndex::new(source);
    if diags.is_empty() {
        return "[]".into();
    }
    let mut items = Vec::new();
    for d in diags {
        let (line, col) = idx.line_col(d.span.start);
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let hint = repair_hint_for_diagnostic(d.code, &d.message);
        let note_json = match &d.note {
            Some(n) => format!("\"{}\"", json_esc(n)),
            None => "null".into(),
        };
        items.push(format!(
            "    {{ \"severity\": \"{}\", \"code\": \"{}\", \"line\": {}, \"col\": {}, \"message\": \"{}\", \"note\": {}, \"repair_hint\": \"{}\" }}",
            sev,
            d.code,
            line,
            col,
            json_esc(&d.message),
            note_json,
            json_esc(&hint)
        ));
    }
    format!("[\n{}\n  ]", items.join(",\n"))
}

pub fn render_check_json(
    file: &str,
    source: &str,
    ok: bool,
    caps: Option<&CapabilityReport>,
    diags: &[Diagnostic],
    stats: Option<(usize, usize, usize, usize, usize)>,
) -> String {
    let caps_json = match caps {
        Some(c) => render_capabilities_json(c),
        None => "null".into(),
    };
    let stats_json = match stats {
        Some((structs, soa, fns, sweeps, fused)) => format!(
            "{{ \"structs\": {}, \"soa_tables\": {}, \"functions\": {}, \"sweeps\": {}, \"fused\": {} }}",
            structs, soa, fns, sweeps, fused
        ),
        None => "null".into(),
    };
    format!(
        "{{\n  \"command\": \"check\",\n  \"file\": \"{}\",\n  \"ok\": {},\n  \"stats\": {},\n  \"capabilities\": {},\n  \"diagnostics\": {}\n}}\n",
        json_esc(file),
        ok,
        stats_json,
        caps_json,
        render_diagnostics_json(diags, source)
    )
}

pub fn render_verify_json(
    report: &VerifyReport,
    caps: &CapabilityReport,
    file: &str,
    source: &str,
    strict: bool,
    extra_diags: &[Diagnostic],
) -> String {
    let idx = LineIndex::new(source);
    let mut all_diags = extra_diags.to_vec();
    all_diags.extend(report.diagnostics.iter().cloned());
    let has_policy_err = extra_diags.iter().any(|d| d.severity == Severity::Error);
    let ok = !has_policy_err && report.disproved == 0 && (!strict || report.unknown == 0);

    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"command\": \"verify\",\n");
    out.push_str(&format!("  \"file\": \"{}\",\n", json_esc(file)));
    out.push_str(&format!("  \"ok\": {},\n", ok));
    out.push_str(&format!("  \"strict\": {},\n", strict));
    out.push_str(&format!("  \"z3_available\": {},\n", report.z3_available));
    out.push_str(&format!("  \"elapsed_ms\": {:.3},\n", report.elapsed_ms));
    out.push_str(&format!("  \"capabilities\": {},\n", render_capabilities_json(caps)));
    out.push_str(&format!(
        "  \"summary\": {{ \"total\": {}, \"proved\": {}, \"disproved\": {}, \"unknown\": {} }},\n",
        report.total, report.proved, report.disproved, report.unknown
    ));
    out.push_str(&format!("  \"diagnostics\": {},\n", render_diagnostics_json(&all_diags, source)));
    out.push_str("  \"functions\": [\n");
    for (fi, fr) in report.functions.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"name\": \"{}\",\n", json_esc(&fr.name)));
        out.push_str(&format!("      \"verified\": {},\n", fr.verified));
        out.push_str("      \"obligations\": [\n");
        for (oi, obr) in fr.obligations.iter().enumerate() {
            let (line, col) = idx.line_col(obr.obligation.span.start);
            let (status_s, engine_s, cex_s, hint_s) = match &obr.status {
                ProofStatus::Proved { engine } => {
                    ("proved", (*engine).to_string(), "null".to_string(), "null".to_string())
                }
                ProofStatus::Disproved { engine, counterexample } => {
                    let kvs: Vec<String> = counterexample
                        .iter()
                        .map(|(k, v)| format!("\"{}\": \"{}\"", json_esc(k), json_esc(v)))
                        .collect();
                    let h = repair_hint_for_diagnostic(obr.obligation.kind.code(), &obr.obligation.description);
                    (
                        "disproved",
                        (*engine).to_string(),
                        format!("{{ {} }}", kvs.join(", ")),
                        format!("\"{}\"", json_esc(&h)),
                    )
                }
                ProofStatus::Unknown { reason } => {
                    let h = repair_hint_for_diagnostic(obr.obligation.kind.code(), &obr.obligation.description);
                    (
                        "unknown",
                        json_esc(reason),
                        "null".to_string(),
                        format!("\"{}\"", json_esc(&h)),
                    )
                }
            };
            let comma = if oi + 1 < fr.obligations.len() { "," } else { "" };
            out.push_str(&format!(
                "        {{ \"id\": \"{}\", \"kind\": \"{}\", \"code\": \"{}\", \"line\": {}, \"col\": {}, \"status\": \"{}\", \"engine\": \"{}\", \"description\": \"{}\", \"counterexample\": {}, \"repair_hint\": {} }}{}\n",
                json_esc(&obr.obligation.id),
                obr.obligation.kind.label(),
                obr.obligation.kind.code(),
                line,
                col,
                status_s,
                json_esc(&engine_s),
                json_esc(&obr.obligation.description),
                cex_s,
                hint_s,
                comma
            ));
        }
        let fcomma = if fi + 1 < report.functions.len() { "," } else { "" };
        out.push_str(&format!("      ]\n    }}{}\n", fcomma));
    }
    out.push_str("  ]\n}\n");
    out
}

pub fn render_build_json(
    file: &str,
    source: &str,
    ok: bool,
    artifacts: Option<&BuildArtifacts>,
    caps: Option<&CapabilityReport>,
    diags: &[Diagnostic],
) -> String {
    let art_json = match artifacts {
        Some(a) => {
            let h = match &a.header {
                Some(p) => format!("\"{}\"", json_esc(p)),
                None => "null".into(),
            };
            let py = match &a.python_wrapper {
                Some(p) => format!("\"{}\"", json_esc(p)),
                None => "null".into(),
            };
            let ts = match &a.ts_wrapper {
                Some(p) => format!("\"{}\"", json_esc(p)),
                None => "null".into(),
            };
            let js = match &a.js_wrapper {
                Some(p) => format!("\"{}\"", json_esc(p)),
                None => "null".into(),
            };
            let wat = match &a.wat {
                Some(p) => format!("\"{}\"", json_esc(p)),
                None => "null".into(),
            };
            format!(
                "{{ \"output\": \"{}\", \"shared\": {}, \"wasm\": {}, \"header\": {}, \"python_wrapper\": {}, \"ts_wrapper\": {}, \"js_wrapper\": {}, \"wat\": {}, \"verified\": {}, \"elided_fns\": {} }}",
                json_esc(&a.output),
                a.shared,
                a.wasm,
                h,
                py,
                ts,
                js,
                wat,
                a.verified,
                a.elided_fns
            )
        }
        None => "null".into(),
    };
    let caps_json = match caps {
        Some(c) => render_capabilities_json(c),
        None => "null".into(),
    };
    format!(
        "{{\n  \"command\": \"build\",\n  \"file\": \"{}\",\n  \"ok\": {},\n  \"artifacts\": {},\n  \"capabilities\": {},\n  \"diagnostics\": {}\n}}\n",
        json_esc(file),
        ok,
        art_json,
        caps_json,
        render_diagnostics_json(diags, source)
    )
}

pub fn json_esc(s: &str) -> String {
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
