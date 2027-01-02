//! Upgrade 4: AI Regression Proof-Lock (`kolvyr.lock.v1`) & GitHub PR Gate.
//!
//! Zero external crate dependencies.

use crate::agent_json::json_esc;
use crate::ast::{Item, Program};
use crate::cert;
use crate::mcp::{self, JsonVal};
use crate::mono;
use crate::parser;
use crate::sema::{self, CapabilityPolicy};
use crate::soa_opt;
use crate::spec;
use crate::verify::{self, VerifyOptions};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct LockPolicy {
    pub strict: bool,
    pub fp_strict: bool,
    pub require_pure: bool,
    pub deny_effects: BTreeSet<String>,
}

impl Default for LockPolicy {
    fn default() -> Self {
        Self {
            strict: true,
            fp_strict: false,
            require_pure: false,
            deny_effects: BTreeSet::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct LockedFn {
    pub name: String,
    pub pure: bool,
    pub export: bool,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub needs: Vec<String>,
    pub obligations_proved: usize,
    pub obligations_total: usize,
    pub contract_sha256: String,
}

#[derive(Debug, Clone)]
pub struct LockedFile {
    pub path: String,
    pub source_sha256: String,
    pub pure: bool,
    pub needs: Vec<String>,
    pub impure_builtins: Vec<String>,
    pub total_obligations: usize,
    pub proved_obligations: usize,
    pub functions: Vec<LockedFn>,
}

#[derive(Debug, Clone)]
pub struct LockFile {
    pub policy: LockPolicy,
    pub files: Vec<LockedFile>,
    pub lock_sha256: String,
}

#[derive(Debug, Clone)]
pub struct Regression {
    pub file: String,
    pub function: Option<String>,
    pub kind: &'static str,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct LockCheckReport {
    pub ok: bool,
    pub checked_files: usize,
    pub refactored_proved_files: Vec<String>,
    pub regressions: Vec<Regression>,
}

fn norm_path(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

fn norm_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn collect_dir_kvr(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory `{}`: {}", dir.display(), e))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {}", e))?;
        let p = entry.path();
        if p.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(name, "target" | ".git" | ".kolvyr_cache" | "node_modules") {
                continue;
            }
            collect_dir_kvr(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("kvr") {
            out.push(p);
        }
    }
    Ok(())
}

/// Accepts file or directory paths and returns sorted `*.kvr` files.
pub fn collect_kvr_paths(inputs: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    for inp in inputs {
        let p = PathBuf::from(inp);
        if !p.exists() {
            return Err(format!("path does not exist: `{}`", inp));
        }
        if p.is_dir() {
            collect_dir_kvr(&p, &mut out)?;
        } else {
            out.push(p);
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn extract_locked_fns(
    prog: &Program,
    caps: &sema::CapabilityReport,
    vr: &verify::VerifyReport,
) -> Vec<LockedFn> {
    let mut out = Vec::new();
    for item in &prog.items {
        let Item::Fn(f) = item else { continue };
        let fname = f.full_name();
        let reqs: Vec<String> = f.requires.iter().map(|e| norm_ws(&spec::format_expr(e))).collect();
        let enss: Vec<String> = f
            .ensures
            .iter()
            .map(|(b, e)| norm_ws(&format!("{} => {}", b, spec::format_expr(e))))
            .collect();
        let fc = caps.functions.iter().find(|c| c.name == fname);
        let pure = fc.map(|c| c.pure).unwrap_or(f.is_pure);
        let needs = fc.map(|c| c.needs.clone()).unwrap_or_else(|| f.needs.clone());
        let fr = vr.functions.iter().find(|r| r.name == fname);
        let ob_total = fr.map(|r| r.obligations.len()).unwrap_or(0);
        let ob_proved = fr
            .map(|r| {
                r.obligations
                    .iter()
                    .filter(|o| matches!(o.status, crate::smt::ProofStatus::Proved { .. }))
                    .count()
            })
            .unwrap_or(0);
        let mat = format!(
            "{}|{}|{}|{}|{}|{}",
            fname,
            pure,
            f.is_export,
            reqs.join(";"),
            enss.join(";"),
            needs.join(",")
        );
        let c_sha = cert::sha256_hex(mat.as_bytes());
        out.push(LockedFn {
            name: fname,
            pure,
            export: f.is_export,
            requires: reqs,
            ensures: enss,
            needs,
            obligations_proved: ob_proved,
            obligations_total: ob_total,
            contract_sha256: c_sha,
        });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

fn compute_lock_sha(policy: &LockPolicy, files: &[LockedFile]) -> String {
    let denied: Vec<&str> = policy.deny_effects.iter().map(|s| s.as_str()).collect();
    let mut mat = format!(
        "kolvyr.lock.v1|strict={}|fp_strict={}|pure={}|deny={}\n",
        policy.strict,
        policy.fp_strict,
        policy.require_pure,
        denied.join(",")
    );
    for f in files {
        mat.push_str(&format!("F|{}|{}|{}\n", f.path, f.source_sha256, f.pure));
        for func in &f.functions {
            mat.push_str(&format!("  fn|{}|{}\n", func.name, func.contract_sha256));
        }
    }
    cert::sha256_hex(mat.as_bytes())
}

fn analyze_single_source(
    label: &str,
    source: &str,
    policy: &LockPolicy,
) -> Result<LockedFile, String> {
    let mut prog = parser::parse(source).map_err(|ds| {
        ds.iter().map(|d| format!("[{}] {}", d.code, d.message)).collect::<Vec<_>>().join("; ")
    })?;
    mono::monomorphize(&mut prog);
    let cap_pol = CapabilityPolicy {
        require_pure: policy.require_pure,
        deny_effects: policy.deny_effects.clone(),
    };
    let env = sema::check_with_policy(&mut prog, &cap_pol).map_err(|ds| {
        ds.iter().map(|d| format!("[{}] {}", d.code, d.message)).collect::<Vec<_>>().join("; ")
    })?;
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program_with_opts(
        &prog,
        &env,
        VerifyOptions { strict: policy.strict, fp_strict: policy.fp_strict },
    );
    if vr.disproved > 0 || (policy.strict && vr.unknown > 0) {
        let msgs: Vec<String> = vr
            .diagnostics
            .iter()
            .map(|d| format!("[{}] {}", d.code, d.message))
            .collect();
        return Err(format!(
            "{} failed verification ({} disproved, {} unknown): {}",
            label,
            vr.disproved,
            vr.unknown,
            msgs.join("; ")
        ));
    }

    let functions = extract_locked_fns(&prog, &caps, &vr);
    Ok(LockedFile {
        path: label.to_string(),
        source_sha256: cert::sha256_hex(source.as_bytes()),
        pure: caps.pure,
        needs: caps.needs,
        impure_builtins: caps.impure_builtins,
        total_obligations: vr.total,
        proved_obligations: vr.proved,
        functions,
    })
}

pub fn generate_lock_from_sources(
    entries: &[(String, String)],
    policy: &LockPolicy,
) -> Result<LockFile, String> {
    if entries.is_empty() {
        return Err("no `.kvr` files provided for proof-lock".into());
    }
    let mut files = Vec::new();
    for (label, source) in entries {
        files.push(analyze_single_source(label, source, policy)?);
    }
    files.sort_by(|a, b| a.path.cmp(&b.path));
    let lock_sha256 = compute_lock_sha(policy, &files);
    Ok(LockFile { policy: policy.clone(), files, lock_sha256 })
}

pub fn generate_lock_from_paths(paths: &[PathBuf], policy: &LockPolicy) -> Result<LockFile, String> {
    let mut entries = Vec::new();
    for p in paths {
        let label = norm_path(p);
        let source = fs::read_to_string(p)
            .map_err(|e| format!("failed to read `{}`: {}", p.display(), e))?;
        entries.push((label, source));
    }
    generate_lock_from_sources(&entries, policy)
}

pub fn check_against_lock_sources(
    lock: &LockFile,
    current: &BTreeMap<String, String>,
) -> LockCheckReport {
    let mut regressions = Vec::new();
    let mut refactored = Vec::new();

    for locked_file in &lock.files {
        let Some(cur_src) = current.get(&locked_file.path) else {
            regressions.push(Regression {
                file: locked_file.path.clone(),
                function: None,
                kind: "MISSING_FILE",
                detail: format!("locked file `{}` was deleted or moved", locked_file.path),
            });
            continue;
        };

        let cur_sha = cert::sha256_hex(cur_src.as_bytes());
        let cur_file = match analyze_single_source(&locked_file.path, cur_src, &lock.policy) {
            Ok(cf) => cf,
            Err(err) => {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: None,
                    kind: "VERIFICATION_FAILED",
                    detail: err,
                });
                continue;
            }
        };

        let before_reg_len = regressions.len();

        // File-level capability escalation check
        if locked_file.pure && !cur_file.pure {
            regressions.push(Regression {
                file: locked_file.path.clone(),
                function: None,
                kind: "CAPABILITY_ESCALATION",
                detail: "file was locked pure=true but now contains side effects".into(),
            });
        }
        let locked_needs: BTreeSet<&str> = locked_file.needs.iter().map(|s| s.as_str()).collect();
        for n in &cur_file.needs {
            if !locked_needs.contains(n.as_str()) {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: None,
                    kind: "CAPABILITY_ESCALATION",
                    detail: format!("new capability `needs {{ {} }}` introduced", n),
                });
            }
        }
        let locked_imp: BTreeSet<&str> = locked_file.impure_builtins.iter().map(|s| s.as_str()).collect();
        for b in &cur_file.impure_builtins {
            if !locked_imp.contains(b.as_str()) {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: None,
                    kind: "CAPABILITY_ESCALATION",
                    detail: format!("new impure builtin `{}` introduced", b),
                });
            }
        }

        // Per-function contract & capability regression checks
        let cur_fn_map: BTreeMap<&str, &LockedFn> =
            cur_file.functions.iter().map(|f| (f.name.as_str(), f)).collect();
        for lf in &locked_file.functions {
            let Some(cf) = cur_fn_map.get(lf.name.as_str()) else {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: Some(lf.name.clone()),
                    kind: "FUNCTION_REMOVED",
                    detail: format!("locked function `{}` was removed", lf.name),
                });
                continue;
            };
            if lf.pure && !cf.pure {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: Some(lf.name.clone()),
                    kind: "CAPABILITY_ESCALATION",
                    detail: format!("function `{}` lost `pure` guarantee", lf.name),
                });
            }
            let cur_reqs: BTreeSet<&str> = cf.requires.iter().map(|s| s.as_str()).collect();
            let old_reqs: BTreeSet<&str> = lf.requires.iter().map(|s| s.as_str()).collect();
            if cur_reqs != old_reqs {
                regressions.push(Regression {
                    file: locked_file.path.clone(),
                    function: Some(lf.name.clone()),
                    kind: "REQUIRES_DRIFT",
                    detail: format!(
                        "preconditions changed on `{}` (old: [{}], new: [{}])",
                        lf.name,
                        lf.requires.join("; "),
                        cf.requires.join("; ")
                    ),
                });
            }
            let cur_enss: BTreeSet<&str> = cf.ensures.iter().map(|s| s.as_str()).collect();
            for old_e in &lf.ensures {
                if !cur_enss.contains(old_e.as_str()) {
                    regressions.push(Regression {
                        file: locked_file.path.clone(),
                        function: Some(lf.name.clone()),
                        kind: "ENSURES_REMOVED",
                        detail: format!(
                            "locked postcondition removed from `{}`: `{}`",
                            lf.name, old_e
                        ),
                    });
                }
            }
        }

        if regressions.len() == before_reg_len && cur_sha != locked_file.source_sha256 {
            refactored.push(locked_file.path.clone());
        }
    }

    let ok = regressions.is_empty();
    LockCheckReport {
        ok,
        checked_files: lock.files.len(),
        refactored_proved_files: refactored,
        regressions,
    }
}

pub fn check_against_lock_disk(lock: &LockFile) -> LockCheckReport {
    let mut current = BTreeMap::new();
    for f in &lock.files {
        if let Ok(src) = fs::read_to_string(&f.path) {
            current.insert(f.path.clone(), src);
        }
    }
    check_against_lock_sources(lock, &current)
}

// ---------------------------------------------------------------------------
// JSON serialization & parsing
// ---------------------------------------------------------------------------

pub fn render_lock_json(lf: &LockFile) -> String {
    let denied: Vec<String> = lf
        .policy
        .deny_effects
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    let mut files_json = Vec::new();
    for f in &lf.files {
        let f_needs: Vec<String> = f.needs.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
        let f_imp: Vec<String> = f
            .impure_builtins
            .iter()
            .map(|s| format!("\"{}\"", json_esc(s)))
            .collect();
        let mut fns_json = Vec::new();
        for func in &f.functions {
            let reqs: Vec<String> = func.requires.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
            let enss: Vec<String> = func.ensures.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
            let needs: Vec<String> = func.needs.iter().map(|s| format!("\"{}\"", json_esc(s))).collect();
            fns_json.push(format!(
                "        {{\"name\":\"{}\",\"pure\":{},\"export\":{},\"requires\":[{}],\"ensures\":[{}],\"needs\":[{}],\"obligations_proved\":{},\"obligations_total\":{},\"contract_sha256\":\"{}\"}}",
                json_esc(&func.name),
                func.pure,
                func.export,
                reqs.join(","),
                enss.join(","),
                needs.join(","),
                func.obligations_proved,
                func.obligations_total,
                func.contract_sha256
            ));
        }
        files_json.push(format!(
            "    {{\n      \"path\": \"{}\",\n      \"source_sha256\": \"{}\",\n      \"pure\": {},\n      \"needs\": [{}],\n      \"impure_builtins\": [{}],\n      \"total_obligations\": {},\n      \"proved_obligations\": {},\n      \"functions\": [\n{}\n      ]\n    }}",
            json_esc(&f.path),
            f.source_sha256,
            f.pure,
            f_needs.join(","),
            f_imp.join(","),
            f.total_obligations,
            f.proved_obligations,
            fns_json.join(",\n")
        ));
    }

    format!(
        "{{\n  \"schema\": \"kolvyr.lock.v1\",\n  \"kolvyr_version\": \"0.6.0\",\n  \"policy\": {{\"strict\":{},\"fp_strict\":{},\"require_pure\":{},\"deny_effects\":[{}]}},\n  \"files\": [\n{}\n  ],\n  \"lock_sha256\": \"{}\"\n}}\n",
        lf.policy.strict,
        lf.policy.fp_strict,
        lf.policy.require_pure,
        denied.join(","),
        files_json.join(",\n"),
        lf.lock_sha256
    )
}

fn str_vec(v: Option<&JsonVal>) -> Vec<String> {
    v.and_then(JsonVal::as_arr)
        .map(|arr| arr.iter().filter_map(|x| x.as_str().map(String::from)).collect())
        .unwrap_or_default()
}

pub fn parse_lock_json(json: &str) -> Result<LockFile, String> {
    let v = mcp::parse_json(json)?;
    let schema = v.get("schema").and_then(JsonVal::as_str).unwrap_or("");
    if schema != "kolvyr.lock.v1" {
        return Err(format!("expected schema `kolvyr.lock.v1`, got `{}`", schema));
    }
    let pol = v.get("policy");
    let deny_effects: BTreeSet<String> = str_vec(pol.and_then(|p| p.get("deny_effects")))
        .into_iter()
        .collect();
    let policy = LockPolicy {
        strict: pol.and_then(|p| p.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true),
        fp_strict: pol.and_then(|p| p.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false),
        require_pure: pol.and_then(|p| p.get("require_pure")).and_then(JsonVal::as_bool).unwrap_or(false),
        deny_effects,
    };
    let mut files = Vec::new();
    if let Some(farr) = v.get("files").and_then(JsonVal::as_arr) {
        for fv in farr {
            let mut functions = Vec::new();
            if let Some(fnarr) = fv.get("functions").and_then(JsonVal::as_arr) {
                for fnv in fnarr {
                    functions.push(LockedFn {
                        name: fnv.get("name").and_then(JsonVal::as_str).unwrap_or("").to_string(),
                        pure: fnv.get("pure").and_then(JsonVal::as_bool).unwrap_or(false),
                        export: fnv.get("export").and_then(JsonVal::as_bool).unwrap_or(false),
                        requires: str_vec(fnv.get("requires")),
                        ensures: str_vec(fnv.get("ensures")),
                        needs: str_vec(fnv.get("needs")),
                        obligations_proved: fnv.get("obligations_proved").and_then(JsonVal::as_u64).unwrap_or(0) as usize,
                        obligations_total: fnv.get("obligations_total").and_then(JsonVal::as_u64).unwrap_or(0) as usize,
                        contract_sha256: fnv.get("contract_sha256").and_then(JsonVal::as_str).unwrap_or("").to_string(),
                    });
                }
            }
            files.push(LockedFile {
                path: fv.get("path").and_then(JsonVal::as_str).unwrap_or("").to_string(),
                source_sha256: fv.get("source_sha256").and_then(JsonVal::as_str).unwrap_or("").to_string(),
                pure: fv.get("pure").and_then(JsonVal::as_bool).unwrap_or(false),
                needs: str_vec(fv.get("needs")),
                impure_builtins: str_vec(fv.get("impure_builtins")),
                total_obligations: fv.get("total_obligations").and_then(JsonVal::as_u64).unwrap_or(0) as usize,
                proved_obligations: fv.get("proved_obligations").and_then(JsonVal::as_u64).unwrap_or(0) as usize,
                functions,
            });
        }
    }
    let lock_sha256 = v.get("lock_sha256").and_then(JsonVal::as_str).unwrap_or("").to_string();
    Ok(LockFile { policy, files, lock_sha256 })
}

// ---------------------------------------------------------------------------
// Check report renderers
// ---------------------------------------------------------------------------

pub fn render_lock_check_human(rep: &LockCheckReport) -> String {
    let mut out = String::new();
    let badge = if rep.ok { "PASS" } else { "REGRESSION BLOCKED" };
    let _ = writeln!(out, "=== Kolvyr Proof-Lock Check: {} ===", badge);
    let _ = writeln!(out, "Checked files: {}", rep.checked_files);
    if !rep.refactored_proved_files.is_empty() {
        let _ = writeln!(
            out,
            "Safe refactors re-proved: {}",
            rep.refactored_proved_files.join(", ")
        );
    }
    for r in &rep.regressions {
        let fn_s = r.function.as_deref().unwrap_or("<file>");
        let _ = writeln!(out, "  [{}] {} ({}): {}", r.kind, r.file, fn_s, r.detail);
    }
    out
}

pub fn render_lock_check_markdown(rep: &LockCheckReport) -> String {
    let badge = if rep.ok {
        format!(
            "![Kolvyr Gate](https://img.shields.io/badge/Kolvyr_Proof_Lock-{}_Files_Verified-2ea44f)",
            rep.checked_files
        )
    } else {
        format!(
            "![Kolvyr Gate](https://img.shields.io/badge/Kolvyr_Proof_Lock-{}_Regressions-d73a49)",
            rep.regressions.len()
        )
    };
    let mut out = String::new();
    let _ = writeln!(out, "{}\n", badge);
    if rep.ok {
        let _ = writeln!(
            out,
            "| Status | Checked Files | Safe Refactors Re-Proved | Regressions |"
        );
        let _ = writeln!(out, "|---|---|---|---|");
        let _ = writeln!(
            out,
            "| **PASS** | `{}` | `{}` | `0` |",
            rep.checked_files,
            rep.refactored_proved_files.len()
        );
    } else {
        let _ = writeln!(out, "| Regression | File | Function | Detail |");
        let _ = writeln!(out, "|---|---|---|---|");
        for r in &rep.regressions {
            let fn_s = r.function.as_deref().unwrap_or("-");
            let _ = writeln!(
                out,
                "| `{}` | `{}` | `{}` | {} |",
                r.kind,
                r.file,
                fn_s,
                r.detail.replace('|', "\\|")
            );
        }
    }
    out
}

pub fn render_lock_check_json(rep: &LockCheckReport) -> String {
    let refac: Vec<String> = rep
        .refactored_proved_files
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    let regs: Vec<String> = rep
        .regressions
        .iter()
        .map(|r| {
            let fn_j = match &r.function {
                Some(f) => format!("\"{}\"", json_esc(f)),
                None => "null".into(),
            };
            format!(
                "    {{\"file\":\"{}\",\"function\":{},\"kind\":\"{}\",\"detail\":\"{}\"}}",
                json_esc(&r.file),
                fn_j,
                r.kind,
                json_esc(&r.detail)
            )
        })
        .collect();
    format!(
        "{{\n  \"command\": \"lock-check\",\n  \"ok\": {},\n  \"checked_files\": {},\n  \"refactored_proved_files\": [{}],\n  \"regressions\": [\n{}\n  ]\n}}\n",
        rep.ok,
        rep.checked_files,
        refac.join(","),
        regs.join(",\n")
    )
}
