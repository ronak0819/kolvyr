mod agent_json;
mod ast;
mod cert;
mod cloud;
mod codegen;
mod cuda_gen;
mod ffi_gen;
mod lexer;
mod loader;
mod lock;
mod mcp;
mod mono;
mod parser;
mod sema;
mod smt;
mod soa_opt;
mod span;
mod spec;
mod toolchain;
mod verify;
mod wasm_gen;

#[cfg(test)]
mod tests;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(1);
    }

    let res = match args[1].as_str() {
        "new" => cmd_new(&args[2..]),
        "check" => cmd_check(&args[2..]),
        "verify" => cmd_verify(&args[2..]),
        "certify" => cmd_certify(&args[2..]),
        "spec" => cmd_spec(&args[2..]),
        "explain" => cmd_explain(&args[2..]),
        "lock" => cmd_lock(&args[2..]),
        "serve" => cmd_serve(&args[2..]),
        "inspect" => cmd_inspect(&args[2..]),
        "emit-c" => cmd_emit_c(&args[2..]),
        "emit-cuda" => cmd_emit_cuda(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "run" => cmd_run(&args[2..], false),
        "test" => cmd_test(&args[2..]),
        "bench" => cmd_run(&args[2..], true),
        "mcp" => mcp::run_mcp_server(),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        "-V" | "--version" => {
            println!("kolvyr 0.6.0 (Proof-Lock PR Gate + Cloud API + IEEE-754 QF_FP + Spec Synthesizer + 5-Line Proof Receipt + WebAssembly/TS + MCP Server + Python @kolvyr.shield)");
            Ok(())
        }
        other => Err(format!("unknown command `{}`. Run `kolvyr --help` for usage.", other)),
    };

    if let Err(err) = res {
        eprintln!("{}", err);
        process::exit(1);
    }
}

fn print_usage() {
    println!(
        r#"Kolvyr 0.6.0 — Verified, Sandboxed AVX2/OpenMP/CUDA/Wasm Shield for AI Agents & Vibe Coders

USAGE:
    kolvyr <COMMAND> [OPTIONS]

COMMANDS:
    new <dir>                          Create a new Kolvyr starter project
    check <file.kvr> [--deny-effect S] [--require-pure] [--json]
                                       Type, effect, capability-policy, ownership & contract check
    verify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [--json]
                                       Prove contracts, bounds, div-by-zero & math domains (optional QF_FP)
    certify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [-o out.proof.json] [--artifact bin]
                                       Emit SHA-256 verifiable proof certificate (*.proof.json)
    spec <file.kvr> [--rule "..."] [--apply] [-o out.kvr] [--json]
                                       Synthesize contracts/invariants from code & plain-English rules
    explain <file.kvr|proof.json> [--strict] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]
                                       Emit 5-line Proof Receipt or GitHub PR verification badge
    lock <paths...> [--lockfile kolvyr.lock.json] [--check] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]
                                       Generate or check AI regression proof-lock manifest (PR Gate)
    serve [--host 127.0.0.1] [--port 8080]
                                       Start zero-dependency HTTP/1.1 Cloud Compile & Proof API server
    inspect <file.kvr>                 Show SoA layouts, hot-column pruning & sweep fusion
    emit-c <file.kvr> [--verified-elide-checks]
                                       Print generated C11/SIMD/BLAS/OpenMP source
    emit-cuda <file.kvr> [-o out.cu]   Generate standalone CUDA/cuBLAS (.cu) kernels
    build <file.kvr> [-o out] [flags]  Compile binary, shared library, or WebAssembly module:
                                       --release, --vec-report, --cuda, --verified-elide-checks,
                                       --shared, --verified, --fp-strict, --emit-python,
                                       --wasm, --emit-ts, --emit-wat, --cloud URL,
                                       --deny-effect S, --require-pure, --json
    run <file.kvr> [--release] [--verified-elide-checks]
                                       Compile and run a Kolvyr program
    test <file.kvr>                    Compile and run all `test "..."` blocks
    bench <file.kvr> [--verified-elide-checks]
                                       Compile with --release and execute benchmark
    mcp                                Start zero-dependency MCP JSON-RPC 2.0 stdio server (9 tools)"#
    );
}

fn load_and_compile(
    file: &str,
    test_mode: bool,
    elide_verified: bool,
) -> Result<(String, sema::TypeEnv, soa_opt::InspectReport, String, String), String> {
    let (mut program, source) = loader::load_program(Path::new(file))?;
    mono::monomorphize(&mut program);
    let env = sema::check(&mut program)
        .map_err(|ds| span::render_diagnostics(&ds, file, &source))?;
    let report = soa_opt::optimize_and_plan(&mut program, &env);
    let verified_fns = if elide_verified {
        let vr = verify::verify_program(&program, &env, false);
        verify::verified_fn_set(&vr)
    } else {
        std::collections::BTreeSet::new()
    };
    let opts = codegen::CodegenOptions {
        test_mode,
        elide_verified,
        verified_fns,
        shared_lib: false,
    };
    let c_code = codegen::emit_c_with_opts(&program, &env, &opts);
    let cuda_code = cuda_gen::emit_cuda(&program, &env);
    Ok((source, env, report, c_code, cuda_code))
}

fn cmd_new(args: &[String]) -> Result<(), String> {
    let dir = args.first().ok_or("usage: kolvyr new <dir>")?;
    let path = Path::new(dir);
    fs::create_dir_all(path).map_err(|e| format!("failed to create `{}`: {}", dir, e))?;
    let main_kvr = path.join("main.kvr");
    let template = r#"// Welcome to Kolvyr 0.3!
// Verify: kolvyr verify main.kvr --strict --require-pure
// Run:    kolvyr run --release --verified-elide-checks main.kvr

soa struct Particle {
    x: f64
    vx: f64
    fx: f64
    mass: f64
}

export pure fn step(mut pts: Table<Particle>, dt: f64)
    requires { dt > 0.0 }
    requires { forall p in pts: p.mass > 0.0 }
{
    sweep parallel p in pts {
        p.vx += (p.fx / p.mass) * dt
        p.x += p.vx * dt
    }
}

fn main() {
    let pts = Table.with_capacity<Particle>(1024)
    for i in 0..1024 {
        pts.push(Particle { x: to_f64(i), vx: 0.0, fx: 2.0, mass: 1.0 })
    }
    step(mut pts, 0.5)
    let total = sweep parallel p in pts reduce sum { p.x }
    println("Kolvyr 0.3 verified! sum = ${total}")
}
"#;
    fs::write(&main_kvr, template).map_err(|e| format!("failed to write `{}`: {}", main_kvr.display(), e))?;
    println!("Created Kolvyr project in `{}`", path.display());
    println!("  Next: kolvyr run {}", main_kvr.display());
    Ok(())
}

fn cmd_check(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut json = false;
    let mut policy = sema::CapabilityPolicy::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json = true,
            "--require-pure" => policy.require_pure = true,
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr check <file.kvr> [--deny-effect S] [--require-pure] [--json]")?;
    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    match sema::check_with_policy(&mut program, &policy) {
        Ok(env) => {
            let report = soa_opt::optimize_and_plan(&mut program, &env);
            let caps = sema::analyze_capabilities(&program, &env);
            if json {
                print!(
                    "{}",
                    agent_json::render_check_json(
                        &file,
                        &source,
                        true,
                        Some(&caps),
                        &[],
                        Some((
                            env.structs.len(),
                            report.soa_structs.len(),
                            env.functions.len(),
                            report.sweeps.len(),
                            report.fused_count
                        ))
                    )
                );
            } else {
                println!(
                    "OK: `{}` checked cleanly ({} struct(s), {} SoA table(s), {} function(s), {} sweep(s), {} fused, pure={}).",
                    file,
                    env.structs.len(),
                    report.soa_structs.len(),
                    env.functions.len(),
                    report.sweeps.len(),
                    report.fused_count,
                    caps.pure
                );
            }
            Ok(())
        }
        Err(ds) => {
            if json {
                print!("{}", agent_json::render_check_json(&file, &source, false, None, &ds, None));
                process::exit(1);
            } else {
                Err(span::render_diagnostics(&ds, &file, &source))
            }
        }
    }
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut strict = false;
    let mut fp_strict = false;
    let mut json = false;
    let mut cloud_url: Option<String> = None;
    let mut policy = sema::CapabilityPolicy::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--strict" => strict = true,
            "--fp-strict" => fp_strict = true,
            "--json" => json = true,
            "--require-pure" => policy.require_pure = true,
            "--cloud" => {
                i += 1;
                cloud_url = Some(args.get(i).ok_or("missing URL after `--cloud`")?.clone());
            }
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr verify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [--json]")?;
    if let Some(url) = cloud_url {
        let source = fs::read_to_string(&file).map_err(|e| format!("failed to read `{}`: {}", file, e))?;
        let denied: Vec<String> = policy.deny_effects.iter().map(|s| format!("\"{}\"", agent_json::json_esc(s))).collect();
        let payload = format!(
            "{{\"code\":\"{}\",\"strict\":{},\"fp_strict\":{},\"require_pure\":{},\"deny_effects\":[{}]}}",
            agent_json::json_esc(&source), strict, fp_strict, policy.require_pure, denied.join(",")
        );
        let (status, resp) = cloud::cloud_post_json(&url, "/v1/verify", &payload)?;
        print!("{}", resp);
        if status >= 400 { process::exit(1); }
        return Ok(());
    }
    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            if json {
                print!("{}", agent_json::render_check_json(&file, &source, false, None, &ds, None));
                process::exit(1);
            } else {
                return Err(span::render_diagnostics(&ds, &file, &source));
            }
        }
    };
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });

    if json {
        print!("{}", agent_json::render_verify_json(&vr, &caps, &file, &source, strict, &[]));
    } else {
        println!(
            "=== Kolvyr v0.3 Formal Verification Report: {} ===",
            file
        );
        println!(
            "Engines: symbolic prover (built-in) | Z3 SMT-LIB2: {} | pure={}",
            if vr.z3_available { "available" } else { "not installed (symbolic-only)" },
            caps.pure
        );
        println!();
        for fr in &vr.functions {
            let badge = if fr.verified { "VERIFIED" } else { "FAILED  " };
            let proved_cnt = fr
                .obligations
                .iter()
                .filter(|o| matches!(o.status, smt::ProofStatus::Proved { .. }))
                .count();
            println!(
                "  [{}] {} ({}/{} obligations proved)",
                badge,
                fr.name,
                proved_cnt,
                fr.obligations.len()
            );
        }
        println!(
            "\nSummary: {} total, {} proved, {} disproved, {} unknown ({:.2} ms)",
            vr.total, vr.proved, vr.disproved, vr.unknown, vr.elapsed_ms
        );
        if !vr.diagnostics.is_empty() {
            eprintln!();
            eprint!("{}", span::render_diagnostics(&vr.diagnostics, &file, &source));
        }
    }

    let has_err = vr.disproved > 0 || (strict && vr.unknown > 0);
    if has_err {
        process::exit(1);
    }
    Ok(())
}

fn cmd_certify(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut strict = false;
    let mut fp_strict = false;
    let mut cloud_url: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut artifact_path: Option<PathBuf> = None;
    let mut policy = sema::CapabilityPolicy::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--strict" => strict = true,
            "--fp-strict" => fp_strict = true,
            "--require-pure" => policy.require_pure = true,
            "--cloud" => {
                i += 1;
                cloud_url = Some(args.get(i).ok_or("missing URL after `--cloud`")?.clone());
            }
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            "-o" => {
                i += 1;
                let o = args.get(i).ok_or("missing path after `-o`")?;
                out_path = Some(PathBuf::from(o));
            }
            "--artifact" => {
                i += 1;
                let a = args.get(i).ok_or("missing path after `--artifact`")?;
                artifact_path = Some(PathBuf::from(a));
            }
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr certify <file.kvr> [--strict] [--fp-strict] [--cloud URL] [--deny-effect S] [--require-pure] [-o out.proof.json] [--artifact bin]")?;
    if let Some(url) = cloud_url {
        let source = fs::read_to_string(&file).map_err(|e| format!("failed to read `{}`: {}", file, e))?;
        let denied: Vec<String> = policy.deny_effects.iter().map(|s| format!("\"{}\"", agent_json::json_esc(s))).collect();
        let payload = format!(
            "{{\"code\":\"{}\",\"strict\":{},\"fp_strict\":{},\"require_pure\":{},\"deny_effects\":[{}]}}",
            agent_json::json_esc(&source), strict, fp_strict, policy.require_pure, denied.join(",")
        );
        let (status, resp) = cloud::cloud_post_json(&url, "/v1/certify", &payload)?;
        if status >= 400 {
            eprint!("{}", resp);
            process::exit(1);
        }
        if let Some(op) = out_path {
            fs::write(&op, &resp).map_err(|e| format!("failed to write `{}`: {}", op.display(), e))?;
            println!("Certified (cloud) `{}` -> `{}`", file, op.display());
        } else {
            print!("{}", resp);
        }
        return Ok(());
    }
    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    let env = sema::check_with_policy(&mut program, &policy)
        .map_err(|ds| span::render_diagnostics(&ds, &file, &source))?;
    let soa_report = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });

    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        let rendered = span::render_diagnostics(&vr.diagnostics, &file, &source);
        return Err(format!(
            "certification refused: {} disproved, {} unknown obligation(s).\n{}",
            vr.disproved, vr.unknown, rendered
        ));
    }

    let c_code = codegen::emit_c_with_opts(
        &program,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(&vr),
            shared_lib: false,
        },
    );
    let cuda_code = cuda_gen::emit_cuda(&program, &env);
    let binary_sha256 = if let Some(ap) = artifact_path {
        let bytes = fs::read(&ap).map_err(|e| format!("failed to read artifact `{}`: {}", ap.display(), e))?;
        Some(cert::sha256_hex(&bytes))
    } else {
        None
    };

    let cert_json = cert::build_certificate_json(
        &file,
        &source,
        &c_code,
        &cuda_code,
        &program,
        &vr,
        &caps,
        &soa_report,
        &cert::CertOptions {
            strict,
            fp_strict,
            policy,
            binary_sha256,
        },
    );

    if let Some(op) = out_path {
        fs::write(&op, &cert_json).map_err(|e| format!("failed to write `{}`: {}", op.display(), e))?;
        println!(
            "Certified `{}` -> `{}` ({}/{} proved, pure={}, {:.2} ms)",
            file,
            op.display(),
            vr.proved,
            vr.total,
            caps.pure,
            vr.elapsed_ms
        );
    } else {
        print!("{}", cert_json);
    }
    Ok(())
}

fn cmd_spec(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut rules: Vec<String> = Vec::new();
    let mut apply = false;
    let mut out_path: Option<PathBuf> = None;
    let mut json = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--rule" => {
                i += 1;
                let r = args.get(i).ok_or("missing rule text after `--rule`")?;
                rules.push(r.clone());
            }
            "--apply" => apply = true,
            "-o" => {
                i += 1;
                let o = args.get(i).ok_or("missing path after `-o`")?;
                out_path = Some(PathBuf::from(o));
            }
            "--json" => json = true,
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr spec <file.kvr> [--rule \"...\"] [--apply] [-o out.kvr] [--json]")?;
    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    let env = sema::check(&mut program)
        .map_err(|ds| span::render_diagnostics(&ds, &file, &source))?;
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let rep = spec::synthesize_spec(&file, &source, &program, &env, &caps, &rules);

    if let Some(op) = &out_path {
        fs::write(op, &rep.patched_source)
            .map_err(|e| format!("failed to write `{}`: {}", op.display(), e))?;
    } else if apply {
        fs::write(&file, &rep.patched_source)
            .map_err(|e| format!("failed to write `{}`: {}", file, e))?;
    }

    if json {
        print!("{}", spec::render_spec_json(&rep));
    } else {
        print!("{}", spec::render_spec_human(&rep));
        if let Some(op) = out_path {
            println!("\nPatched source written to `{}`", op.display());
        } else if apply {
            println!("\nPatched `{}` in place.", file);
        }
    }
    Ok(())
}

fn cmd_explain(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut strict = false;
    let mut fp_strict = false;
    let mut markdown = false;
    let mut json = false;
    let mut policy = sema::CapabilityPolicy::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--strict" => strict = true,
            "--fp-strict" => fp_strict = true,
            "--markdown" | "--pr-badge" => markdown = true,
            "--json" => json = true,
            "--require-pure" => policy.require_pure = true,
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr explain <file.kvr|proof.json> [--strict] [--fp-strict] [--deny-effect S] [--require-pure] [--markdown] [--json]")?;

    let rep = if file.ends_with(".json") {
        let content = fs::read_to_string(&file).map_err(|e| format!("failed to read `{}`: {}", file, e))?;
        spec::explain_cert_json(&content)?
    } else {
        let (mut program, source) = loader::load_program(Path::new(&file))?;
        mono::monomorphize(&mut program);
        let env = sema::check_with_policy(&mut program, &policy)
            .map_err(|ds| span::render_diagnostics(&ds, &file, &source))?;
        let soa = soa_opt::optimize_and_plan(&mut program, &env);
        let caps = sema::analyze_capabilities(&program, &env);
        let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
        spec::explain_program(&file, &source, &program, &env, &vr, &caps, &soa, strict, fp_strict, &policy)
    };

    if json {
        print!("{}", spec::render_explain_json(&rep));
    } else if markdown {
        print!("{}", spec::render_explain_markdown(&rep));
    } else {
        print!("{}", spec::render_explain_receipt(&rep));
    }
    if !rep.certified {
        process::exit(1);
    }
    Ok(())
}

fn cmd_lock(args: &[String]) -> Result<(), String> {
    let mut inputs: Vec<String> = Vec::new();
    let mut lockfile = PathBuf::from("kolvyr.lock.json");
    let mut check_mode = false;
    let mut markdown = false;
    let mut json = false;
    let mut policy = lock::LockPolicy::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lockfile" => {
                i += 1;
                lockfile = PathBuf::from(args.get(i).ok_or("missing path after `--lockfile`")?);
            }
            "--check" => check_mode = true,
            "--markdown" | "--pr-badge" => markdown = true,
            "--json" => json = true,
            "--strict" => policy.strict = true,
            "--no-strict" => policy.strict = false,
            "--fp-strict" => policy.fp_strict = true,
            "--require-pure" => policy.require_pure = true,
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => inputs.push(x.to_string()),
        }
        i += 1;
    }

    if check_mode {
        let content = fs::read_to_string(&lockfile)
            .map_err(|e| format!("failed to read lockfile `{}`: {}", lockfile.display(), e))?;
        let lf = lock::parse_lock_json(&content)?;
        let rep = lock::check_against_lock_disk(&lf);
        if json {
            print!("{}", lock::render_lock_check_json(&rep));
        } else if markdown {
            print!("{}", lock::render_lock_check_markdown(&rep));
        } else {
            print!("{}", lock::render_lock_check_human(&rep));
        }
        if !rep.ok {
            process::exit(1);
        }
        return Ok(());
    }

    if inputs.is_empty() {
        return Err("usage: kolvyr lock <paths...> [--lockfile kolvyr.lock.json] [--fp-strict] [--deny-effect S] [--require-pure]".into());
    }
    let paths = lock::collect_kvr_paths(&inputs)?;
    let lf = lock::generate_lock_from_paths(&paths, &policy)?;
    let out = lock::render_lock_json(&lf);
    if let Some(parent) = lockfile.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| format!("failed to create `{}`: {}", parent.display(), e))?;
    }
    fs::write(&lockfile, &out)
        .map_err(|e| format!("failed to write `{}`: {}", lockfile.display(), e))?;
    if json {
        print!("{}", out);
    } else {
        println!(
            "Locked {} file(s) -> `{}` (lock_sha256: {}...)",
            lf.files.len(),
            lockfile.display(),
            &lf.lock_sha256[..16]
        );
    }
    Ok(())
}

fn cmd_serve(args: &[String]) -> Result<(), String> {
    let mut host = "127.0.0.1".to_string();
    let mut port: u16 = 8080;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--host" => {
                i += 1;
                host = args.get(i).ok_or("missing host after `--host`")?.clone();
            }
            "--port" => {
                i += 1;
                let p = args.get(i).ok_or("missing port after `--port`")?;
                port = p.parse::<u16>().map_err(|_| format!("invalid port `{}`", p))?;
            }
            x => return Err(format!("unknown flag `{}`", x)),
        }
        i += 1;
    }
    cloud::run_serve(&host, port)
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let file = args.first().ok_or("usage: kolvyr inspect <file.kvr>")?;
    let (_, _, report, _, _) = load_and_compile(file, false, false)?;
    println!("=== Kolvyr SoA & Sweep Optimization Report: {} ===\n", file);

    if report.soa_structs.is_empty() {
        println!("No `soa struct` declarations found.");
    } else {
        println!("SoA Columnar Layouts ({}):", report.soa_structs.len());
        for s in &report.soa_structs {
            println!("  soa struct {}  [{} columns, AoS row = {} B, column alignment = 64 B]", s.name, s.field_count, s.aos_row_bytes);
            let cols: Vec<String> = s.columns.iter().map(|(n, t, sz)| format!("{}:{}({}B)", n, t, sz)).collect();
            println!("    columns: {}", cols.join(", "));
        }
        println!();
    }

    if report.sweeps.is_empty() {
        println!("No `sweep` pipelines found.");
    } else {
        println!("Sweep Pipelines ({} total, {} fused multi-stage):", report.sweeps.len(), report.fused_count);
        for (idx, sw) in report.sweeps.iter().enumerate() {
            let p = &sw.plan;
            let hot: Vec<&str> = p.hot_cols.iter().map(|s| s.as_str()).collect();
            let cold: Vec<&str> = p.cold_cols.iter().map(|s| s.as_str()).collect();
            println!("  [{}] {} in `{}` on Table<{}>", idx + 1, sw.kind, sw.location, p.table_struct);
            println!("      mode:      {} | fused stages: {}", if p.parallel { "parallel (OpenMP + SIMD)" } else { "single-thread (SIMD)" }, p.fused_count);
            println!("      hot cols:  [{}] ({} B/row)", hot.join(", "), p.hot_bytes_per_row);
            println!("      cold cols: [{}] (SKIPPED — {:.1}% memory bandwidth saved vs AoS {} B/row)", cold.join(", "), p.bandwidth_saved_pct, p.aos_row_bytes);
            println!("      SIMD:      {} ({})", if p.simd_vectorizable { "YES" } else { "NO" }, p.simd_reason);
            if p.branchless_mask {
                println!("      predication: branchless masked arithmetic enabled");
            }
        }
    }
    Ok(())
}

fn cmd_emit_c(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut elide_verified = false;
    for a in args {
        match a.as_str() {
            "--verified-elide-checks" => elide_verified = true,
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
    }
    let file = file.ok_or("usage: kolvyr emit-c <file.kvr> [--verified-elide-checks]")?;
    let (_, _, _, c_code, _) = load_and_compile(&file, false, elide_verified)?;
    print!("{}", c_code);
    Ok(())
}

fn cmd_emit_cuda(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).ok_or("missing path after `-o`")?));
            }
            a if a.starts_with('-') => return Err(format!("unknown flag `{}`", a)),
            a => file = Some(a.to_string()),
        }
        i += 1;
    }
    let file = file.ok_or("usage: kolvyr emit-cuda <file.kvr> [-o out.cu]")?;
    let (_, _, _, _, cuda_code) = load_and_compile(&file, false, false)?;
    if let Some(op) = out_path {
        fs::write(&op, &cuda_code).map_err(|e| format!("failed to write `{}`: {}", op.display(), e))?;
        println!("Emitted CUDA/cuBLAS source to `{}`", op.display());
    } else {
        print!("{}", cuda_code);
    }
    Ok(())
}

fn cmd_build(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut release = false;
    let mut vec_report = false;
    let mut cuda = false;
    let mut elide_verified = false;
    let mut shared = false;
    let mut wasm = false;
    let mut emit_ts = false;
    let mut emit_wat = false;
    let mut require_verified = false;
    let mut fp_strict = false;
    let mut emit_python = false;
    let mut cloud_url: Option<String> = None;
    let mut json = false;
    let mut policy = sema::CapabilityPolicy::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => {
                i += 1;
                let o = args.get(i).ok_or("missing path after `-o`")?;
                out_path = Some(PathBuf::from(o));
            }
            "--release" => release = true,
            "--vec-report" => vec_report = true,
            "--cuda" => cuda = true,
            "--verified-elide-checks" => elide_verified = true,
            "--shared" => shared = true,
            "--wasm" => wasm = true,
            "--emit-ts" => emit_ts = true,
            "--emit-wat" => emit_wat = true,
            "--fp-strict" => fp_strict = true,
            "--cloud" => {
                i += 1;
                cloud_url = Some(args.get(i).ok_or("missing URL after `--cloud`")?.clone());
            }
            "--verified" => {
                require_verified = true;
                elide_verified = true;
            }
            "--emit-python" => emit_python = true,
            "--json" => json = true,
            "--require-pure" => policy.require_pure = true,
            "--deny-effect" => {
                i += 1;
                let svc = args.get(i).ok_or("missing service name after `--deny-effect`")?;
                policy.deny_effects.insert(svc.clone());
            }
            a if a.starts_with('-') => return Err(format!("unknown flag `{}`", a)),
            a => file = Some(a.to_string()),
        }
        i += 1;
    }

    let file = file.ok_or("usage: kolvyr build <file.kvr> [-o out] [--release] [--vec-report] [--cuda] [--verified-elide-checks] [--shared] [--wasm] [--emit-ts] [--emit-wat] [--verified] [--fp-strict] [--cloud URL] [--emit-python] [--deny-effect S] [--require-pure] [--json]")?;

    if let Some(url) = cloud_url {
        if !wasm {
            return Err("`--cloud` build currently supports `--wasm` target".into());
        }
        let stem = Path::new(&file).file_stem().and_then(|s| s.to_str()).unwrap_or("out");
        let out_exe = out_path.unwrap_or_else(|| PathBuf::from(format!("{}.wasm", stem)));
        let source = fs::read_to_string(&file).map_err(|e| format!("failed to read `{}`: {}", file, e))?;
        let denied: Vec<String> = policy.deny_effects.iter().map(|s| format!("\"{}\"", agent_json::json_esc(s))).collect();
        let payload = format!(
            "{{\"code\":\"{}\",\"name\":\"{}\",\"strict\":true,\"fp_strict\":{},\"require_pure\":{},\"deny_effects\":[{}],\"emit_ts\":{},\"emit_wat\":{}}}",
            agent_json::json_esc(&source),
            agent_json::json_esc(out_exe.file_stem().and_then(|s| s.to_str()).unwrap_or(stem)),
            fp_strict,
            policy.require_pure,
            denied.join(","),
            emit_ts,
            emit_wat
        );
        let (status, resp) = cloud::cloud_post_json(&url, "/v1/compile/wasm", &payload)?;
        if status >= 400 {
            eprint!("{}", resp);
            process::exit(1);
        }
        let v = mcp::parse_json(&resp)?;
        let b64 = v.get("wasm_base64").and_then(mcp::JsonVal::as_str).ok_or("cloud response missing wasm_base64")?;
        let wasm_bytes = cloud::base64_decode(b64)?;
        if let Some(parent) = out_exe.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        fs::write(&out_exe, &wasm_bytes).map_err(|e| e.to_string())?;
        let out_dir = out_exe.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let out_stem = out_exe.file_stem().and_then(|s| s.to_str()).unwrap_or(stem);
        if emit_ts {
            if let Some(ts) = v.get("ts_wrapper").and_then(mcp::JsonVal::as_str) {
                fs::write(out_dir.join(format!("{}.ts", out_stem)), ts).map_err(|e| e.to_string())?;
            }
            if let Some(js) = v.get("js_wrapper").and_then(mcp::JsonVal::as_str) {
                fs::write(out_dir.join(format!("{}.mjs", out_stem)), js).map_err(|e| e.to_string())?;
            }
        }
        if emit_wat {
            if let Some(wt) = v.get("wat").and_then(mcp::JsonVal::as_str) {
                fs::write(out_dir.join(format!("{}.wat", out_stem)), wt).map_err(|e| e.to_string())?;
            }
        }
        if json {
            print!("{}", resp);
        } else {
            println!("Built WebAssembly module (cloud) `{}` ({} bytes)", out_exe.display(), wasm_bytes.len());
        }
        return Ok(());
    }

    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            if json {
                print!("{}", agent_json::render_build_json(&file, &source, false, None, None, &ds));
                process::exit(1);
            } else {
                return Err(span::render_diagnostics(&ds, &file, &source));
            }
        }
    };
    let _report = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);

    let verified_fns = if require_verified || elide_verified {
        let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict: require_verified, fp_strict });
        if require_verified && (vr.disproved > 0 || vr.unknown > 0) {
            if json {
                print!("{}", agent_json::render_build_json(&file, &source, false, None, Some(&caps), &vr.diagnostics));
                process::exit(1);
            } else {
                let rendered = span::render_diagnostics(&vr.diagnostics, &file, &source);
                return Err(format!(
                    "proof-gated build refused (`--verified`): {} disproved, {} unknown obligation(s).\n{}",
                    vr.disproved, vr.unknown, rendered
                ));
            }
        }
        verify::verified_fn_set(&vr)
    } else {
        std::collections::BTreeSet::new()
    };

    let stem = Path::new(&file).file_stem().and_then(|s| s.to_str()).unwrap_or("out");
    let out_exe = out_path.unwrap_or_else(|| {
        if wasm {
            PathBuf::from(format!("{}.wasm", stem))
        } else if shared {
            if cfg!(windows) {
                PathBuf::from(format!("{}.dll", stem))
            } else {
                PathBuf::from(format!("lib{}.so", stem))
            }
        } else if cfg!(windows) {
            PathBuf::from(format!("{}.exe", stem))
        } else {
            PathBuf::from(stem)
        }
    });

    if wasm {
        let wout = wasm_gen::emit_wasm_module(&program, &env, require_verified, &verified_fns)?;
        if let Some(parent) = out_exe.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(|e| format!("failed to create `{}`: {}", parent.display(), e))?;
        }
        fs::write(&out_exe, &wout.wasm_bytes)
            .map_err(|e| format!("failed to write `{}`: {}", out_exe.display(), e))?;
        let wasm_sha = cert::sha256_hex(&wout.wasm_bytes);
        let out_dir = out_exe.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let out_stem = out_exe.file_stem().and_then(|s| s.to_str()).unwrap_or(stem);
        let wasm_filename = out_exe.file_name().and_then(|s| s.to_str()).unwrap_or("out.wasm");

        let mut ts_path: Option<String> = None;
        let mut js_path: Option<String> = None;
        let mut wat_path: Option<String> = None;

        if emit_ts {
            let tp = out_dir.join(format!("{}.ts", out_stem));
            let jp = out_dir.join(format!("{}.mjs", out_stem));
            let ts_code = wasm_gen::emit_ts_wrapper(&program, &env, wasm_filename, require_verified, &caps, &wasm_sha, true);
            let js_code = wasm_gen::emit_ts_wrapper(&program, &env, wasm_filename, require_verified, &caps, &wasm_sha, false);
            fs::write(&tp, &ts_code).map_err(|e| format!("failed to write `{}`: {}", tp.display(), e))?;
            fs::write(&jp, &js_code).map_err(|e| format!("failed to write `{}`: {}", jp.display(), e))?;
            ts_path = Some(tp.display().to_string());
            js_path = Some(jp.display().to_string());
        }
        if emit_wat {
            let wp = out_dir.join(format!("{}.wat", out_stem));
            fs::write(&wp, &wout.wat_text).map_err(|e| format!("failed to write `{}`: {}", wp.display(), e))?;
            wat_path = Some(wp.display().to_string());
        }

        if json {
            let art = agent_json::BuildArtifacts {
                output: out_exe.display().to_string(),
                shared: false,
                wasm: true,
                header: None,
                python_wrapper: None,
                ts_wrapper: ts_path,
                js_wrapper: js_path,
                wat: wat_path,
                verified: require_verified,
                elided_fns: verified_fns.len(),
            };
            print!("{}", agent_json::render_build_json(&file, &source, true, Some(&art), Some(&caps), &[]));
        } else {
            println!(
                "Built WebAssembly module `{}` ({} bytes, {} exports, {} imports{})",
                out_exe.display(),
                wout.wasm_bytes.len(),
                wout.exports.len(),
                wout.imports.len(),
                if require_verified { ", VERIFIED proof-gated" } else { "" }
            );
            if let Some(t) = &ts_path { println!("  TypeScript: {}", t); }
            if let Some(j) = &js_path { println!("  ESM JS:     {}", j); }
            if let Some(w) = &wat_path { println!("  WAT:        {}", w); }
        }
        return Ok(());
    }

    if cuda {
        let cuda_code = cuda_gen::emit_cuda(&program, &env);
        let cu_path = out_exe.with_extension("cu");
        fs::write(&cu_path, &cuda_code).map_err(|e| format!("failed to write `{}`: {}", cu_path.display(), e))?;
        toolchain::compile_cuda(&cu_path, &out_exe)?;
        if json {
            let art = agent_json::BuildArtifacts {
                output: out_exe.display().to_string(),
                shared: false,
                wasm: false,
                header: None,
                python_wrapper: None,
                ts_wrapper: None,
                js_wrapper: None,
                wat: None,
                verified: require_verified,
                elided_fns: verified_fns.len(),
            };
            print!("{}", agent_json::render_build_json(&file, &source, true, Some(&art), Some(&caps), &[]));
        } else {
            println!("Built CUDA/cuBLAS binary `{}`", out_exe.display());
        }
        return Ok(());
    }

    let opts_cg = codegen::CodegenOptions {
        test_mode: false,
        elide_verified,
        verified_fns: verified_fns.clone(),
        shared_lib: shared,
    };
    let c_code = codegen::emit_c_with_opts(&program, &env, &opts_cg);

    let tmp_c = std::env::temp_dir().join(format!("kolvyr_build_{}.c", stem));
    fs::write(&tmp_c, &c_code).map_err(|e| format!("failed to write temp C file: {}", e))?;

    let opts = toolchain::CompileOptions { release, vec_report };
    let diags = if shared {
        toolchain::compile_shared(&tmp_c, &out_exe, &opts)?
    } else {
        toolchain::compile_c(&tmp_c, &out_exe, &opts)?
    };
    let _ = fs::remove_file(&tmp_c);

    let out_dir = out_exe.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let out_stem = out_exe.file_stem().and_then(|s| s.to_str()).unwrap_or(stem);
    let lib_filename = out_exe.file_name().and_then(|s| s.to_str()).unwrap_or("lib.dll");

    let mut header_path: Option<String> = None;
    let mut py_path: Option<String> = None;
    if shared {
        let hp = out_dir.join(format!("{}.h", out_stem));
        let h_code = ffi_gen::emit_c_header(&program, &env, out_stem, require_verified, &caps);
        fs::write(&hp, &h_code).map_err(|e| format!("failed to write `{}`: {}", hp.display(), e))?;
        header_path = Some(hp.display().to_string());
    }
    if emit_python {
        let pp = out_dir.join(format!("{}_kolvyr.py", out_stem));
        let py_code = ffi_gen::emit_python_wrapper(&program, &env, lib_filename, require_verified, &caps);
        fs::write(&pp, &py_code).map_err(|e| format!("failed to write `{}`: {}", pp.display(), e))?;
        py_path = Some(pp.display().to_string());
    }

    if json {
        let art = agent_json::BuildArtifacts {
            output: out_exe.display().to_string(),
            shared,
            wasm: false,
            header: header_path,
            python_wrapper: py_path,
            ts_wrapper: None,
            js_wrapper: None,
            wat: None,
            verified: require_verified,
            elided_fns: verified_fns.len(),
        };
        print!("{}", agent_json::render_build_json(&file, &source, true, Some(&art), Some(&caps), &[]));
    } else {
        println!(
            "Built `{}` ({}{}{})",
            out_exe.display(),
            if shared { "shared library / " } else { "" },
            if release { "release / O3 + native AVX2 + BLAS + OpenMP" } else { "dev / O2 + native + BLAS + OpenMP" },
            if require_verified { " / VERIFIED proof-gated" } else { "" }
        );
        if let Some(h) = &header_path {
            println!("  Header: {}", h);
        }
        if let Some(p) = &py_path {
            println!("  Python: {}", p);
        }
        if vec_report && !diags.trim().is_empty() {
            println!("\n--- GCC Auto-Vectorization Report ---");
            print!("{}", diags);
        }
    }
    Ok(())
}

fn cmd_run(args: &[String], force_release: bool) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut release = force_release;
    let mut elide_verified = false;
    for a in args {
        if a == "--release" {
            release = true;
        } else if a == "--verified-elide-checks" {
            elide_verified = true;
        } else if a.starts_with('-') {
            return Err(format!("unknown flag `{}`", a));
        } else {
            file = Some(a.clone());
        }
    }
    let file = file.ok_or("usage: kolvyr run <file.kvr> [--release] [--verified-elide-checks]")?;
    let (_, _, _, c_code, _) = load_and_compile(&file, false, elide_verified)?;

    let tag = Path::new(&file).file_stem().and_then(|s| s.to_str()).unwrap_or("prog");
    let tmp_c = std::env::temp_dir().join(format!("kolvyr_run_{}_{}.c", tag, std::process::id()));
    let tmp_exe = std::env::temp_dir().join(format!(
        "kolvyr_run_{}_{}{}",
        tag,
        std::process::id(),
        if cfg!(windows) { ".exe" } else { "" }
    ));

    fs::write(&tmp_c, &c_code).map_err(|e| format!("failed to write temp C file: {}", e))?;
    let opts = toolchain::CompileOptions { release, vec_report: false };
    let compile_res = toolchain::compile_c(&tmp_c, &tmp_exe, &opts);
    let _ = fs::remove_file(&tmp_c);
    compile_res?;

    let status = Command::new(&tmp_exe)
        .status()
        .map_err(|e| format!("failed to run `{}`: {}", tmp_exe.display(), e))?;
    let _ = fs::remove_file(&tmp_exe);

    if !status.success() {
        process::exit(status.code().unwrap_or(1));
    }
    Ok(())
}

fn cmd_test(args: &[String]) -> Result<(), String> {
    let file = args.first().ok_or("usage: kolvyr test <file.kvr>")?;
    let (_, _, _, c_code, _) = load_and_compile(file, true, false)?;

    let tag = Path::new(file).file_stem().and_then(|s| s.to_str()).unwrap_or("test");
    let tmp_c = std::env::temp_dir().join(format!("kolvyr_test_{}_{}.c", tag, std::process::id()));
    let tmp_exe = std::env::temp_dir().join(format!(
        "kolvyr_test_{}_{}{}",
        tag,
        std::process::id(),
        if cfg!(windows) { ".exe" } else { "" }
    ));

    fs::write(&tmp_c, &c_code).map_err(|e| format!("failed to write temp C file: {}", e))?;
    let opts = toolchain::CompileOptions { release: false, vec_report: false };
    let compile_res = toolchain::compile_c(&tmp_c, &tmp_exe, &opts);
    let _ = fs::remove_file(&tmp_c);
    compile_res?;

    let status = Command::new(&tmp_exe)
        .status()
        .map_err(|e| format!("failed to run tests: {}", e))?;
    let _ = fs::remove_file(&tmp_exe);

    if !status.success() {
        process::exit(status.code().unwrap_or(1));
    }
    Ok(())
}
