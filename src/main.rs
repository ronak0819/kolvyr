mod ast;
mod codegen;
mod cuda_gen;
mod lexer;
mod loader;
mod mono;
mod parser;
mod sema;
mod smt;
mod soa_opt;
mod span;
mod toolchain;
mod verify;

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
        "inspect" => cmd_inspect(&args[2..]),
        "emit-c" => cmd_emit_c(&args[2..]),
        "emit-cuda" => cmd_emit_cuda(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "run" => cmd_run(&args[2..], false),
        "test" => cmd_test(&args[2..]),
        "bench" => cmd_run(&args[2..], true),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        "-V" | "--version" => {
            println!("kolvyr 0.3.0 (Verified Contracts + SMT/Z3 + SoA + AVX2 + BLAS + CUDA/cuBLAS + RAII + Modules + Generics + Closures + Map + Result)");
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
        r#"Kolvyr 0.3.0 — Native-compiled language with Formal Verification, SoA tables, AVX2/OpenMP, BLAS & CUDA/cuBLAS

USAGE:
    kolvyr <COMMAND> [OPTIONS]

COMMANDS:
    new <dir>                          Create a new Kolvyr starter project
    check <file.kvr>                   Type, module, generic, effect, ownership & contract check
    verify <file.kvr> [--strict] [--json]
                                       Prove contracts, bounds, div-by-zero & math domains
    inspect <file.kvr>                 Show SoA layouts, hot-column pruning & sweep fusion
    emit-c <file.kvr> [--verified-elide-checks]
                                       Print generated C11/SIMD/BLAS/OpenMP source
    emit-cuda <file.kvr> [-o out.cu]   Generate standalone CUDA/cuBLAS (.cu) kernels
    build <file.kvr> [-o out] [flags]  Compile native binary (--release, --vec-report, --cuda, --verified-elide-checks)
    run <file.kvr> [--release] [--verified-elide-checks]
                                       Compile and run a Kolvyr program
    test <file.kvr>                    Compile and run all `test "..."` blocks
    bench <file.kvr> [--verified-elide-checks]
                                       Compile with --release and execute benchmark"#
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
    let template = r#"// Welcome to Kolvyr 0.2!
// Run: kolvyr run main.kvr

soa struct Point {
    x: f64
    y: f64
    z: f64
    tag: i64
}

fn main() {
    let pts = Table.with_capacity<Point>(1024)
    for i in 0..1024 {
        pts.push(Point { x: to_f64(i), y: to_f64(i) * 2.0, z: 0.0, tag: i % 4 })
    }

    sweep p in pts {
        p.x += 1.0
        p.y *= 0.5
    }

    let total = sweep p in pts reduce sum { p.x + p.y }
    println("Kolvyr 0.2 ready! sum = ${total}")
}
"#;
    fs::write(&main_kvr, template).map_err(|e| format!("failed to write `{}`: {}", main_kvr.display(), e))?;
    println!("Created Kolvyr project in `{}`", path.display());
    println!("  Next: kolvyr run {}", main_kvr.display());
    Ok(())
}

fn cmd_check(args: &[String]) -> Result<(), String> {
    let file = args.first().ok_or("usage: kolvyr check <file.kvr>")?;
    let (_, env, report, _, _) = load_and_compile(file, false, false)?;
    println!(
        "OK: `{}` checked cleanly ({} struct(s), {} SoA table(s), {} function(s), {} sweep(s), {} fused).",
        file,
        env.structs.len(),
        report.soa_structs.len(),
        env.functions.len(),
        report.sweeps.len(),
        report.fused_count
    );
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut file: Option<String> = None;
    let mut strict = false;
    let mut json = false;
    for a in args {
        match a.as_str() {
            "--strict" => strict = true,
            "--json" => json = true,
            x if x.starts_with('-') => return Err(format!("unknown flag `{}`", x)),
            x => file = Some(x.to_string()),
        }
    }
    let file = file.ok_or("usage: kolvyr verify <file.kvr> [--strict] [--json]")?;
    let (mut program, source) = loader::load_program(Path::new(&file))?;
    mono::monomorphize(&mut program);
    let env = sema::check(&mut program)
        .map_err(|ds| span::render_diagnostics(&ds, &file, &source))?;
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let vr = verify::verify_program(&program, &env, strict);

    if json {
        print!("{}", verify::render_json(&vr, &file, &source, strict));
    } else {
        println!(
            "=== Kolvyr v0.3 Formal Verification Report: {} ===",
            file
        );
        println!(
            "Engines: symbolic prover (built-in) | Z3 SMT-LIB2: {}",
            if vr.z3_available { "available" } else { "not installed (symbolic-only)" }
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
            a if a.starts_with('-') => return Err(format!("unknown flag `{}`", a)),
            a => file = Some(a.to_string()),
        }
        i += 1;
    }

    let file = file.ok_or("usage: kolvyr build <file.kvr> [-o out.exe] [--release] [--vec-report] [--cuda] [--verified-elide-checks]")?;
    let (_, _, _, c_code, cuda_code) = load_and_compile(&file, false, elide_verified)?;

    let out_exe = out_path.unwrap_or_else(|| {
        let stem = Path::new(&file).file_stem().and_then(|s| s.to_str()).unwrap_or("out");
        if cfg!(windows) { PathBuf::from(format!("{}.exe", stem)) } else { PathBuf::from(stem) }
    });

    if cuda {
        let cu_path = out_exe.with_extension("cu");
        fs::write(&cu_path, &cuda_code).map_err(|e| format!("failed to write `{}`: {}", cu_path.display(), e))?;
        toolchain::compile_cuda(&cu_path, &out_exe)?;
        println!("Built CUDA/cuBLAS binary `{}`", out_exe.display());
        return Ok(());
    }

    let tmp_c = std::env::temp_dir().join(format!(
        "kolvyr_build_{}.c",
        Path::new(&file).file_stem().and_then(|s| s.to_str()).unwrap_or("prog")
    ));
    fs::write(&tmp_c, &c_code).map_err(|e| format!("failed to write temp C file: {}", e))?;

    let opts = toolchain::CompileOptions { release, vec_report };
    let diags = toolchain::compile_c(&tmp_c, &out_exe, &opts)?;
    let _ = fs::remove_file(&tmp_c);

    println!(
        "Built `{}` ({})",
        out_exe.display(),
        if release { "release / O3 + native AVX2 + BLAS + OpenMP" } else { "dev / O2 + native + BLAS + OpenMP" }
    );
    if vec_report && !diags.trim().is_empty() {
        println!("\n--- GCC Auto-Vectorization Report ---");
        print!("{}", diags);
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
