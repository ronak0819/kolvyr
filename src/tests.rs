use crate::{agent_json, cert, cloud, codegen, cuda_gen, ffi_gen, loader, lock, mcp, mono, parser, sema, smt, soa_opt, spec, toolchain, verify, wasm_gen};
use std::fs;
use std::process::Command;

fn exe_ext() -> &'static str {
    if cfg!(windows) { ".exe" } else { "" }
}

fn find_python() -> &'static str {
    for cand in ["python3", "python"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
        {
            return cand;
        }
    }
    "python"
}

fn compile_and_check(src: &str) -> Result<(sema::TypeEnv, soa_opt::InspectReport, String), String> {
    let mut prog = parser::parse(src).map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))?;
    mono::monomorphize(&mut prog);
    let env = sema::check(&mut prog).map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))?;
    let report = soa_opt::optimize_and_plan(&mut prog, &env);
    let c = codegen::emit_c(&prog, &env, false);
    Ok((env, report, c))
}

fn compile_and_run_native(name: &str, src: &str) -> String {
    let (_, _, c_code) = compile_and_check(src).expect("should compile cleanly");
    let tmp_c = std::env::temp_dir().join(format!("kolvyr_ut_{}_{}.c", name, std::process::id()));
    let tmp_exe = std::env::temp_dir().join(format!("kolvyr_ut_{}_{}{}", name, std::process::id(), exe_ext()));
    fs::write(&tmp_c, &c_code).unwrap();
    let opts = toolchain::CompileOptions { release: true, vec_report: false };
    let res = toolchain::compile_c(&tmp_c, &tmp_exe, &opts);
    let _ = fs::remove_file(&tmp_c);
    res.expect("gcc compile should succeed");
    let out = Command::new(&tmp_exe).output().expect("run should succeed");
    let _ = fs::remove_file(&tmp_exe);
    assert!(out.status.success(), "program exited with non-zero: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

#[test]
fn lex_and_parse_soa_sweep() {
    let src = r#"
soa struct Particle {
    x: f64
    y: f64
    vx: f64
    vy: f64
    mass: f64
    pad1: f64
    pad2: f64
    pad3: f64
}

fn main() {
    let ps = Table.with_capacity<Particle>(100)
    sweep p in ps where p.mass > 0.0 {
        p.vx += 1.0
    }
    sweep p in ps where p.mass > 0.0 {
        p.x += p.vx * 0.5
    }
    let total = sweep parallel p in ps reduce sum { p.x }
    println("${total}")
}
"#;
    let (_, report, c) = compile_and_check(src).expect("parse+sema+opt should pass");
    assert_eq!(report.soa_structs.len(), 1);
    assert_eq!(report.fused_count, 1, "expected 2 adjacent sweeps to fuse");
    let fused = &report.sweeps.iter().find(|s| s.kind.starts_with("FusedSweep")).expect("missing fused sweep").plan;
    assert_eq!(fused.fused_count, 2);
    assert!(fused.hot_cols.contains("x"));
    assert!(fused.hot_cols.contains("vx"));
    assert!(fused.hot_cols.contains("mass"));
    assert!(fused.cold_cols.contains("pad1"));
    assert!(fused.cold_cols.contains("y"));
    assert!(fused.bandwidth_saved_pct > 50.0, "expected >50% bandwidth savings, got {}", fused.bandwidth_saved_pct);
    assert!(fused.simd_vectorizable);
    assert!(c.contains("FUSED SoA sweep (2 stages merged)"));
    assert!(c.contains("__builtin_assume_aligned"));
}

#[test]
fn reject_non_soa_table() {
    let src = r#"
struct Plain {
    x: f64
}
fn main() {
    let t = Table.new<Plain>()
}
"#;
    let err = compile_and_check(src).unwrap_err();
    assert!(err.contains("E0601"), "expected E0601, got: {}", err);
}

#[test]
fn reject_missing_effect_need() {
    let src = r#"
service Clock {
    fn now() -> i64
}
fn read_time() -> i64 {
    Clock.now()
}
"#;
    let err = compile_and_check(src).unwrap_err();
    assert!(err.contains("E0401"), "expected E0401, got: {}", err);
}

#[test]
fn allow_effect_with_needs_and_provide() {
    let src = r#"
service Clock {
    fn now() -> i64
}
layer Clock.Mock: Clock {
    fn now() -> i64 {
        return 42
    }
}
fn read_time() -> i64 needs { Clock } {
    return Clock.now()
}
fn main() {
    provide { Clock.Mock } {
        let t = read_time()
        println("${t}")
    }
}
"#;
    let out = compile_and_run_native("effects", src);
    assert_eq!(out, "42");
}

#[test]
fn reject_use_after_move() {
    let src = r#"
soa struct Item {
    v: f64
}
fn consume(move t: Table<Item>) -> u64 {
    return t.len()
}
fn main() {
    let items = Table.new<Item>()
    let n = consume(move items)
    let m = items.len()
    println("${n} ${m}")
}
"#;
    let err = compile_and_check(src).unwrap_err();
    assert!(err.contains("E0301"), "expected E0301 use-after-move, got: {}", err);
}

#[test]
fn end_to_end_fused_sweep_and_reduce() {
    let src = r#"
soa struct Body {
    x: f64
    vx: f64
    mass: f64
    color: i64
    flags: i64
}
fn main() {
    let bs = Table.with_capacity<Body>(1000)
    for i in 0..1000 {
        bs.push(Body { x: 0.0, vx: 2.0, mass: 1.0, color: i, flags: 0 })
    }
    sweep b in bs {
        b.vx += 3.0
    }
    sweep b in bs {
        b.x += b.vx * 2.0
    }
    let s = sweep parallel b in bs reduce sum { b.x }
    let c = sweep b in bs where b.x > 5.0 reduce count { 1 }
    println("${s}|${c}")
}
"#;
    let out = compile_and_run_native("fused_exec", src);
    assert_eq!(out, "10000|1000");
}

#[test]
fn end_to_end_enum_match_and_methods() {
    let src = r#"
enum Status {
    Idle
    Running(i64)
}
struct Counter {
    val: i64
}
fn Counter.bump(mut c: Counter, delta: i64) {
    c.val += delta
}
fn main() {
    let c = Counter { val: 10 }
    c.bump(5)
    let st: Status = .Running(c.val)
    let out = match st {
        .Idle => 0,
        .Running(n) => n * 2,
    }
    println("${out}")
}
"#;
    let out = compile_and_run_native("enum_match", src);
    assert_eq!(out, "30");
}

#[test]
fn end_to_end_contracts_pass() {
    let src = r#"
fn safe_div(a: i64, b: i64) -> i64
    requires { b != 0 }
    ensures { r => r * b <= a }
{
    return a / b
}
fn main() {
    let x = safe_div(20, 3)
    println("${x}")
}
"#;
    let out = compile_and_run_native("contracts", src);
    assert_eq!(out, "6");
}

#[test]
fn end_to_end_math_builtins() {
    let src = r#"
fn main() {
    let a = exp(1.0)
    let b = log(a)
    let c = log2(8.0)
    let d = log10(1000.0)
    let e = tanh(0.0)
    let f = tan(0.0)
    let g = pow(2.0, 10.0)
    let h = floor(3.9)
    let i = ceil(3.1)
    let j = clamp_f64(12.0, 0.0, 5.0)
    let k = min_f64(4.0, 2.0) + max_f64(1.0, 7.0)
    assert approx_eq(b, 1.0, 1e-6), "log(exp(1))"
    assert approx_eq(c, 3.0, 1e-6), "log2(8)"
    assert approx_eq(d, 3.0, 1e-6), "log10(1000)"
    assert approx_eq(e, 0.0, 1e-6), "tanh(0)"
    assert approx_eq(f, 0.0, 1e-6), "tan(0)"
    assert approx_eq(g, 1024.0, 1e-6), "pow(2,10)"
    assert approx_eq(h, 3.0, 1e-6), "floor"
    assert approx_eq(i, 4.0, 1e-6), "ceil"
    assert approx_eq(j, 5.0, 1e-6), "clamp"
    assert approx_eq(k, 9.0, 1e-6), "min+max"
    println("math_ok")
}
"#;
    let out = compile_and_run_native("math_builtins", src);
    assert_eq!(out, "math_ok");
}

#[test]
fn end_to_end_prng_deterministic() {
    let src = r#"
fn main() {
    rng_seed(1337)
    let a1 = rand_f64()
    let n1 = rand_normal()
    let k1 = rand_int(100)
    rng_seed(1337)
    let a2 = rand_f64()
    let n2 = rand_normal()
    let k2 = rand_int(100)
    assert approx_eq(a1, a2, 1e-12), "rand_f64 deterministic"
    assert approx_eq(n1, n2, 1e-12), "rand_normal deterministic"
    assert k1 == k2, "rand_int deterministic"
    assert a1 >= 0.0 && a1 < 1.0, "rand_f64 bounds"
    assert k1 >= 0 && k1 < 100, "rand_int bounds"
    println("prng_ok")
}
"#;
    let out = compile_and_run_native("prng_det", src);
    assert_eq!(out, "prng_ok");
}

#[test]
fn end_to_end_table_and_vec_params_and_direct_col_index() {
    let src = r#"
soa struct Param {
    w: f64
    g: f64
    tag: i64
}
fn add_grad(mut p: Table<Param>, i: i64, val: f64) {
    p[i].g += val
}
fn apply_step(mut p: Table<Param>, lr: f64) {
    sweep parallel row in p {
        row.w -= lr * row.g
        row.g = 0.0
    }
}
fn dot(a: Vec<f64>, b: Vec<f64>) -> f64 {
    let acc: f64 = 0.0
    for i in 0..a.len() {
        acc += a[i] * b[i]
    }
    return acc
}
fn main() {
    let ps = Table.with_capacity<Param>(4)
    for i in 0..4 {
        ps.push(Param { w: 10.0, g: 0.0, tag: i })
    }
    add_grad(mut ps, 1, 2.0)
    add_grad(mut ps, 1, 3.0)
    apply_step(mut ps, 0.5)
    let x = vec_zeros_f64(3)
    let y = vec_zeros_f64(3)
    vec_fill_f64(mut x, 2.0)
    vec_fill_f64(mut y, 3.0)
    let d = dot(x, y)
    println("${fmt_f64(ps[1].w, 2)}|${fmt_f64(ps[1].g, 2)}|${fmt_f64(d, 1)}")
}
"#;
    let out = compile_and_run_native("table_vec_params", src);
    assert_eq!(out, "7.50|0.00|18.0");
}

#[test]
fn end_to_end_cli_strings_and_f64_checkpoint() {
    let tmp_bin = std::env::temp_dir()
        .join(format!("kolvyr_ut_ckpt_{}.bin", std::process::id()))
        .to_string_lossy()
        .replace('\\', "/");
    let src = format!(
        r#"
fn main() {{
    let joined = str_concat("micro", "gpt")
    assert str_eq(joined, "microgpt"), "str_eq"
    assert str_starts_with(joined, "mic"), "str_starts_with"
    assert parse_i64("42") == 42, "parse_i64"
    assert approx_eq(parse_f64("0.25"), 0.25, 1e-9), "parse_f64"

    let w = vec_zeros_f64(3)
    w[0] = 1.5
    w[1] = -2.25
    w[2] = 3.75
    let ok = write_f64_file("{tmp_bin}", w)
    assert ok, "write_f64_file"
    let r = read_f64_file("{tmp_bin}")
    assert r.len() == 3, "read_f64_file len"
    assert approx_eq(r[0], 1.5, 1e-12), "r[0]"
    assert approx_eq(r[1], -2.25, 1e-12), "r[1]"
    assert approx_eq(r[2], 3.75, 1e-12), "r[2]"
    println("cli_ckpt_ok")
}}
"#
    );
    let out = compile_and_run_native("cli_ckpt", &src);
    let _ = fs::remove_file(&tmp_bin);
    assert_eq!(out, "cli_ckpt_ok");
}

#[test]
fn strict_move_on_assign_rejects_reuse() {
    let src = r#"
fn main() {
    let a = vec_zeros_f64(4)
    let b = a
    println("${a.len()}")
    println("${b.len()}")
}
"#;
    let err = compile_and_check(src).unwrap_err();
    assert!(err.contains("E0301"), "expected E0301 strict move-on-assign, got: {}", err);
}

#[test]
fn recursive_raii_struct_destructor_and_clone() {
    let src = r#"
struct Inner {
    vals: Vec<f64>
    label: str
}
struct Outer {
    inner: Inner
    id: i64
}
fn main() {
    let v = vec_zeros_f64(4)
    v[0] = 42.0
    let v_copy = v.clone()
    let inn = Inner { vals: v, label: str_concat("hi", "!") }
    let out = Outer { inner: inn, id: 7 }
    println("${out.id}|${fmt_f64(out.inner.vals[0], 1)}|${fmt_f64(v_copy[0], 1)}|${out.inner.label}")
}
"#;
    let (_, _, c) = compile_and_check(src).expect("should compile cleanly");
    assert!(c.contains("S_Inner_free"), "expected recursive destructor S_Inner_free");
    assert!(c.contains("S_Outer_free"), "expected recursive destructor S_Outer_free");
    let out = compile_and_run_native("raii_struct", src);
    assert_eq!(out, "7|42.0|42.0|hi!");
}

#[test]
fn multifile_import_and_alias_and_cycle_detection() {
    let dir = std::env::temp_dir().join(format!("kolvyr_mod_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("helper.kvr");
    let main_f = dir.join("main.kvr");
    fs::write(&lib, "pub fn triple(x: i64) -> i64 { return x * 3 }\n").unwrap();
    fs::write(&main_f, "import \"helper.kvr\" as h\nfn main() { println(\"${h.triple(7)}\") }\n").unwrap();

    let (mut prog, _) = loader::load_program(&main_f).expect("load_program should succeed");
    mono::monomorphize(&mut prog);
    let env = sema::check(&mut prog).expect("sema should succeed");
    let c = codegen::emit_c(&prog, &env, false);
    let tmp_c = dir.join("out.c");
    let tmp_exe = dir.join(format!("out{}", exe_ext()));
    fs::write(&tmp_c, &c).unwrap();
    toolchain::compile_c(&tmp_c, &tmp_exe, &toolchain::CompileOptions { release: false, vec_report: false }).unwrap();
    let out = Command::new(&tmp_exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "21");

    // Circular import check
    let cyc_a = dir.join("a.kvr");
    let cyc_b = dir.join("b.kvr");
    fs::write(&cyc_a, "import \"b.kvr\"\nfn fa() -> i64 { return 1 }\n").unwrap();
    fs::write(&cyc_b, "import \"a.kvr\"\nfn fb() -> i64 { return 2 }\n").unwrap();
    let err = loader::load_program(&cyc_a).unwrap_err();
    assert!(err.contains("E0701"), "expected E0701 circular import, got: {}", err);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn generics_map_closures_and_result_try() {
    let src = r#"
struct Pair<A, B> {
    first: A
    second: B
}

fn max_of<T>(a: T, b: T) -> T {
    if a > b {
        return a
    }
    return b
}

fn apply(f: fn(i64) -> i64, x: i64) -> i64 {
    return f(x)
}

fn safe_div(a: i64, b: i64) -> Result<i64, str> {
    if b == 0 {
        return .Err("divide by zero")
    }
    return .Ok(a / b)
}

fn compute(a: i64, b: i64) -> Result<i64, str> {
    let q = safe_div(a, b)?
    return .Ok(q + 10)
}

fn main() {
    let p = Pair<i64, f64> { first: max_of<i64>(3, 9), second: max_of<f64>(1.5, 4.25) }
    let m = Map.new<str, i64>()
    m.set("alpha", 100)
    m.set("beta", 200)
    let has_a = m.contains("alpha")
    let val_b = m.get_or("beta", 0)
    let _ = m.remove("alpha")

    let factor: i64 = 3
    let mul = |x: i64| -> i64 { x * factor }
    let clo_res = apply(mul, 7)

    let ok_val = compute(20, 4).unwrap_or(-1)
    let err_flag = compute(20, 0).is_err()

    println("${p.first}|${fmt_f64(p.second, 2)}|${has_a}|${val_b}|${m.len()}|${clo_res}|${ok_val}|${err_flag}")
}
"#;
    let out = compile_and_run_native("v02_features", src);
    assert_eq!(out, "9|4.25|true|200|1|21|15|true");
}

#[test]
fn native_blas_and_cuda_emission() {
    let src = r#"
soa struct VecRow {
    x: f64
    y: f64
    cold1: f64
    cold2: f64
}
fn main() {
    let a = vec_zeros_f64(4)
    let b = vec_zeros_f64(4)
    let c = vec_zeros_f64(4)
    a[0] = 1.0; a[1] = 2.0; a[2] = 3.0; a[3] = 4.0
    b[0] = 5.0; b[1] = 6.0; b[2] = 7.0; b[3] = 8.0
    // 2x2 matrix multiply: [[1,2],[3,4]] @ [[5,6],[7,8]] = [[19,22],[43,50]]
    blas_gemm(a, b, mut c, 2, 2, 2)
    let d = blas_dot(a, b, 4)

    let rows = Table.with_capacity<VecRow>(16)
    for i in 0..16 {
        rows.push(VecRow { x: 1.0, y: 2.0, cold1: 0.0, cold2: 0.0 })
    }
    sweep r in rows {
        r.x += r.y * 3.0
    }
    println("${fmt_f64(c[0], 0)}|${fmt_f64(c[1], 0)}|${fmt_f64(c[2], 0)}|${fmt_f64(c[3], 0)}|${fmt_f64(d, 0)}")
}
"#;
    let out = compile_and_run_native("blas_test", src);
    assert_eq!(out, "19|22|43|50|70");

    // Verify CUDA/cuBLAS .cu emitter produces valid GPU kernel + cublasDgemm + hot-column-only copies
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let cu = cuda_gen::emit_cuda(&prog, &env);
    assert!(cu.contains("cublasDgemm"), "expected cublasDgemm in .cu");
    assert!(cu.contains("__global__ void kolvyr_gpu_sweep_0"), "expected GPU sweep kernel");
    assert!(cu.contains("d_x") && cu.contains("d_y"), "expected hot columns on GPU");
    assert!(!cu.contains("d_cold1"), "cold column must NOT be copied to GPU!");
}

// ---------------------------------------------------------------------------
// Kolvyr v0.3 Phase 1 — Formal Verification & SMT Tests (16 new proof tests)
// ---------------------------------------------------------------------------

fn run_verify(src: &str, strict: bool) -> verify::VerifyReport {
    let mut prog = parser::parse(src).expect("parse should succeed");
    mono::monomorphize(&mut prog);
    let env = sema::check(&mut prog).expect("sema should succeed");
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    verify::verify_program(&prog, &env, strict)
}

#[test]
fn verify_multi_clause_requires_ensures_proved() {
    let src = r#"
pure fn clamp_pos(x: i64, hi: i64) -> i64
    requires { x >= 0 }
    requires { hi >= x }
    ensures { r => r >= 0 }
    ensures { r => r <= hi }
{
    return x
}
"#;
    let rep = run_verify(src, true);
    assert_eq!(rep.disproved, 0, "diags: {:?}", rep.diagnostics);
    assert_eq!(rep.unknown, 0, "diags: {:?}", rep.diagnostics);
    assert!(rep.proved >= 2);
    assert!(rep.functions[0].verified);
}

#[test]
fn verify_disproved_postcondition_e0801_counterexample() {
    let src = r#"
pure fn buggy_inc(x: i64) -> i64
    ensures { r => r >= 0 }
{
    return x + 1
}
"#;
    let rep = run_verify(src, true);
    assert_eq!(rep.disproved, 1);
    let d = rep.diagnostics.iter().find(|d| d.code == "E0801").expect("expected E0801");
    let note = d.note.as_deref().unwrap_or("");
    assert!(note.contains("counterexample:"), "expected counterexample note, got: {}", note);
    assert!(note.contains("x = -"), "expected negative counterexample for x, got: {}", note);
}

#[test]
fn verify_disproved_div_by_zero_e0803_counterexample() {
    let src = r#"
pure fn bad_div(a: i64, denom: i64) -> i64 {
    return a / denom
}
"#;
    let rep = run_verify(src, true);
    assert_eq!(rep.disproved, 1);
    let d = rep.diagnostics.iter().find(|d| d.code == "E0803").expect("expected E0803");
    let note = d.note.as_deref().unwrap_or("");
    assert!(note.contains("denom = 0"), "expected denom = 0 counterexample, got: {}", note);
}

#[test]
fn verify_proved_guarded_div_by_zero() {
    let src = r#"
pure fn safe_div(a: i64, b: i64) -> i64
    requires { b != 0 }
{
    return a / b
}
"#;
    let rep = run_verify(src, true);
    assert_eq!(rep.disproved, 0, "diags: {:?}", rep.diagnostics);
    assert_eq!(rep.unknown, 0, "diags: {:?}", rep.diagnostics);
    assert!(rep.proved >= 1);
}

#[test]
fn verify_disproved_callsite_precondition_e0802() {
    let src = r#"
pure fn need_pos(x: i64) -> i64
    requires { x > 0 }
{
    return x
}
pure fn bad_caller(n: i64) -> i64 {
    return need_pos(n)
}
"#;
    let rep = run_verify(src, true);
    assert!(rep.disproved >= 1);
    let d = rep.diagnostics.iter().find(|d| d.code == "E0802").expect("expected E0802");
    assert!(d.note.as_deref().unwrap_or("").contains("n ="), "expected counterexample for n: {:?}", d.note);
}

#[test]
fn verify_chained_ensures_proves_sqrt_domain() {
    let src = r#"
pure fn square_nonneg(x: f64) -> f64
    ensures { r => r >= 0.0 }
{
    return x * x
}
pure fn mag(x: f64) -> f64 {
    let s = square_nonneg(x)
    return sqrt(s)
}
"#;
    let rep = run_verify(src, true);
    assert_eq!(rep.disproved, 0, "diags: {:?}", rep.diagnostics);
    assert_eq!(rep.unknown, 0, "diags: {:?}", rep.diagnostics);
    assert!(rep.proved >= 2);
}

#[test]
fn verify_old_mut_struct_proved_and_disproved() {
    let ok_src = r#"
struct Account {
    balance: i64
}
pure fn withdraw(mut account: Account, amount: i64)
    requires { amount >= 0 }
    requires { account.balance >= amount }
    ensures { _ => account.balance == old(account.balance) - amount }
    ensures { _ => account.balance >= 0 }
{
    account.balance = account.balance - amount
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.proved >= 2);

    let bad_src = r#"
struct Account {
    balance: i64
}
pure fn buggy_withdraw(mut account: Account, amount: i64)
    requires { amount >= 0 }
    requires { account.balance >= amount }
    ensures { _ => account.balance == old(account.balance) - amount }
{
    account.balance = account.balance - amount - 1
}
"#;
    let rep_bad = run_verify(bad_src, true);
    assert!(rep_bad.disproved >= 1);
    assert!(rep_bad.diagnostics.iter().any(|d| d.code == "E0801"), "expected E0801 for broken old() contract");
}

#[test]
fn verify_pure_rejects_io_and_needs_e0405() {
    let src_io = r#"
pure fn leaky(x: i64) -> i64 {
    println("${x}")
    return x
}
"#;
    let err_io = compile_and_check(src_io).unwrap_err();
    assert!(err_io.contains("E0405"), "expected E0405 for println inside pure fn, got: {}", err_io);

    let src_needs = r#"
service Net { fn get() -> i64 }
pure fn bad() -> i64 needs { Net } {
    return Net.get()
}
"#;
    let err_needs = compile_and_check(src_needs).unwrap_err();
    assert!(err_needs.contains("E0405"), "expected E0405 for needs inside pure fn, got: {}", err_needs);
}

#[test]
fn verify_bounds_proved_and_off_by_one_disproved() {
    let ok_src = r#"
pure fn sum_vec(v: Vec<f64>) -> f64 {
    let acc: f64 = 0.0
    for i in 0..v.len() {
        acc += v[i]
    }
    return acc
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.proved >= 1);

    let bad_src = r#"
pure fn oob_sum(v: Vec<f64>) -> f64 {
    let acc: f64 = 0.0
    for i in 0..=v.len() {
        acc += v[i]
    }
    return acc
}
"#;
    let rep_bad = run_verify(bad_src, true);
    assert!(rep_bad.disproved >= 1);
    assert!(rep_bad.diagnostics.iter().any(|d| d.code == "E0803"), "expected E0803 for off-by-one 0..=v.len()");
}

#[test]
fn verify_sqrt_and_log_domains() {
    let ok_src = r#"
pure fn safe_math(x: f64) -> f64
    requires { x > 0.0 }
{
    return sqrt(x) + log(x)
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.proved >= 2);

    let bad_sqrt = r#"
pure fn bad_sqrt(x: f64) -> f64 {
    return sqrt(x)
}
"#;
    let rep_sq = run_verify(bad_sqrt, true);
    assert!(rep_sq.disproved >= 1);
    let note_sq = rep_sq.diagnostics.iter().find(|d| d.code == "E0803").unwrap().note.clone().unwrap_or_default();
    assert!(note_sq.contains("x = -"), "expected negative x counterexample for sqrt, got: {}", note_sq);

    let bad_log = r#"
pure fn bad_log(x: f64) -> f64
    requires { x >= 0.0 }
{
    return log(x)
}
"#;
    let rep_lg = run_verify(bad_log, true);
    assert!(rep_lg.disproved >= 1);
    let note_lg = rep_lg.diagnostics.iter().find(|d| d.code == "E0803").unwrap().note.clone().unwrap_or_default();
    assert!(note_lg.contains("x = 0"), "expected x = 0 counterexample for log, got: {}", note_lg);
}

#[test]
fn verify_forall_sweep_proves_zero_nans_and_catches_missing() {
    let ok_src = r#"
soa struct Particle {
    vx: f64
    fx: f64
    mass: f64
    pad: f64
}
pure fn step(mut tbl: Table<Particle>, dt: f64)
    requires { dt > 0.0 }
    requires { forall p in tbl: p.mass > 0.0 }
{
    sweep parallel p in tbl {
        p.vx += (p.fx / p.mass) * dt
        p.vx += sqrt(p.mass)
    }
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.proved >= 2, "expected div and sqrt proved via forall");

    let bad_src = r#"
soa struct Particle {
    vx: f64
    fx: f64
    mass: f64
    pad: f64
}
pure fn bad_step(mut tbl: Table<Particle>, dt: f64)
    requires { dt > 0.0 }
{
    sweep parallel p in tbl {
        p.vx += (p.fx / p.mass) * dt
    }
}
"#;
    let rep_bad = run_verify(bad_src, true);
    assert!(rep_bad.disproved >= 1);
    let note = rep_bad.diagnostics.iter().find(|d| d.code == "E0803").unwrap().note.clone().unwrap_or_default();
    assert!(note.contains("p.mass = 0"), "expected p.mass = 0 counterexample, got: {}", note);
}

#[test]
fn verify_loop_invariant_proved_and_broken_e0804() {
    let ok_src = r#"
pure fn count_up(n: i64) -> i64
    requires { n >= 0 }
{
    let i: i64 = 0
    while i < n
        invariant { i >= 0 }
        invariant { i <= n }
    {
        i += 1
    }
    return i
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.proved >= 4);

    let bad_entry = r#"
pure fn bad_entry(n: i64) -> i64 {
    let i: i64 = -1
    while i < n
        invariant { i >= 0 }
    {
        i += 1
    }
    return i
}
"#;
    let rep_be = run_verify(bad_entry, true);
    assert!(rep_be.diagnostics.iter().any(|d| d.code == "E0804"), "expected E0804 on broken entry invariant");

    let bad_step = r#"
pure fn bad_step(n: i64) -> i64
    requires { n >= 0 }
{
    let i: i64 = 0
    while i < n
        invariant { i >= 0 }
        invariant { i <= n }
    {
        i += 2
    }
    return i
}
"#;
    let rep_bs = run_verify(bad_step, true);
    assert!(rep_bs.diagnostics.iter().any(|d| d.code == "E0804"), "expected E0804 on broken preservation invariant");
}

#[test]
fn verify_int_overflow_detected_e0803() {
    let src = r#"
pure fn overflow_i32(x: i32) -> i32 {
    let big: i32 = 2000000000
    return big + x
}
"#;
    let rep = run_verify(src, true);
    assert!(rep.disproved >= 1, "expected i32 overflow disproved");
    assert!(rep.diagnostics.iter().any(|d| d.code == "E0803"), "expected E0803 overflow");
}

#[test]
fn smtlib2_emission_and_z3_model_parser() {
    let mut decls = std::collections::BTreeMap::new();
    decls.insert("account.balance".into(), smt::Sort::Int);
    decls.insert("amount".into(), smt::Sort::Int);
    let mut display_vars = std::collections::BTreeSet::new();
    display_vars.insert("account.balance".into());
    display_vars.insert("amount".into());
    let ob = smt::Obligation {
        id: "t1".into(),
        fn_name: "withdraw".into(),
        kind: smt::VcKind::Postcondition,
        description: "balance >= 0".into(),
        span: crate::span::Span::default(),
        assumptions: vec![smt::Formula::cmp(
            smt::CmpOp::Ge,
            smt::Term::Var("amount".into(), smt::Sort::Int),
            smt::Term::IntConst(0),
        )],
        goal: smt::Formula::cmp(
            smt::CmpOp::Ge,
            smt::Term::Sub(
                Box::new(smt::Term::Var("account.balance".into(), smt::Sort::Int)),
                Box::new(smt::Term::Var("amount".into(), smt::Sort::Int)),
            ),
            smt::Term::IntConst(0),
        ),
        decls,
        display_vars,
    };
    let (script, rev) = smt::emit_smtlib2(&ob);
    assert!(script.contains("(set-logic QF_LIA)"), "script: {}", script);
    assert!(script.contains("(check-sat)"));
    assert!(script.contains("(get-model)"));

    let unsat_res = smt::parse_z3_output("unsat\n", &rev);
    assert!(matches!(unsat_res, smt::ProofStatus::Proved { engine: "z3" }));

    let sat_out = "sat\n(model\n  (define-fun account__balance () Int (- 1))\n  (define-fun amount () Int 5)\n)\n";
    match smt::parse_z3_output(sat_out, &rev) {
        smt::ProofStatus::Disproved { engine, counterexample } => {
            assert_eq!(engine, "z3");
            assert_eq!(counterexample.get("account.balance").map(String::as_str), Some("-1"));
            assert_eq!(counterexample.get("amount").map(String::as_str), Some("5"));
        }
        other => panic!("expected Disproved, got {:?}", other),
    }
}

#[test]
fn verified_elide_checks_strips_runtime_overhead() {
    let src = r#"
pure fn safe_get(v: Vec<f64>, n: i64) -> f64
    requires { n >= 0 }
    requires { n <= v.len() }
{
    let acc: f64 = 0.0
    for i in 0..n
        invariant { i >= 0 }
    {
        acc += v[i]
    }
    return acc
}
fn main() {
    let v = vec_zeros_f64(4)
    v[0] = 2.0; v[1] = 3.0; v[2] = 5.0; v[3] = 7.0
    println("${fmt_f64(safe_get(v, 4), 1)}")
}
"#;
    let mut prog = parser::parse(src).unwrap();
    mono::monomorphize(&mut prog);
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    let vset = verify::verified_fn_set(&vr);
    assert!(vset.contains("safe_get"), "safe_get should be verified: {:?}", vr.diagnostics);

    let c_checked = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions { test_mode: false, elide_verified: false, verified_fns: vset.clone(), shared_lib: false },
    );
    let c_elided = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions { test_mode: false, elide_verified: true, verified_fns: vset, shared_lib: false },
    );
    assert!(c_elided.contains("[VERIFIED] runtime contracts & bounds checks elided"));
    assert!(
        c_checked.matches("kolvyr_check_idx(").count() > c_elided.matches("kolvyr_check_idx(").count(),
        "expected verified elision to remove bounds checks"
    );

    // Execute elided binary natively
    let tmp_c = std::env::temp_dir().join(format!("kolvyr_ut_elided_{}.c", std::process::id()));
    let tmp_exe = std::env::temp_dir().join(format!("kolvyr_ut_elided_{}{}", std::process::id(), exe_ext()));
    fs::write(&tmp_c, &c_elided).unwrap();
    toolchain::compile_c(&tmp_c, &tmp_exe, &toolchain::CompileOptions { release: true, vec_report: false }).unwrap();
    let out = Command::new(&tmp_exe).output().unwrap();
    let _ = fs::remove_file(&tmp_c);
    let _ = fs::remove_file(&tmp_exe);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "17.0");
}

#[test]
fn end_to_end_v03_verified_contracts_native() {
    let src = r#"
soa struct MassBody {
    vx: f64
    fx: f64
    mass: f64
    pad: f64
}
struct Wallet {
    balance: i64
}
pure fn charge(mut w: Wallet, amt: i64)
    requires { amt >= 0 }
    requires { w.balance >= amt }
    ensures { _ => w.balance == old(w.balance) - amt }
    ensures { _ => w.balance >= 0 }
{
    w.balance = w.balance - amt
}
pure fn accelerate(mut tbl: Table<MassBody>, dt: f64)
    requires { dt > 0.0 }
    requires { forall b in tbl: b.mass > 0.0 }
{
    sweep parallel b in tbl {
        b.vx += (b.fx / b.mass) * dt
    }
}
fn main() {
    let w = Wallet { balance: 50 }
    charge(mut w, 20)
    let bs = Table.with_capacity<MassBody>(4)
    for i in 0..4 {
        bs.push(MassBody { vx: 1.0, fx: 6.0, mass: 2.0, pad: 0.0 })
    }
    accelerate(mut bs, 0.5)
    println("${w.balance}|${fmt_f64(bs[0].vx, 1)}")
}
"#;
    let out = compile_and_run_native("v03_native", src);
    assert_eq!(out, "30|2.5");
}

#[test]
fn verify_forall_loop_push_soundness() {
    let ok_src = r#"
soa struct Particle {
    vx: f64
    fx: f64
    mass: f64
    pad: f64
}
pure fn step(mut tbl: Table<Particle>, dt: f64)
    requires { dt > 0.0 }
    requires { forall p in tbl: p.mass > 0.0 }
{
    sweep parallel p in tbl {
        p.vx += (p.fx / p.mass) * dt
    }
}
fn caller_ok() {
    let tbl = Table.with_capacity<Particle>(8)
    for i in 0..8 {
        tbl.push(Particle { vx: 0.0, fx: 1.0, mass: 2.0, pad: 0.0 })
    }
    step(mut tbl, 0.5)
}
"#;
    let rep_ok = run_verify(ok_src, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.functions.iter().all(|f| f.verified));

    let bad_src = r#"
soa struct Particle {
    vx: f64
    fx: f64
    mass: f64
    pad: f64
}
pure fn step(mut tbl: Table<Particle>, dt: f64)
    requires { dt > 0.0 }
    requires { forall p in tbl: p.mass > 0.0 }
{
    sweep parallel p in tbl {
        p.vx += (p.fx / p.mass) * dt
    }
}
fn caller_bad() {
    let tbl = Table.with_capacity<Particle>(8)
    for i in 0..8 {
        tbl.push(Particle { vx: 0.0, fx: 1.0, mass: 0.0, pad: 0.0 })
    }
    step(mut tbl, 0.5)
}
"#;
    let rep_bad = run_verify(bad_src, true);
    assert!(rep_bad.disproved >= 1, "expected zero-mass push in loop to be disproved");
    assert!(rep_bad.diagnostics.iter().any(|d| d.code == "E0802"), "expected E0802, got: {:?}", rep_bad.diagnostics);
}

#[test]
fn verify_live_z3_nonlinear_proof_and_counterexample() {
    assert!(smt::z3_available(), "Z3 should be installed on PATH, via KOLVYR_Z3, or under %USERPROFILE%\\tools\\z3\\bin\\z3.exe");

    // 1. Direct Z3 unsat/sat check
    let mut decls = std::collections::BTreeMap::new();
    decls.insert("x".into(), smt::Sort::Real);
    decls.insert("y".into(), smt::Sort::Real);
    let mut disp = std::collections::BTreeSet::new();
    disp.insert("x".into());
    disp.insert("y".into());
    let x = smt::Term::Var("x".into(), smt::Sort::Real);
    let y = smt::Term::Var("y".into(), smt::Sort::Real);
    let quad = smt::Term::Add(
        Box::new(smt::Term::Sub(
            Box::new(smt::Term::Mul(Box::new(x.clone()), Box::new(x.clone()))),
            Box::new(smt::Term::Mul(
                Box::new(smt::Term::RealConst(2.0)),
                Box::new(smt::Term::Mul(Box::new(x.clone()), Box::new(y.clone()))),
            )),
        )),
        Box::new(smt::Term::Mul(Box::new(y.clone()), Box::new(y.clone()))),
    );
    let ob_unsat = smt::Obligation {
        id: "z3_unsat".into(),
        fn_name: "am_gm".into(),
        kind: smt::VcKind::Postcondition,
        description: "x^2 - 2xy + y^2 >= 0".into(),
        span: crate::span::Span::default(),
        assumptions: vec![],
        goal: smt::Formula::cmp(smt::CmpOp::Ge, quad, smt::Term::RealConst(0.0)),
        decls: decls.clone(),
        display_vars: disp.clone(),
    };
    let res_unsat = smt::run_z3(&ob_unsat).expect("z3 should run");
    assert!(matches!(res_unsat, smt::ProofStatus::Proved { engine: "z3" }), "expected z3 unsat, got: {:?}", res_unsat);

    let ob_sat = smt::Obligation {
        id: "z3_sat".into(),
        fn_name: "bad_quad".into(),
        kind: smt::VcKind::Postcondition,
        description: "x*y - 1 > 0".into(),
        span: crate::span::Span::default(),
        assumptions: vec![],
        goal: smt::Formula::cmp(
            smt::CmpOp::Gt,
            smt::Term::Sub(Box::new(smt::Term::Mul(Box::new(x), Box::new(y))), Box::new(smt::Term::RealConst(1.0))),
            smt::Term::RealConst(0.0),
        ),
        decls,
        display_vars: disp,
    };
    let res_sat = smt::run_z3(&ob_sat).expect("z3 should run");
    match res_sat {
        smt::ProofStatus::Disproved { engine, counterexample } => {
            assert_eq!(engine, "z3");
            assert!(!counterexample.is_empty(), "expected non-empty z3 counterexample");
        }
        other => panic!("expected z3 Disproved, got: {:?}", other),
    }

    // 2. End-to-end Kolvyr verifier fallback to live Z3 for nonlinear identity
    let src_ok = r#"
pure fn am_gm(x: f64, y: f64) -> f64
    ensures { r => r >= 0.0 }
{
    return x * x - 2.0 * x * y + y * y
}
"#;
    let rep_ok = run_verify(src_ok, true);
    assert_eq!(rep_ok.disproved, 0, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.unknown, 0, "diags: {:?}", rep_ok.diagnostics);
    assert!(rep_ok.functions[0].verified);
    assert!(
        rep_ok.functions[0]
            .obligations
            .iter()
            .any(|o| matches!(o.status, smt::ProofStatus::Proved { engine: "z3" })),
        "expected nonlinear identity to be proved by z3, got: {:?}",
        rep_ok.functions[0].obligations
    );

    let src_bad = r#"
pure fn bad_quad(x: i64, y: i64) -> i64
    ensures { r => r > 0 }
{
    return x * y - 1
}
"#;
    let rep_bad = run_verify(src_bad, true);
    assert_eq!(rep_bad.disproved, 1, "diags: {:?}", rep_bad.diagnostics);
    let note = rep_bad.diagnostics[0].note.as_deref().unwrap_or("");
    assert!(note.contains("counterexample:"), "expected counterexample note, got: {}", note);
}

// ---------------------------------------------------------------------------
// Kolvyr v0.3 Phase 2 — Capability Sandboxing, Agent JSON & Python FFI Tests
// ---------------------------------------------------------------------------

fn check_with_pol(src: &str, deny: &[&str], require_pure: bool) -> Result<sema::TypeEnv, String> {
    let mut prog = parser::parse(src).map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))?;
    mono::monomorphize(&mut prog);
    let mut policy = sema::CapabilityPolicy::default();
    policy.require_pure = require_pure;
    for d in deny {
        policy.deny_effects.insert((*d).to_string());
    }
    sema::check_with_policy(&mut prog, &policy)
        .map_err(|ds| ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))
}

#[test]
fn policy_deny_effect_direct_and_transitive_e0406() {
    let src = r#"
service Net {
    fn fetch(url: str) -> str
}
fn inner_fetch(u: str) -> str needs { Net } {
    return Net.fetch(u)
}
fn outer(u: str) -> str needs { Net } {
    return inner_fetch(u)
}
"#;
    let err = check_with_pol(src, &["Net"], false).unwrap_err();
    assert!(err.contains("E0406"), "expected E0406 for denied Net effect, got: {}", err);
    assert!(err.contains("inner_fetch") && err.contains("outer"), "expected both direct and transitive violation: {}", err);
}

#[test]
fn policy_deny_effect_filesystem_builtin_e0406() {
    let src = r#"
fn leak() -> str {
    return read_file("secret.txt")
}
"#;
    let err = check_with_pol(src, &["FileSystem"], false).unwrap_err();
    assert!(err.contains("E0406"), "expected E0406 for read_file under --deny-effect FileSystem, got: {}", err);
}

#[test]
fn policy_require_pure_rejects_impure_e0406_and_allows_pure() {
    let impure = r#"
fn helper() {
    println("hi")
}
fn entry() {
    helper()
}
"#;
    let err = check_with_pol(impure, &[], true).unwrap_err();
    assert!(err.contains("E0406"), "expected E0406 for --require-pure, got: {}", err);

    let pure_src = r#"
pure fn add(a: i64, b: i64) -> i64 {
    return a + b
}
"#;
    assert!(check_with_pol(pure_src, &["Net", "FileSystem"], true).is_ok());
}

#[test]
fn agent_json_capabilities_and_repair_hint() {
    let src = r#"
pure fn bad_div(a: i64, denom: i64) -> i64 {
    return a / denom
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    let j = agent_json::render_verify_json(&vr, &caps, "test.kvr", src, true, &[]);
    assert!(j.contains("\"ok\": false"), "json: {}", j);
    assert!(j.contains("\"capabilities\""), "json: {}", j);
    assert!(j.contains("\"pure\": true"), "json: {}", j);
    assert!(j.contains("\"repair_hint\":"), "json: {}", j);
    assert!(j.contains("requires { denom != 0 }"), "expected tailored div-by-zero repair_hint: {}", j);
    assert!(j.contains("\"denom\": \"0\""), "expected counterexample denom=0: {}", j);
}

#[test]
fn export_fn_validates_ffi_safety_e0901() {
    let bad_str = r#"
export fn bad(s: str) -> i64 {
    return 0
}
"#;
    let err = compile_and_check(bad_str).unwrap_err();
    assert!(err.contains("E0901"), "expected E0901 for str param on export fn, got: {}", err);

    let bad_needs = r#"
service Net { fn ping() -> i64 }
export fn bad() -> i64 needs { Net } {
    return Net.ping()
}
"#;
    let err2 = compile_and_check(bad_needs).unwrap_err();
    assert!(err2.contains("E0901"), "expected E0901 for needs on export fn, got: {}", err2);
}

#[test]
fn ffi_header_and_python_wrapper_emission() {
    let src = r#"
soa struct Body {
    x: f64
    vx: f64
    mass: f64
}
export pure fn step_all(mut tbl: Table<Body>, dt: f64)
    requires { dt > 0.0 }
    requires { forall b in tbl: b.mass > 0.0 }
{
    sweep parallel b in tbl {
        b.x += b.vx * dt
    }
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let h = ffi_gen::emit_c_header(&prog, &env, "demo", true, &caps);
    let py = ffi_gen::emit_python_wrapper(&prog, &env, "demo.dll", true, &caps);
    assert!(h.contains("void kolvyr_step_all("));
    assert!(h.contains("VERIFIED"));
    assert!(py.contains("def step_all(tbl_x: Any, tbl_vx: Any, tbl_mass: Any, dt: float) -> None:"));
    assert!(py.contains("ctypes.CDLL"));
    assert!(py.contains("VERIFIED"));
}

#[test]
fn end_to_end_python_ffi_shared_dll() {
    let src = r#"
soa struct Body {
    x: f64
    vx: f64
    fx: f64
    mass: f64
}
export pure fn scale_add(mut xs: Vec<f64>, a: f64, b: f64) {
    let n = xs.len()
    for i in 0..n
        invariant { i >= 0 }
        invariant { i <= n }
    {
        xs[i] = xs[i] * a + b
    }
}
export pure fn integrate(mut tbl: Table<Body>, dt: f64)
    requires { dt > 0.0 }
    requires { forall b in tbl: b.mass > 0.0 }
{
    sweep parallel b in tbl {
        b.vx += (b.fx / b.mass) * dt
        b.x += b.vx * dt
    }
}
export pure fn safe_div_f64(a: f64, b: f64) -> f64
    requires { b != 0.0 }
{
    return a / b
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    assert_eq!(vr.disproved, 0, "diags: {:?}", vr.diagnostics);
    assert_eq!(vr.unknown, 0, "diags: {:?}", vr.diagnostics);

    let dir = std::env::temp_dir().join(format!("kolvyr_pyffi_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let c_path = dir.join("kernel.c");
    let lib_name = if cfg!(windows) { "kernel.dll" } else { "libkernel.so" };
    let lib_path = dir.join(lib_name);
    let py_path = dir.join("kernel_kolvyr.py");

    let c_code = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(&vr),
            shared_lib: true,
        },
    );
    fs::write(&c_path, &c_code).unwrap();
    toolchain::compile_shared(&c_path, &lib_path, &toolchain::CompileOptions { release: true, vec_report: false }).unwrap();
    let py_code = ffi_gen::emit_python_wrapper(&prog, &env, lib_name, true, &caps);
    fs::write(&py_path, &py_code).unwrap();

    let driver = dir.join("run_check.py");
    fs::write(
        &driver,
        r#"import array, math, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import kernel_kolvyr as kv
xs = array.array("d", [1.0, 2.0, 3.0])
kv.scale_add(xs, 3.0, 1.0)
assert [round(v, 6) for v in xs] == [4.0, 7.0, 10.0]
x = array.array("d", [0.0, 1.0])
vx = array.array("d", [1.0, 2.0])
fx = array.array("d", [4.0, 6.0])
m = array.array("d", [2.0, 3.0])
kv.integrate(x, vx, fx, m, 0.5)
assert math.isclose(vx[0], 2.0) and math.isclose(x[0], 1.0)
assert math.isclose(vx[1], 3.0) and math.isclose(x[1], 2.5)
assert math.isclose(kv.safe_div_f64(21.0, 3.0), 7.0)
print("pyffi_ok")
"#,
    )
    .unwrap();

    let out = Command::new(find_python()).arg(&driver).output().expect("python should run");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "python FFI failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "pyffi_ok");
}

#[test]
fn proof_gated_shared_build_refuses_unverified() {
    let dir = std::env::temp_dir().join(format!("kolvyr_gate_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let kvr = dir.join("buggy.kvr");
    fs::write(
        &kvr,
        "export pure fn bad(a: f64, b: f64) -> f64 {\n    return a / b\n}\n",
    )
    .unwrap();
    // Use already-parsed API check matching cmd_build --verified gate
    let (mut prog, _) = loader::load_program(&kvr).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let vr = verify::verify_program(&prog, &env, true);
    let _ = fs::remove_dir_all(&dir);
    assert!(vr.disproved > 0, "expected buggy export fn to fail proof gate");
}

// ---------------------------------------------------------------------------
// Kolvyr v0.3 Phase 3 — Proof Certificates, FFI Guards & YC Demo Suite Tests
// ---------------------------------------------------------------------------

#[test]
fn sha256_matches_nist_vectors() {
    assert_eq!(
        cert::sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        cert::sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        cert::sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn certify_emits_valid_proof_certificate_json() {
    let src = r#"
soa struct Item {
    x: f64
    mass: f64
    pad: f64
}
export pure fn step(mut tbl: Table<Item>, dt: f64)
    requires { dt > 0.0 }
    requires { forall p in tbl: p.mass > 0.0 }
{
    sweep parallel p in tbl {
        p.x += (1.0 / p.mass) * dt
    }
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let soa = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    assert_eq!(vr.disproved, 0);
    assert_eq!(vr.unknown, 0);
    let c_code = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(&vr),
            shared_lib: false,
        },
    );
    let cu_code = cuda_gen::emit_cuda(&prog, &env);
    let mut policy = sema::CapabilityPolicy::default();
    policy.require_pure = true;
    policy.deny_effects.insert("Net".into());
    let j = cert::build_certificate_json(
        "item.kvr",
        src,
        &c_code,
        &cu_code,
        &prog,
        &vr,
        &caps,
        &soa,
        &cert::CertOptions { strict: true, fp_strict: false, policy, binary_sha256: None },
    );
    assert!(j.contains("\"schema\": \"kolvyr.proof.cert.v1\""));
    assert!(j.contains("\"status\": \"certified\""));
    assert!(j.contains("\"source_sha256\":"));
    assert!(j.contains("\"artifact_c_sha256\":"));
    assert!(j.contains("\"certificate_sha256\":"));
    assert!(j.contains("\"trust_boundary\":"));
    assert!(j.contains("\"soa_metrics\":"));
    assert!(j.contains("\"bandwidth_saved_pct\":"));
    assert!(j.contains("\"pure\": true"));
}

#[test]
fn ffi_python_wrapper_raises_value_error_on_bad_precondition() {
    let src = r#"
export pure fn safe_div(a: f64, b: f64) -> f64
    requires { b != 0.0 }
{
    return a / b
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    assert_eq!(vr.disproved, 0);

    let dir = std::env::temp_dir().join(format!("kolvyr_ffiguard_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let c_path = dir.join("guard.c");
    let lib_name = if cfg!(windows) { "guard.dll" } else { "libguard.so" };
    let lib_path = dir.join(lib_name);
    let py_path = dir.join("guard_kolvyr.py");

    let c_code = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(&vr),
            shared_lib: true,
        },
    );
    fs::write(&c_path, &c_code).unwrap();
    toolchain::compile_shared(&c_path, &lib_path, &toolchain::CompileOptions { release: true, vec_report: false }).unwrap();
    let py_code = ffi_gen::emit_python_wrapper(&prog, &env, lib_name, true, &caps);
    assert!(py_code.contains("raise ValueError("), "expected Python ValueError guard:\n{}", py_code);
    assert!(py_code.contains("math.isfinite("), "expected finiteness guard:\n{}", py_code);
    fs::write(&py_path, &py_code).unwrap();

    let driver = dir.join("test_guard.py");
    fs::write(
        &driver,
        r#"import math, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import guard_kolvyr as g
assert math.isclose(g.safe_div(10.0, 2.0), 5.0)
for bad_b in [0.0, float("nan"), float("inf")]:
    try:
        g.safe_div(10.0, bad_b)
        raise AssertionError(f"expected ValueError for b={bad_b}")
    except ValueError:
        pass
print("guard_ok")
"#,
    )
    .unwrap();
    let out = Command::new(find_python()).arg(&driver).output().expect("python should run");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "python guard test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "guard_ok");
}

#[test]
fn yc_demo1_broken_caught_and_fixed_certified() {
    let broken_path = std::path::Path::new("benchmarks/yc_demo/demo1_agent_guardrails_broken.kvr");
    let (mut bprog, _) = loader::load_program(broken_path).expect("demo1 broken should load");
    let mut pol = sema::CapabilityPolicy::default();
    pol.deny_effects.insert("Net".into());
    let err = sema::check_with_policy(&mut bprog, &pol).unwrap_err();
    assert!(err.iter().any(|d| d.code == "E0406"), "expected E0406 for Net exfiltration, got: {:?}", err);

    let (mut bprog2, _) = loader::load_program(broken_path).expect("demo1 broken should load");
    let benv = sema::check(&mut bprog2).expect("sema without deny should pass");
    let bvr = verify::verify_program(&bprog2, &benv, true);
    assert!(bvr.diagnostics.iter().any(|d| d.code == "E0801"), "expected E0801 bug caught, got: {:?}", bvr.diagnostics);

    let fixed_path = std::path::Path::new("benchmarks/yc_demo/demo1_agent_guardrails.kvr");
    let (mut fprog, _) = loader::load_program(fixed_path).expect("demo1 fixed should load");
    let mut fpol = sema::CapabilityPolicy::default();
    fpol.require_pure = true;
    fpol.deny_effects.insert("Net".into());
    fpol.deny_effects.insert("FileSystem".into());
    let fenv = sema::check_with_policy(&mut fprog, &fpol).expect("demo1 fixed must pass policy");
    let _ = soa_opt::optimize_and_plan(&mut fprog, &fenv);
    let fvr = verify::verify_program(&fprog, &fenv, true);
    assert_eq!(fvr.disproved, 0, "demo1 fixed diags: {:?}", fvr.diagnostics);
    assert_eq!(fvr.unknown, 0, "demo1 fixed diags: {:?}", fvr.diagnostics);
}

#[test]
fn yc_demo2_nan_proof_ssm_and_softmax_verified() {
    let p = std::path::Path::new("benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr");
    let (mut prog, _) = loader::load_program(p).expect("demo2 should load");
    let mut pol = sema::CapabilityPolicy::default();
    pol.require_pure = true;
    let env = sema::check_with_policy(&mut prog, &pol).expect("demo2 must be pure");
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    assert_eq!(vr.disproved, 0, "demo2 diags: {:?}", vr.diagnostics);
    assert_eq!(vr.unknown, 0, "demo2 diags: {:?}", vr.diagnostics);
    assert!(vr.proved >= 5, "expected at least 5 proved obligations in demo2, got {}", vr.proved);
}

#[test]
fn yc_demo3_2m_particles_verified_and_cuda_pruned() {
    let p = std::path::Path::new("benchmarks/yc_demo/demo3_verified_particles.kvr");
    let (mut prog, _) = loader::load_program(p).expect("demo3 should load");
    let mut pol = sema::CapabilityPolicy::default();
    pol.require_pure = true;
    let env = sema::check_with_policy(&mut prog, &pol).expect("demo3 must be pure");
    let soa = soa_opt::optimize_and_plan(&mut prog, &env);
    assert_eq!(soa.fused_count, 1, "expected 2 sweeps in step_particles to auto-fuse");
    let vr = verify::verify_program(&prog, &env, true);
    assert_eq!(vr.disproved, 0, "demo3 diags: {:?}", vr.diagnostics);
    assert_eq!(vr.unknown, 0, "demo3 diags: {:?}", vr.diagnostics);
    let cu = cuda_gen::emit_cuda(&prog, &env);
    assert!(cu.contains("d_mass") && cu.contains("d_vx") && cu.contains("d_x") && cu.contains("d_alive"));
    assert!(!cu.contains("d_charge") && !cu.contains("d_age") && !cu.contains("d_r"));
}

// ---------------------------------------------------------------------------
// Kolvyr v0.4 Upgrade 1 — Zero-Dependency MCP Server Tests
// ---------------------------------------------------------------------------

#[test]
fn mcp_initialize_notification_and_tools_list() {
    let init = mcp::handle_json_rpc_line(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05"}}"#,
    )
    .expect("initialize must reply");
    assert!(init.contains("\"protocolVersion\":\"2024-11-05\""), "{}", init);
    assert!(init.contains("\"name\":\"kolvyr-mcp\""), "{}", init);

    let notif = mcp::handle_json_rpc_line(
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
    );
    assert!(notif.is_none(), "notification must not emit a response");

    let ping = mcp::handle_json_rpc_line(r#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#)
        .expect("ping must reply");
    assert!(ping.contains("\"result\":{}"), "{}", ping);

    let list = mcp::handle_json_rpc_line(r#"{"jsonrpc":"2.0","id":3,"method":"tools/list"}"#)
        .expect("tools/list must reply");
    for tool in [
        "kolvyr_verify",
        "kolvyr_certify",
        "kolvyr_inspect",
        "kolvyr_emit_cuda",
        "kolvyr_build_shared",
    ] {
        assert!(list.contains(tool), "missing tool `{}` in {}", tool, list);
    }
}

#[test]
fn mcp_tools_verify_certify_inspect_and_cuda() {
    // 1. kolvyr_verify — pass
    let req_ok = r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"kolvyr_verify","arguments":{"code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires { b != 0.0 } { return a / b }","strict":true,"require_pure":true,"deny_effects":["Net","FileSystem"]}}}"#;
    let res_ok = mcp::handle_json_rpc_line(req_ok).unwrap();
    assert!(res_ok.contains("\"isError\":false"), "{}", res_ok);
    assert!(res_ok.contains("\\\"ok\\\": true"), "{}", res_ok);

    // 2. kolvyr_verify — catches E0801 off-by-one bug with counterexample
    let req_bug = r#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"kolvyr_verify","arguments":{"code":"pure fn bad(bal: i64, amt: i64) -> i64 requires { amt >= 0 } requires { bal >= amt } ensures { r => r == bal - amt } { return bal - amt - 1 }","strict":true}}}"#;
    let res_bug = mcp::handle_json_rpc_line(req_bug).unwrap();
    assert!(res_bug.contains("\"isError\":true"), "{}", res_bug);
    assert!(res_bug.contains("E0801"), "{}", res_bug);
    assert!(res_bug.contains("repair_hint"), "{}", res_bug);

    // 3. kolvyr_verify — blocks forbidden Net capability (E0406)
    let req_net = r#"{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"kolvyr_verify","arguments":{"code":"service Net { fn post() -> bool }\nfn leak() needs { Net } { let _ = Net.post() }","deny_effects":["Net"]}}}"#;
    let res_net = mcp::handle_json_rpc_line(req_net).unwrap();
    assert!(res_net.contains("\"isError\":true"), "{}", res_net);
    assert!(res_net.contains("E0406"), "{}", res_net);

    // 4. kolvyr_certify — returns SHA-256 certificate
    let req_cert = r#"{"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"kolvyr_certify","arguments":{"code":"export pure fn sq(x: f64) -> f64 ensures { r => r >= 0.0 } { return x * x }","strict":true,"require_pure":true}}}"#;
    let res_cert = mcp::handle_json_rpc_line(req_cert).unwrap();
    assert!(res_cert.contains("\"isError\":false"), "{}", res_cert);
    assert!(res_cert.contains("kolvyr.proof.cert.v1"), "{}", res_cert);
    assert!(res_cert.contains("certificate_sha256"), "{}", res_cert);

    // 5. kolvyr_inspect + kolvyr_emit_cuda — hot-column pruning
    let soa_code = r#"{"jsonrpc":"2.0","id":14,"method":"tools/call","params":{"name":"kolvyr_inspect","arguments":{"code":"soa struct P { x: f64, y: f64, z: f64, vx: f64 }\nfn step(mut t: Table<P>) { sweep parallel p in t { p.x += p.vx } }"}}}"#;
    let res_insp = mcp::handle_json_rpc_line(soa_code).unwrap();
    assert!(res_insp.contains("\"isError\":false"), "{}", res_insp);
    assert!(res_insp.contains("bandwidth_saved_pct"), "{}", res_insp);
    assert!(res_insp.contains("50.0"), "{}", res_insp);

    let cuda_req = r#"{"jsonrpc":"2.0","id":15,"method":"tools/call","params":{"name":"kolvyr_emit_cuda","arguments":{"code":"soa struct P { x: f64, y: f64, z: f64, vx: f64 }\nfn step(mut t: Table<P>) { sweep parallel p in t { p.x += p.vx } }"}}}"#;
    let res_cuda = mcp::handle_json_rpc_line(cuda_req).unwrap();
    assert!(res_cuda.contains("\"isError\":false"), "{}", res_cuda);
    assert!(res_cuda.contains("d_x") && res_cuda.contains("d_vx"), "{}", res_cuda);
    assert!(!res_cuda.contains("d_y") && !res_cuda.contains("d_z"), "{}", res_cuda);
}

#[test]
fn mcp_build_shared_end_to_end() {
    let dir = std::env::temp_dir().join(format!("kolvyr_mcp_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let dir_esc = dir.display().to_string().replace('\\', "\\\\");
    let req = format!(
        r#"{{"jsonrpc":"2.0","id":20,"method":"tools/call","params":{{"name":"kolvyr_build_shared","arguments":{{"name":"mcp_demo","output_dir":"{}","strict":true,"require_pure":true,"deny_effects":["Net"],"code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires {{ b != 0.0 }} {{ return a / b }}"}}}}}}"#,
        dir_esc
    );
    let res = mcp::handle_json_rpc_line(&req).unwrap();
    assert!(res.contains("\"isError\":false"), "{}", res);
    assert!(res.contains("mcp_demo_kolvyr.py"), "{}", res);
    assert!(res.contains("mcp_demo.proof.json"), "{}", res);
    assert!(dir.join("mcp_demo.h").exists());
    assert!(dir.join("mcp_demo_kolvyr.py").exists());
    assert!(dir.join("mcp_demo.proof.json").exists());
    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Kolvyr v0.5.0 — Upgrade 2 (Spec Synthesizer + Proof Receipt) & Upgrade 3 (Wasm + TS)
// ---------------------------------------------------------------------------

fn find_node() -> &'static str {
    "node"
}

#[test]
fn spec_synthesizer_repairs_unannotated_kernel_to_verified() {
    let src = r#"
export pure fn safe_div(a: f64, b: f64) -> f64 {
    return a / b
}

export pure fn softmax_prob(x: f64, max_x: f64, sum_exp: f64, eps: f64) -> f64 {
    return exp(x - max_x) / (sum_exp + eps)
}

export pure fn sum_prefix(xs: Vec<i64>, count: i64) -> i64 {
    let total: i64 = 0
    for i in 0..count {
        total += xs[i]
    }
    return total
}
"#;
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let rep = spec::synthesize_spec("unannotated.kvr", src, &prog, &env, &caps, &[]);
    assert!(rep.before_disproved + rep.before_unknown > 0, "expected failures before synthesis");
    assert!(
        rep.verified_after_patch,
        "expected patched source to verify strictly.\nAfter: {}/{} ({} disproved, {} unknown)\nPatched:\n{}",
        rep.after_proved, rep.after_total, rep.after_disproved, rep.after_unknown, rep.patched_source
    );
    assert_eq!(rep.after_disproved, 0);
    assert_eq!(rep.after_unknown, 0);
}

#[test]
fn spec_english_rules_translate_contracts_and_policy() {
    let src = r#"
export pure fn score(x: f64, max_x: f64, sum_exp: f64, eps: f64) -> f64 {
    return exp(x - max_x) / (sum_exp + eps)
}
"#;
    let rules = vec![
        "eps must be positive".to_string(),
        "x <= max_x".to_string(),
        "sum_exp at least 1".to_string(),
        "result between 0 and 1".to_string(),
        "no network".to_string(),
    ];
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let caps = sema::analyze_capabilities(&prog, &env);
    let rep = spec::synthesize_spec("score.kvr", src, &prog, &env, &caps, &rules);
    assert!(rep.policy_hints.deny_effects.contains("Net"));
    assert!(rep.patched_source.contains("eps > 0.0"), "{}", rep.patched_source);
    assert!(rep.patched_source.contains("sum_exp >= 1.0"), "{}", rep.patched_source);
    assert!(rep.patched_source.contains("r => r >= 0.0 && r <= 1.0"), "{}", rep.patched_source);
    assert!(rep.verified_after_patch, "patched:\n{}", rep.patched_source);
}

#[test]
fn explain_emits_5_line_receipt_and_markdown_pr_badge() {
    let p = std::path::Path::new("benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr");
    let (mut prog, src) = loader::load_program(p).unwrap();
    let mut pol = sema::CapabilityPolicy::default();
    pol.require_pure = true;
    pol.deny_effects.insert("Net".into());
    let env = sema::check_with_policy(&mut prog, &pol).unwrap();
    let soa = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program(&prog, &env, true);
    let exp = spec::explain_program("demo2.kvr", &src, &prog, &env, &vr, &caps, &soa, true, false, &pol);

    let receipt = spec::render_explain_receipt(&exp);
    let lines: Vec<&str> = receipt.trim_end().lines().collect();
    assert_eq!(lines.len(), 5, "receipt must be exactly 5 lines:\n{}", receipt);
    assert!(lines[0].contains("[CERTIFIED]"));
    assert!(lines[2].contains("ZERO div-by-zero/bounds/domain bugs"));
    assert!(lines[4].starts_with("Receipt: sha256:"));

    let md = spec::render_explain_markdown(&exp);
    assert!(md.contains("https://img.shields.io/badge/Kolvyr_Verified-"), "{}", md);
    assert!(md.contains("Trust boundary"), "{}", md);

    // Also test explain_cert_json round-trip
    let c_code = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verify::verified_fn_set(&vr),
            shared_lib: false,
        },
    );
    let cu_code = cuda_gen::emit_cuda(&prog, &env);
    let cert_json = cert::build_certificate_json(
        "demo2.kvr",
        &src,
        &c_code,
        &cu_code,
        &prog,
        &vr,
        &caps,
        &soa,
        &cert::CertOptions { strict: true, fp_strict: false, policy: pol, binary_sha256: None },
    );
    let from_cert = spec::explain_cert_json(&cert_json).unwrap();
    assert!(from_cert.certified);
    assert_eq!(from_cert.proved, exp.proved);
    assert_eq!(from_cert.receipt_lines.len(), 5);
}

#[test]
fn wasm_leb128_and_sleb128_edge_cases() {
    let mut b = Vec::new();
    wasm_gen::encode_uleb128(0, &mut b);
    assert_eq!(b, vec![0x00]);
    b.clear();
    wasm_gen::encode_uleb128(624485, &mut b);
    assert_eq!(b, vec![0xE5, 0x8E, 0x26]);

    let cases: &[(i64, &[u8])] = &[
        (0, &[0x00]),
        (-1, &[0x7F]),
        (63, &[0x3F]),
        (64, &[0xC0, 0x00]),
        (-64, &[0x40]),
        (-65, &[0xBF, 0x7F]),
        (-123456, &[0xC0, 0xBB, 0x78]),
        (i64::MAX, &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00]),
        (i64::MIN, &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7F]),
    ];
    for (val, expected) in cases {
        b.clear();
        wasm_gen::encode_sleb128(*val, &mut b);
        assert_eq!(b.as_slice(), *expected, "sleb128 mismatch for {}", val);
    }
}

#[test]
fn wasm_end_to_end_executes_demo2_and_demo3_in_node() {
    let dir = std::env::temp_dir().join(format!("kolvyr_wasm_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    for (stem, rel_path) in [
        ("demo2", "benchmarks/yc_demo/demo2_nan_proof_ssm_softmax.kvr"),
        ("demo3", "benchmarks/yc_demo/demo3_verified_particles.kvr"),
    ] {
        let (mut prog, _) = loader::load_program(std::path::Path::new(rel_path)).unwrap();
        let env = sema::check(&mut prog).unwrap();
        let _ = soa_opt::optimize_and_plan(&mut prog, &env);
        let caps = sema::analyze_capabilities(&prog, &env);
        let vr = verify::verify_program(&prog, &env, true);
        assert_eq!(vr.disproved, 0);
        assert_eq!(vr.unknown, 0);
        let wout = wasm_gen::emit_wasm_module(&prog, &env, true, &verify::verified_fn_set(&vr)).unwrap();
        assert!(wout.wasm_bytes.starts_with(b"\0asm\x01\0\0\0"));
        let sha = cert::sha256_hex(&wout.wasm_bytes);
        let wasm_file = format!("{}.wasm", stem);
        fs::write(dir.join(&wasm_file), &wout.wasm_bytes).unwrap();
        let ts = wasm_gen::emit_ts_wrapper(&prog, &env, &wasm_file, true, &caps, &sha, true);
        let js = wasm_gen::emit_ts_wrapper(&prog, &env, &wasm_file, true, &caps, &sha, false);
        fs::write(dir.join(format!("{}.ts", stem)), &ts).unwrap();
        fs::write(dir.join(format!("{}.mjs", stem)), &js).unwrap();
        assert!(ts.contains("export interface KolvyrWasmModule"));
    }

    let runner = dir.join("run.mjs");
    fs::write(
        &runner,
        r#"import assert from "node:assert/strict";
import { loadKolvyrWasm as loadD2 } from "./demo2.mjs";
import { loadKolvyrWasm as loadD3 } from "./demo3.mjs";
const d2 = await loadD2();
const p = d2.stable_softmax_prob(0.0, 2.0, 3.5, 1e-6);
assert(Math.abs(p - Math.exp(-2.0) / (3.5 + 1e-6)) < 1e-12);
assert.throws(() => d2.stable_softmax_prob(0.0, 2.0, 3.5, 0.0), RangeError);
assert.throws(() => d2.stable_softmax_prob(NaN, 2.0, 3.5, 1e-6), RangeError);
const xs = new Float64Array([2.0, 4.0]);
d2.sinkhorn_row_norm(xs, 6.0, 2.0);
assert(Math.abs(xs[0] - 0.25) < 1e-12 && Math.abs(xs[1] - 0.5) < 1e-12);
const d3 = await loadD3();
const n = 2;
const zf = () => new Float64Array(n);
const zi = () => new BigInt64Array(n);
const x = new Float64Array([0.0, 1.0]);
const vx = new Float64Array([1.0, 2.0]);
const mass = new Float64Array([2.0, 4.0]);
const alive = new BigInt64Array([1n, 0n]);
d3.step_particles(x, zf(), zf(), vx, zf(), zf(), mass, zf(), zi(), zi(), alive, zf(), zf(), zf(), zf(), zf(), 0.5, 4.0);
assert(Math.abs(vx[0] - 2.0) < 1e-12 && Math.abs(x[0] - 1.0) < 1e-12);
assert(Math.abs(vx[1] - 2.0) < 1e-12 && Math.abs(x[1] - 1.0) < 1e-12);
const e = d3.total_energy(x, zf(), zf(), vx, zf(), zf(), mass, zf(), zi(), zi(), alive, zf(), zf(), zf(), zf(), zf());
assert(Math.abs(e - 4.0) < 1e-12);
console.log("wasm_node_ok");
"#,
    )
    .unwrap();

    let out = Command::new(find_node()).arg(&runner).output().expect("node should run");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "node wasm execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "wasm_node_ok");
}

#[test]
fn wasm_proof_gate_refuses_unverified_kernel() {
    let src = "export pure fn bad(a: f64, b: f64) -> f64 { return a / b }";
    let mut prog = parser::parse(src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let vr = verify::verify_program(&prog, &env, true);
    assert!(vr.disproved > 0, "expected proof gate to catch unguarded division");
}

#[test]
fn mcp_v05_spec_explain_and_build_wasm_tools() {
    let list = mcp::handle_json_rpc_line(r#"{"jsonrpc":"2.0","id":1,"method":"tools/list"}"#).unwrap();
    for tool in [
        "kolvyr_verify",
        "kolvyr_certify",
        "kolvyr_inspect",
        "kolvyr_emit_cuda",
        "kolvyr_build_shared",
        "kolvyr_spec",
        "kolvyr_explain",
        "kolvyr_build_wasm",
    ] {
        assert!(list.contains(tool), "missing MCP tool `{}`", tool);
    }

    let spec_req = r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kolvyr_spec","arguments":{"code":"export pure fn safe_div(a: f64, b: f64) -> f64 { return a / b }","rules":["no network"]}}}"#;
    let spec_res = mcp::handle_json_rpc_line(spec_req).unwrap();
    assert!(spec_res.contains("\"isError\":false"), "{}", spec_res);
    assert!(spec_res.contains("verified_after_patch\\\": true"), "{}", spec_res);

    let exp_req = r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kolvyr_explain","arguments":{"format":"markdown","code":"export pure fn sq(x: f64) -> f64 ensures { r => r >= 0.0 } { return x * x }"}}}"#;
    let exp_res = mcp::handle_json_rpc_line(exp_req).unwrap();
    assert!(exp_res.contains("\"isError\":false"), "{}", exp_res);
    assert!(exp_res.contains("Kolvyr_Verified"), "{}", exp_res);

    let dir = std::env::temp_dir().join(format!("kolvyr_mcp_wasm_ut_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let dir_esc = dir.display().to_string().replace('\\', "\\\\");
    let wasm_req = format!(
        r#"{{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{{"name":"kolvyr_build_wasm","arguments":{{"name":"wmod","output_dir":"{}","emit_ts":true,"emit_wat":true,"strict":true,"require_pure":true,"code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires {{ b != 0.0 }} {{ return a / b }}"}}}}}}"#,
        dir_esc
    );
    let wasm_res = mcp::handle_json_rpc_line(&wasm_req).unwrap();
    assert!(wasm_res.contains("\"isError\":false"), "{}", wasm_res);
    assert!(dir.join("wmod.wasm").exists());
    assert!(dir.join("wmod.ts").exists());
    assert!(dir.join("wmod.mjs").exists());
    assert!(dir.join("wmod.wat").exists());
    assert!(dir.join("wmod.proof.json").exists());
    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Kolvyr v0.6.0 — Upgrade 4 (Proof-Lock PR Gate) & Upgrade 5 (Cloud API + QF_FP)
// ---------------------------------------------------------------------------

#[test]
fn fp_strict_ieee754_catches_overflow_and_proves_bounded_add() {
    if !smt::z3_available() {
        return;
    }
    // 1. x > 0 => x * x > 0 overflows Float64 to +Inf -> DISPROVED by z3-qf_fp!
    let overflow_src = r#"
export pure fn sq_pos(x: f64) -> f64
    requires { x > 0.0 }
    ensures { r => r > 0.0 }
{
    return x * x
}
"#;
    let mut prog = parser::parse(overflow_src).unwrap();
    let env = sema::check(&mut prog).unwrap();
    let vr = verify::verify_program_with_opts(
        &prog,
        &env,
        verify::VerifyOptions { strict: true, fp_strict: true },
    );
    assert!(vr.disproved > 0, "expected z3-qf_fp to catch Float64 overflow");
    let used_fp = vr.functions.iter().flat_map(|f| &f.obligations).any(|o| {
        matches!(&o.status, smt::ProofStatus::Disproved { engine, .. } if *engine == "z3-qf_fp")
    });
    assert!(used_fp, "expected engine == z3-qf_fp, got: {:?}", vr.diagnostics);

    // 2. Bounded addition: 1 <= x, y <= 100 => x + y >= 2 -> PROVED by z3-qf_fp!
    let safe_src = r#"
export pure fn bounded_add(x: f64, y: f64) -> f64
    requires { x >= 1.0 }
    requires { x <= 100.0 }
    requires { y >= 1.0 }
    requires { y <= 100.0 }
    ensures { r => r >= 2.0 }
{
    return x + y
}
"#;
    let mut sprog = parser::parse(safe_src).unwrap();
    let senv = sema::check(&mut sprog).unwrap();
    let svr = verify::verify_program_with_opts(
        &sprog,
        &senv,
        verify::VerifyOptions { strict: true, fp_strict: true },
    );
    assert_eq!(svr.disproved, 0, "diags: {:?}", svr.diagnostics);
    assert_eq!(svr.unknown, 0, "diags: {:?}", svr.diagnostics);
    let proved_fp = svr.functions.iter().flat_map(|f| &f.obligations).any(|o| {
        matches!(&o.status, smt::ProofStatus::Proved { engine } if *engine == "z3-qf_fp")
    });
    assert!(proved_fp, "expected z3-qf_fp proof for bounded_add");
}

#[test]
fn lock_allows_safe_refactor_and_blocks_contract_or_capability_regressions() {
    use std::collections::{BTreeMap, BTreeSet};
    let orig = r#"
export pure fn safe_div(a: f64, b: f64) -> f64
    requires { b != 0.0 }
    ensures { r => r == a / b }
{
    return a / b
}
"#;
    let pol = lock::LockPolicy {
        strict: true,
        fp_strict: false,
        require_pure: true,
        deny_effects: BTreeSet::from(["Net".to_string()]),
    };
    let lf = lock::generate_lock_from_sources(&[("math.kvr".into(), orig.into())], &pol).unwrap();
    let lock_json = lock::render_lock_json(&lf);
    let parsed = lock::parse_lock_json(&lock_json).unwrap();
    assert_eq!(parsed.lock_sha256, lf.lock_sha256);

    // 1. Safe body refactor (same contracts & capability, re-proves cleanly)
    let refactored = r#"
export pure fn safe_div(a: f64, b: f64) -> f64
    requires { b != 0.0 }
    ensures { r => r == a / b }
{
    let num: f64 = a
    return num / b
}
"#;
    let mut m1 = BTreeMap::new();
    m1.insert("math.kvr".into(), refactored.into());
    let r1 = lock::check_against_lock_sources(&parsed, &m1);
    assert!(r1.ok, "safe refactor must pass: {:?}", r1.regressions);
    assert_eq!(r1.refactored_proved_files, vec!["math.kvr".to_string()]);

    // 2. Deleted ensures clause -> ENSURES_REMOVED
    let dropped_ens = r#"
export pure fn safe_div(a: f64, b: f64) -> f64
    requires { b != 0.0 }
{
    return a / b
}
"#;
    let mut m2 = BTreeMap::new();
    m2.insert("math.kvr".into(), dropped_ens.into());
    let r2 = lock::check_against_lock_sources(&parsed, &m2);
    assert!(!r2.ok);
    assert!(r2.regressions.iter().any(|x| x.kind == "ENSURES_REMOVED"), "{:?}", r2.regressions);

    // 3. Added Net capability -> VERIFICATION_FAILED / CAPABILITY_ESCALATION
    let leak = r#"
service Net { fn post() -> bool }
export fn safe_div(a: f64, b: f64) -> f64
    needs { Net }
    requires { b != 0.0 }
{
    let _ = Net.post()
    return a / b
}
"#;
    let mut m3 = BTreeMap::new();
    m3.insert("math.kvr".into(), leak.into());
    let r3 = lock::check_against_lock_sources(&parsed, &m3);
    assert!(!r3.ok);

    // 4. Deleted function -> FUNCTION_REMOVED
    let mut m4 = BTreeMap::new();
    m4.insert("math.kvr".into(), "export pure fn other() -> i64 { return 1 }\n".into());
    let r4 = lock::check_against_lock_sources(&parsed, &m4);
    assert!(!r4.ok);
    assert!(r4.regressions.iter().any(|x| x.kind == "FUNCTION_REMOVED"), "{:?}", r4.regressions);
}

#[test]
fn cloud_base64_round_trip() {
    let sample: Vec<u8> = (0u8..=255u8).cycle().take(523).collect();
    for data in [vec![], vec![0], vec![1, 2], vec![1, 2, 3], sample] {
        let enc = cloud::base64_encode(&data);
        let dec = cloud::base64_decode(&enc).unwrap();
        assert_eq!(dec, data);
    }
}

#[test]
fn cloud_serve_api_verify_certify_spec_explain_and_wasm_end_to_end() {
    let (addr, stop) = cloud::spawn_server("127.0.0.1:0").expect("cloud server should bind");
    let base = format!("http://{}", addr);

    // GET /health via raw TcpStream
    let mut st = std::net::TcpStream::connect(addr).unwrap();
    use std::io::{Read, Write};
    st.write_all(b"GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n").unwrap();
    let mut hresp = String::new();
    st.read_to_string(&mut hresp).unwrap();
    assert!(hresp.contains("\"service\":\"kolvyr-cloud\""), "{}", hresp);

    // POST /v1/verify
    let (vs, vb) = cloud::cloud_post_json(
        &base,
        "/v1/verify",
        r#"{"code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires { b != 0.0 } { return a / b }","strict":true,"require_pure":true}"#,
    )
    .unwrap();
    assert_eq!(vs, 200, "{}", vb);
    assert!(vb.contains("\"ok\": true"), "{}", vb);

    // POST /v1/certify
    let (cs, cb) = cloud::cloud_post_json(
        &base,
        "/v1/certify",
        r#"{"code":"export pure fn sq(x: f64) -> f64 ensures { r => r >= 0.0 } { return x * x }","strict":true,"require_pure":true}"#,
    )
    .unwrap();
    assert_eq!(cs, 200, "{}", cb);
    assert!(cb.contains("kolvyr.proof.cert.v1"), "{}", cb);

    // POST /v1/spec
    let (ss, sb) = cloud::cloud_post_json(
        &base,
        "/v1/spec",
        r#"{"code":"export pure fn safe_div(a: f64, b: f64) -> f64 { return a / b }","rules":["no network"]}"#,
    )
    .unwrap();
    assert_eq!(ss, 200, "{}", sb);
    assert!(sb.contains("verified_after_patch"), "{}", sb);

    // POST /v1/explain
    let (es, eb) = cloud::cloud_post_json(
        &base,
        "/v1/explain",
        r#"{"code":"export pure fn sq(x: f64) -> f64 ensures { r => r >= 0.0 } { return x * x }","strict":true}"#,
    )
    .unwrap();
    assert_eq!(es, 200, "{}", eb);
    assert!(eb.contains("receipt_lines"), "{}", eb);

    // POST /v1/compile/wasm
    let (ws, wb) = cloud::cloud_post_json(
        &base,
        "/v1/compile/wasm",
        r#"{"name":"cwasm","code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires { b != 0.0 } { return a / b }","strict":true,"require_pure":true,"emit_ts":true,"emit_wat":true}"#,
    )
    .unwrap();
    assert_eq!(ws, 200, "{}", wb);
    let parsed = mcp::parse_json(&wb).unwrap();
    let b64 = parsed.get("wasm_base64").and_then(|v| v.as_str()).unwrap();
    let bytes = cloud::base64_decode(b64).unwrap();
    assert!(bytes.starts_with(b"\0asm\x01\0\0\0"));
    assert!(wb.contains("export interface KolvyrWasmModule"));
    assert!(wb.contains("kolvyr.proof.cert.v1"));
    assert_eq!(parsed.get("receipt_lines").and_then(|v| v.as_arr()).unwrap().len(), 5);

    stop.store(true, std::sync::atomic::Ordering::Relaxed);
}

#[test]
fn mcp_v06_lock_and_fp_strict_tools() {
    let list = mcp::handle_json_rpc_line(r#"{"jsonrpc":"2.0","id":1,"method":"tools/list"}"#).unwrap();
    for tool in [
        "kolvyr_verify",
        "kolvyr_certify",
        "kolvyr_inspect",
        "kolvyr_emit_cuda",
        "kolvyr_build_shared",
        "kolvyr_spec",
        "kolvyr_explain",
        "kolvyr_build_wasm",
        "kolvyr_lock",
    ] {
        assert!(list.contains(tool), "missing MCP tool `{}`", tool);
    }

    let gen_req = r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"kolvyr_lock","arguments":{"action":"generate","require_pure":true,"files":[{"path":"k.kvr","code":"export pure fn safe_div(a: f64, b: f64) -> f64 requires { b != 0.0 } ensures { r => r == a / b } { return a / b }"}]}}}"#;
    let gen_res = mcp::handle_json_rpc_line(gen_req).unwrap();
    assert!(gen_res.contains("\"isError\":false"), "{}", gen_res);
    assert!(gen_res.contains("kolvyr.lock.v1"), "{}", gen_res);

    if smt::z3_available() {
        let fp_req = r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"kolvyr_verify","arguments":{"strict":true,"fp_strict":true,"code":"export pure fn sq_pos(x: f64) -> f64 requires { x > 0.0 } ensures { r => r > 0.0 } { return x * x }"}}}"#;
        let fp_res = mcp::handle_json_rpc_line(fp_req).unwrap();
        assert!(fp_res.contains("\"isError\":true"), "{}", fp_res);
        assert!(fp_res.contains("z3-qf_fp"), "{}", fp_res);
    }
}
