use crate::ast::*;
use crate::sema::{is_owned_type, TypeEnv};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub struct CodegenOptions {
    pub test_mode: bool,
    pub elide_verified: bool,
    pub verified_fns: BTreeSet<String>,
    pub shared_lib: bool,
}

#[allow(dead_code)]
pub fn emit_c(program: &Program, env: &TypeEnv, test_mode: bool) -> String {
    emit_c_with_opts(
        program,
        env,
        &CodegenOptions {
            test_mode,
            elide_verified: false,
            verified_fns: BTreeSet::new(),
            shared_lib: false,
        },
    )
}

pub fn emit_c_with_opts(program: &Program, env: &TypeEnv, opts: &CodegenOptions) -> String {
    let mut cg = Codegen {
        env,
        out: String::new(),
        indent: 0,
        tmp_counter: 0,
        vec_types: BTreeSet::new(),
        table_types: BTreeSet::new(),
        option_types: BTreeSet::new(),
        map_types: BTreeSet::new(),
        result_types: BTreeSet::new(),
        fn_types: BTreeSet::new(),
        closure_defs: Vec::new(),
        closure_counter: 0,
        service_methods: BTreeMap::new(),
        locals: Vec::new(),
        active_sweep: None,
        current_fn_needs: BTreeSet::new(),
        ptr_params: BTreeSet::new(),
        fn_type_locals: BTreeSet::new(),
        current_ret: TypeExpr::Void,
        current_ensures: Vec::new(),
        old_expr_tmps: BTreeMap::new(),
        elide_verified: opts.elide_verified,
        verified_fns: opts.verified_fns.clone(),
        elide_current_fn: false,
        shared_lib: opts.shared_lib,
    };

    cg.collect_monomorphs(program);
    cg.emit_runtime_header();
    cg.emit_types(program);
    cg.emit_services_and_layers(program);
    cg.emit_consts(program);
    cg.emit_fn_decls(program);

    // Emit function defs & test/entry mains to a separate buffer so hoisted closure trampolines come BEFORE callers!
    let prefix = std::mem::take(&mut cg.out);
    cg.emit_fn_defs(program);
    if opts.shared_lib {
        let exports = crate::ffi_gen::emit_c_exports(program, env);
        cg.out.push_str(&exports);
    } else if opts.test_mode {
        cg.emit_test_main(program);
    } else {
        cg.emit_entry_main(program);
    }
    let body = std::mem::take(&mut cg.out);
    cg.out = prefix;
    for def in std::mem::take(&mut cg.closure_defs) {
        cg.out.push_str(&def);
        cg.out.push('\n');
    }
    cg.out.push_str(&body);
    cg.out
}

struct ActiveSweep {
    var: String,
    hot_cols: BTreeSet<String>,
    col_prefix: String,
}

#[derive(Clone)]
struct LocalBinding {
    name: String,
    ty: TypeExpr,
    moved: bool,
}

struct Codegen<'a> {
    env: &'a TypeEnv,
    out: String,
    indent: usize,
    tmp_counter: usize,
    vec_types: BTreeSet<String>,
    table_types: BTreeSet<String>,
    option_types: BTreeSet<String>,
    map_types: BTreeSet<(String, String)>,
    result_types: BTreeSet<(String, String)>,
    fn_types: BTreeSet<(Vec<String>, String)>,
    closure_defs: Vec<String>,
    closure_counter: usize,
    service_methods: BTreeMap<String, Vec<ServiceMethodSig>>,
    locals: Vec<Vec<LocalBinding>>,
    active_sweep: Option<ActiveSweep>,
    current_fn_needs: BTreeSet<String>,
    ptr_params: BTreeSet<String>,
    fn_type_locals: BTreeSet<String>,
    current_ret: TypeExpr,
    current_ensures: Vec<(String, Expr)>,
    old_expr_tmps: BTreeMap<usize, String>,
    elide_verified: bool,
    verified_fns: BTreeSet<String>,
    elide_current_fn: bool,
    shared_lib: bool,
}

impl<'a> Codegen<'a> {
    fn next_tmp(&mut self, prefix: &str) -> String {
        self.tmp_counter += 1;
        format!("_{}_{}", prefix, self.tmp_counter)
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn c_type(&self, ty: &TypeExpr) -> String {
        match ty {
            TypeExpr::I64 => "int64_t".into(),
            TypeExpr::U64 => "uint64_t".into(),
            TypeExpr::I32 => "int32_t".into(),
            TypeExpr::U32 => "uint32_t".into(),
            TypeExpr::F64 => "double".into(),
            TypeExpr::F32 => "float".into(),
            TypeExpr::Bool => "bool".into(),
            TypeExpr::Str => "KolvyrStr".into(),
            TypeExpr::Void => "void".into(),
            TypeExpr::Named(n) => format!("S_{}", n),
            TypeExpr::Generic(n, args) => {
                let p: Vec<String> = args.iter().map(mangle_ty).collect();
                format!("S_{}__{}", n, p.join("__"))
            }
            TypeExpr::Vec(inner) => format!("Vec_{}", mangle_ty(inner)),
            TypeExpr::Table(inner) => format!("Tbl_{}", mangle_ty(inner)),
            TypeExpr::Map(k, v) => format!("Map_{}_{}", mangle_ty(k), mangle_ty(v)),
            TypeExpr::Option(inner) => format!("Opt_{}", mangle_ty(inner)),
            TypeExpr::Result(ok, err) => format!("Res_{}_{}", mangle_ty(ok), mangle_ty(err)),
            TypeExpr::Fn(ps, r) => {
                let pm = if ps.is_empty() { "void".to_string() } else { ps.iter().map(mangle_ty).collect::<Vec<_>>().join("_") };
                format!("Fn_{}_to_{}", pm, mangle_ty(r))
            }
            TypeExpr::Unknown => "int64_t".into(),
        }
    }

    fn collect_monomorphs(&mut self, program: &Program) {
        for item in &program.items {
            match item {
                Item::Service(sv) => {
                    self.service_methods.insert(sv.name.clone(), sv.methods.clone());
                }
                Item::Fn(f) => {
                    self.register_ty(&f.ret);
                    for p in &f.params {
                        self.register_ty(&p.ty);
                    }
                    for req in &f.requires {
                        self.scan_expr(req);
                    }
                    self.scan_block(&f.body);
                    for (_, ens) in &f.ensures {
                        self.scan_expr(ens);
                    }
                }
                Item::Layer(l) => {
                    for m in &l.methods {
                        self.register_ty(&m.ret);
                        for p in &m.params {
                            self.register_ty(&p.ty);
                        }
                        for req in &m.requires {
                            self.scan_expr(req);
                        }
                        self.scan_block(&m.body);
                        for (_, ens) in &m.ensures {
                            self.scan_expr(ens);
                        }
                    }
                }
                Item::Test(t) => self.scan_block(&t.body),
                _ => {}
            }
        }
    }

    fn register_ty(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Vec(inner) => {
                self.vec_types.insert(mangle_ty(inner));
                self.register_ty(inner);
            }
            TypeExpr::Table(inner) => {
                self.table_types.insert(mangle_ty(inner));
                self.register_ty(inner);
            }
            TypeExpr::Option(inner) => {
                if **inner != TypeExpr::Unknown {
                    self.option_types.insert(mangle_ty(inner));
                    self.register_ty(inner);
                }
            }
            TypeExpr::Map(k, v) => {
                self.map_types.insert((mangle_ty(k), mangle_ty(v)));
                self.register_ty(k);
                self.register_ty(v);
            }
            TypeExpr::Result(ok, err) => {
                if **ok != TypeExpr::Unknown && **err != TypeExpr::Unknown {
                    self.result_types.insert((mangle_ty(ok), mangle_ty(err)));
                    self.register_ty(ok);
                    self.register_ty(err);
                }
            }
            TypeExpr::Fn(ps, r) => {
                let pm: Vec<String> = ps.iter().map(mangle_ty).collect();
                self.fn_types.insert((pm, mangle_ty(r)));
                for p in ps {
                    self.register_ty(p);
                }
                self.register_ty(r);
            }
            _ => {}
        }
    }

    fn scan_block(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Let { ty, value, resolved_ty, .. } => {
                    if let Some(t) = ty {
                        self.register_ty(t);
                    }
                    self.register_ty(resolved_ty);
                    self.scan_expr(value);
                }
                Stmt::Assign { target, value, .. } => {
                    self.scan_expr(target);
                    self.scan_expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.scan_expr(cond);
                    self.scan_block(then_body);
                    if let Some(eb) = else_body {
                        self.scan_block(eb);
                    }
                }
                Stmt::While { cond, invariants, body, .. } => {
                    self.scan_expr(cond);
                    for inv in invariants {
                        self.scan_expr(inv);
                    }
                    self.scan_block(body);
                }
                Stmt::ForRange { start, end, invariants, body, .. } => {
                    self.scan_expr(start);
                    self.scan_expr(end);
                    for inv in invariants {
                        self.scan_expr(inv);
                    }
                    self.scan_block(body);
                }
                Stmt::Return { value: Some(v), .. } | Stmt::ExprStmt { expr: v, .. } => self.scan_expr(v),
                Stmt::Assert { cond, message, .. } => {
                    self.scan_expr(cond);
                    if let Some(m) = message {
                        self.scan_expr(m);
                    }
                }
                Stmt::Provide { body, .. } => self.scan_block(body),
                Stmt::Sweep(sw) => {
                    self.scan_expr(&sw.table_expr);
                    if let Some(p) = &sw.predicate {
                        self.scan_expr(p);
                    }
                    for inv in &sw.invariants {
                        self.scan_expr(inv);
                    }
                    self.scan_block(&sw.body);
                }
                Stmt::FusedSweep(fw) => {
                    self.table_types.insert(fw.table_struct.clone());
                    for st in &fw.stages {
                        if let Some(p) = &st.predicate {
                            self.scan_expr(p);
                        }
                        self.scan_block(&st.body);
                    }
                }
                _ => {}
            }
        }
    }

    fn scan_expr(&mut self, expr: &Expr) {
        self.register_ty(&expr.ty);
        match &expr.kind {
            ExprKind::Binary { left, right, .. } => {
                self.scan_expr(left);
                self.scan_expr(right);
            }
            ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) => {
                self.scan_expr(e);
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if matches!(
                        fname.as_str(),
                        "vec_zeros_f64" | "read_f64_file" | "write_f64_file"
                            | "blas_dot" | "blas_axpy" | "blas_gemv"
                            | "blas_gemm" | "blas_gemm_nt" | "blas_gemm_tn"
                    ) {
                        self.vec_types.insert("f64".into());
                    } else if fname == "vec_zeros_i64" {
                        self.vec_types.insert("i64".into());
                    }
                }
                self.scan_expr(callee);
                for a in args {
                    self.scan_expr(a);
                }
            }
            ExprKind::MethodCall { receiver, type_args, args, .. } => {
                self.scan_expr(receiver);
                for t in type_args {
                    self.register_ty(t);
                }
                for a in args {
                    self.scan_expr(a);
                }
            }
            ExprKind::FieldAccess { object, .. } => self.scan_expr(object),
            ExprKind::Index { object, index } => {
                self.scan_expr(object);
                self.scan_expr(index);
            }
            ExprKind::StructInit { fields, .. } => {
                for (_, e) in fields {
                    self.scan_expr(e);
                }
            }
            ExprKind::EnumInit { payload: Some(p), .. } => self.scan_expr(p),
            ExprKind::Match { scrutinee, arms } => {
                self.scan_expr(scrutinee);
                for a in arms {
                    self.scan_expr(&a.body);
                }
            }
            ExprKind::SweepReduce { table_expr, predicate, body, .. } => {
                self.scan_expr(table_expr);
                if let Some(p) = predicate {
                    self.scan_expr(p);
                }
                self.scan_expr(body);
            }
            ExprKind::InterpStr(parts) => {
                for p in parts {
                    if let InterpExprPart::Expr(e) = p {
                        self.scan_expr(e);
                    }
                }
            }
            ExprKind::Try(inner) | ExprKind::Old(inner) => self.scan_expr(inner),
            ExprKind::Forall { table, body, .. } => {
                self.scan_expr(table);
                self.scan_expr(body);
            }
            ExprKind::Closure { params, ret, body, tail, .. } => {
                for (_, pt) in params {
                    self.register_ty(pt);
                }
                self.register_ty(ret);
                self.scan_block(body);
                if let Some(t) = tail {
                    self.scan_expr(t);
                }
            }
            ExprKind::Block(stmts, tail) => {
                self.scan_block(stmts);
                if let Some(t) = tail {
                    self.scan_expr(t);
                }
            }
            _ => {}
        }
    }

    fn emit_runtime_header(&mut self) {
        self.out.push_str(
            r#"/* Generated by Kolvyr Compiler (kolvyr v0.3.0) — Do not edit manually */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <stdarg.h>
#include <math.h>
#include <float.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef _WIN32
#include <malloc.h>
#include <windows.h>
#endif

static inline void* kolvyr_aligned_alloc(size_t align, size_t size) {
    if (size == 0) return NULL;
#ifdef _WIN32
    return _aligned_malloc(size, align);
#else
    size_t rounded = (size + align - 1) & ~(align - 1);
    return aligned_alloc(align, rounded);
#endif
}

static inline void* kolvyr_aligned_realloc(void* ptr, size_t align, size_t old_size, size_t new_size) {
    if (new_size == 0) {
#ifdef _WIN32
        _aligned_free(ptr);
#else
        free(ptr);
#endif
        return NULL;
    }
    void* next = kolvyr_aligned_alloc(align, new_size);
    if (!next) { fprintf(stderr, "kolvyr: out of memory\n"); exit(1); }
    if (ptr && old_size > 0) {
        memcpy(next, ptr, old_size < new_size ? old_size : new_size);
#ifdef _WIN32
        _aligned_free(ptr);
#else
        free(ptr);
#endif
    }
    return next;
}

static inline void kolvyr_aligned_free(void* ptr) {
    if (!ptr) return;
#ifdef _WIN32
    _aligned_free(ptr);
#else
    free(ptr);
#endif
}

static inline uint64_t kolvyr_time_ns(void) {
#ifdef _WIN32
    static LARGE_INTEGER freq = {0};
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    LARGE_INTEGER now;
    QueryPerformanceCounter(&now);
    return (uint64_t)((double)now.QuadPart * 1e9 / (double)freq.QuadPart);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static inline double kolvyr_time_ms(void) {
    return (double)kolvyr_time_ns() / 1e6;
}

typedef struct {
    const char* ptr;
    size_t len;
    bool owned;
} KolvyrStr;

static inline KolvyrStr kolvyr_str_lit(const char* s) {
    KolvyrStr r; r.ptr = s; r.len = strlen(s); r.owned = false; return r;
}

static inline KolvyrStr kolvyr_str_fmt(const char* fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char* buf = (char*)malloc((size_t)n + 1);
    if (!buf) { fprintf(stderr, "kolvyr: out of memory\n"); exit(1); }
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    KolvyrStr r; r.ptr = buf; r.len = (size_t)n; r.owned = true; return r;
}

static inline void kolvyr_str_free(KolvyrStr* s) {
    if (s && s->owned && s->ptr) { free((void*)s->ptr); s->ptr = NULL; s->len = 0; s->owned = false; }
}

static inline void kolvyr_print_str(KolvyrStr s) { fwrite(s.ptr, 1, s.len, stdout); }
static inline void kolvyr_println_str(KolvyrStr s) { fwrite(s.ptr, 1, s.len, stdout); fputc('\n', stdout); }

static inline KolvyrStr kolvyr_fmt_f64(double v, int64_t prec) {
    return kolvyr_str_fmt("%.*f", (int)prec, v);
}

static inline bool kolvyr_approx_eq(double a, double b, double eps) {
    double diff = fabs(a - b);
    double scale = fmax(1.0, fmax(fabs(a), fabs(b)));
    return diff <= eps * scale;
}

/* Deterministic PRNG: xoshiro256** seeded via SplitMix64 */
static uint64_t kolvyr_rng_s[4] = {
    0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL,
    0x94d049bb133111ebULL, 0x2545f4914f6cdd1dULL
};
static int kolvyr_rng_has_spare = 0;
static double kolvyr_rng_spare = 0.0;

static inline uint64_t kolvyr_splitmix64(uint64_t* x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline void kolvyr_rng_seed(uint64_t seed) {
    uint64_t sm = seed;
    kolvyr_rng_s[0] = kolvyr_splitmix64(&sm);
    kolvyr_rng_s[1] = kolvyr_splitmix64(&sm);
    kolvyr_rng_s[2] = kolvyr_splitmix64(&sm);
    kolvyr_rng_s[3] = kolvyr_splitmix64(&sm);
    kolvyr_rng_has_spare = 0;
    kolvyr_rng_spare = 0.0;
}

static inline uint64_t kolvyr_rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t kolvyr_rand_u64(void) {
    uint64_t result = kolvyr_rotl64(kolvyr_rng_s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = kolvyr_rng_s[1] << 17;
    kolvyr_rng_s[2] ^= kolvyr_rng_s[0];
    kolvyr_rng_s[3] ^= kolvyr_rng_s[1];
    kolvyr_rng_s[1] ^= kolvyr_rng_s[2];
    kolvyr_rng_s[0] ^= kolvyr_rng_s[3];
    kolvyr_rng_s[2] ^= t;
    kolvyr_rng_s[3] = kolvyr_rotl64(kolvyr_rng_s[3], 45);
    return result;
}

static inline double kolvyr_rand_f64(void) {
    return (double)(kolvyr_rand_u64() >> 11) * (1.0 / 9007199254740992.0);
}

static inline int64_t kolvyr_rand_int(int64_t bound) {
    if (bound <= 0) return 0;
    return (int64_t)(kolvyr_rand_u64() % (uint64_t)bound);
}

static inline double kolvyr_rand_normal(void) {
    if (kolvyr_rng_has_spare) {
        kolvyr_rng_has_spare = 0;
        return kolvyr_rng_spare;
    }
    double u1 = kolvyr_rand_f64();
    if (u1 < 1e-12) u1 = 1e-12;
    double u2 = kolvyr_rand_f64();
    double mag = sqrt(-2.0 * log(u1));
    double angle = 6.28318530717958647692 * u2;
    kolvyr_rng_spare = mag * sin(angle);
    kolvyr_rng_has_spare = 1;
    return mag * cos(angle);
}

/* File & byte-level string helpers */
static inline KolvyrStr kolvyr_read_file(KolvyrStr path) {
    char* cpath = (char*)malloc(path.len + 1);
    if (!cpath) return kolvyr_str_lit("");
    memcpy(cpath, path.ptr, path.len);
    cpath[path.len] = '\0';
    FILE* f = fopen(cpath, "rb");
    free(cpath);
    if (!f) return kolvyr_str_lit("");
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return kolvyr_str_lit(""); }
    fseek(f, 0, SEEK_SET);
    char* buf = (char*)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return kolvyr_str_lit(""); }
    size_t got = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    buf[got] = '\0';
    KolvyrStr r; r.ptr = buf; r.len = got; r.owned = true; return r;
}

static inline bool kolvyr_write_file(KolvyrStr path, KolvyrStr content) {
    char* cpath = (char*)malloc(path.len + 1);
    if (!cpath) return false;
    memcpy(cpath, path.ptr, path.len);
    cpath[path.len] = '\0';
    FILE* f = fopen(cpath, "wb");
    free(cpath);
    if (!f) return false;
    size_t written = fwrite(content.ptr, 1, content.len, f);
    fclose(f);
    return written == content.len;
}

static inline int64_t kolvyr_str_byte_at(KolvyrStr s, int64_t idx) {
    if (idx < 0 || (size_t)idx >= s.len) return 0;
    return (int64_t)(unsigned char)s.ptr[idx];
}

static inline KolvyrStr kolvyr_char_from_byte(int64_t b) {
    char* buf = (char*)malloc(2);
    if (!buf) return kolvyr_str_lit("");
    buf[0] = (char)(unsigned char)(b & 0xFF);
    buf[1] = '\0';
    KolvyrStr r; r.ptr = buf; r.len = 1; r.owned = true; return r;
}

/* CLI args, line input, string & binary checkpoint helpers */
static int kolvyr_argc = 0;
static char** kolvyr_argv = NULL;

static inline int64_t kolvyr_args_len(void) {
    return (int64_t)kolvyr_argc;
}

static inline KolvyrStr kolvyr_arg_at(int64_t idx) {
    if (idx < 0 || idx >= kolvyr_argc || !kolvyr_argv[idx]) return kolvyr_str_lit("");
    return kolvyr_str_lit(kolvyr_argv[idx]);
}

static inline KolvyrStr kolvyr_read_line(void) {
    fflush(stdout);
    char stack_buf[4096];
    if (!fgets(stack_buf, (int)sizeof(stack_buf), stdin)) {
        return kolvyr_str_lit("");
    }
    size_t n = strlen(stack_buf);
    while (n > 0 && (stack_buf[n - 1] == '\n' || stack_buf[n - 1] == '\r')) {
        n--;
    }
    char* buf = (char*)malloc(n + 1);
    if (!buf) return kolvyr_str_lit("");
    if (n > 0) memcpy(buf, stack_buf, n);
    buf[n] = '\0';
    KolvyrStr r; r.ptr = buf; r.len = n; r.owned = true; return r;
}

static inline bool kolvyr_str_eq(KolvyrStr a, KolvyrStr b) {
    if (a.len != b.len) return false;
    if (a.len == 0) return true;
    return memcmp(a.ptr, b.ptr, a.len) == 0;
}

static inline bool kolvyr_str_starts_with(KolvyrStr s, KolvyrStr prefix) {
    if (prefix.len > s.len) return false;
    if (prefix.len == 0) return true;
    return memcmp(s.ptr, prefix.ptr, prefix.len) == 0;
}

static inline KolvyrStr kolvyr_str_concat(KolvyrStr a, KolvyrStr b) {
    size_t n = a.len + b.len;
    char* buf = (char*)malloc(n + 1);
    if (!buf) return kolvyr_str_lit("");
    if (a.len > 0) memcpy(buf, a.ptr, a.len);
    if (b.len > 0) memcpy(buf + a.len, b.ptr, b.len);
    buf[n] = '\0';
    KolvyrStr r; r.ptr = buf; r.len = n; r.owned = true; return r;
}

static inline int64_t kolvyr_parse_i64(KolvyrStr s) {
    char tmp[64];
    size_t n = s.len < 63 ? s.len : 63;
    if (n > 0) memcpy(tmp, s.ptr, n);
    tmp[n] = '\0';
    return (int64_t)strtoll(tmp, NULL, 10);
}

static inline double kolvyr_parse_f64(KolvyrStr s) {
    char tmp[64];
    size_t n = s.len < 63 ? s.len : 63;
    if (n > 0) memcpy(tmp, s.ptr, n);
    tmp[n] = '\0';
    return strtod(tmp, NULL);
}

static inline bool kolvyr_write_f64_buf(KolvyrStr path, const double* data, size_t len) {
    char* cpath = (char*)malloc(path.len + 1);
    if (!cpath) return false;
    memcpy(cpath, path.ptr, path.len);
    cpath[path.len] = '\0';
    FILE* f = fopen(cpath, "wb");
    free(cpath);
    if (!f) return false;
    uint64_t n = (uint64_t)len;
    bool ok = (fwrite(&n, sizeof(uint64_t), 1, f) == 1);
    if (ok && len > 0) {
        ok = (fwrite(data, sizeof(double), len, f) == len);
    }
    fclose(f);
    return ok;
}

static inline double* kolvyr_read_f64_buf(KolvyrStr path, size_t* out_len) {
    *out_len = 0;
    char* cpath = (char*)malloc(path.len + 1);
    if (!cpath) return NULL;
    memcpy(cpath, path.ptr, path.len);
    cpath[path.len] = '\0';
    FILE* f = fopen(cpath, "rb");
    free(cpath);
    if (!f) return NULL;
    uint64_t n = 0;
    if (fread(&n, sizeof(uint64_t), 1, f) != 1) { fclose(f); return NULL; }
    double* buf = (double*)calloc(n ? (size_t)n : 1, sizeof(double));
    if (!buf) { fclose(f); return NULL; }
    if (n > 0 && fread(buf, sizeof(double), (size_t)n, f) != (size_t)n) {
        free(buf); fclose(f); return NULL;
    }
    fclose(f);
    *out_len = (size_t)n;
    return buf;
}

static inline bool kolvyr_in_test_dummy(void) { return false; }

static inline KolvyrStr kolvyr_str_clone(KolvyrStr s) {
    if (!s.owned || !s.ptr) return s;
    char* buf = (char*)malloc(s.len + 1);
    if (!buf) return kolvyr_str_lit("");
    memcpy(buf, s.ptr, s.len);
    buf[s.len] = '\0';
    KolvyrStr r; r.ptr = buf; r.len = s.len; r.owned = true; return r;
}

static inline uint64_t kolvyr_hash_str(KolvyrStr s) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < s.len; i++) {
        h ^= (uint64_t)(unsigned char)s.ptr[i];
        h *= 1099511628211ULL;
    }
    return h;
}
static inline uint64_t kolvyr_hash_i64(int64_t k) {
    uint64_t x = (uint64_t)k;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static inline uint64_t kolvyr_hash_u64(uint64_t k) { return kolvyr_hash_i64((int64_t)k); }
static inline bool kolvyr_key_eq_str(KolvyrStr a, KolvyrStr b) { return kolvyr_str_eq(a, b); }
static inline bool kolvyr_key_eq_i64(int64_t a, int64_t b) { return a == b; }
static inline bool kolvyr_key_eq_u64(uint64_t a, uint64_t b) { return a == b; }

/* Native Kolvyr BLAS Kernels (Tiled AVX2 + OpenMP, optional OpenBLAS dispatch) */
#ifdef KOLVYR_USE_OPENBLAS
#include <cblas.h>
#endif

static inline double kolvyr_blas_dot(const double* __restrict a, const double* __restrict b, int64_t n) {
    double acc = 0.0;
    #pragma omp simd reduction(+:acc)
    for (int64_t i = 0; i < n; i++) acc += a[i] * b[i];
    return acc;
}

static inline void kolvyr_blas_axpy(double alpha, const double* __restrict x, double* __restrict y, int64_t n) {
    #pragma omp parallel for schedule(static) if(n >= 4096)
    for (int64_t i = 0; i < n; i++) y[i] += alpha * x[i];
}

static inline void kolvyr_blas_gemv(const double* __restrict a, const double* __restrict x, double* __restrict y, int64_t m, int64_t k) {
    #pragma omp parallel for schedule(static) if(m >= 64)
    for (int64_t i = 0; i < m; i++) {
        const double* row = a + i * k;
        double acc = 0.0;
        #pragma omp simd reduction(+:acc)
        for (int64_t j = 0; j < k; j++) acc += row[j] * x[j];
        y[i] = acc;
    }
}

static inline void kolvyr_blas_gemm(const double* __restrict a, const double* __restrict b, double* __restrict c, int64_t m, int64_t k, int64_t n) {
#ifdef KOLVYR_USE_OPENBLAS
    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, (int)m, (int)n, (int)k, 1.0, a, (int)k, b, (int)n, 0.0, c, (int)n);
#else
    memset(c, 0, (size_t)(m * n) * sizeof(double));
    const int64_t BS = 64;
    #pragma omp parallel for collapse(2) schedule(static) if(m * n >= 4096)
    for (int64_t ii = 0; ii < m; ii += BS) {
        for (int64_t jj = 0; jj < n; jj += BS) {
            int64_t i_end = (ii + BS < m) ? (ii + BS) : m;
            int64_t j_end = (jj + BS < n) ? (jj + BS) : n;
            for (int64_t pp = 0; pp < k; pp += BS) {
                int64_t p_end = (pp + BS < k) ? (pp + BS) : k;
                for (int64_t i = ii; i < i_end; i++) {
                    double* __restrict ci = c + i * n;
                    for (int64_t p = pp; p < p_end; p++) {
                        double aip = a[i * k + p];
                        const double* __restrict bp = b + p * n;
                        #pragma omp simd
                        for (int64_t j = jj; j < j_end; j++) {
                            ci[j] += aip * bp[j];
                        }
                    }
                }
            }
        }
    }
#endif
}

static inline void kolvyr_blas_gemm_nt(const double* __restrict a, const double* __restrict b, double* __restrict c, int64_t m, int64_t k, int64_t n) {
#ifdef KOLVYR_USE_OPENBLAS
    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, (int)m, (int)n, (int)k, 1.0, a, (int)k, b, (int)k, 0.0, c, (int)n);
#else
    #pragma omp parallel for schedule(static) if(m * n >= 4096)
    for (int64_t i = 0; i < m; i++) {
        const double* __restrict ai = a + i * k;
        double* __restrict ci = c + i * n;
        for (int64_t j = 0; j < n; j++) {
            const double* __restrict bj = b + j * k;
            double acc = 0.0;
            #pragma omp simd reduction(+:acc)
            for (int64_t p = 0; p < k; p++) acc += ai[p] * bj[p];
            ci[j] = acc;
        }
    }
#endif
}

static inline void kolvyr_blas_gemm_tn(const double* __restrict a, const double* __restrict b, double* __restrict c, int64_t m, int64_t k, int64_t n) {
#ifdef KOLVYR_USE_OPENBLAS
    cblas_dgemm(CblasRowMajor, CblasTrans, CblasNoTrans, (int)m, (int)n, (int)k, 1.0, a, (int)m, b, (int)n, 0.0, c, (int)n);
#else
    memset(c, 0, (size_t)(m * n) * sizeof(double));
    #pragma omp parallel for schedule(static) if(m * n >= 4096)
    for (int64_t i = 0; i < m; i++) {
        double* __restrict ci = c + i * n;
        for (int64_t p = 0; p < k; p++) {
            double api = a[p * m + i];
            const double* __restrict bp = b + p * n;
            #pragma omp simd
            for (int64_t j = 0; j < n; j++) ci[j] += api * bp[j];
        }
    }
#endif
}

static int kolvyr_in_test = 0;
static int kolvyr_test_failed = 0;
static const char* kolvyr_test_err = NULL;

static inline void kolvyr_panic(const char* msg) {
    if (kolvyr_in_test) {
        kolvyr_test_failed = 1;
        kolvyr_test_err = msg;
        return;
    }
    fprintf(stderr, "kolvyr panic: %s\n", msg);
    exit(1);
}

static inline size_t kolvyr_check_idx(int64_t idx, size_t len) {
    if (idx < 0 || (size_t)idx >= len) {
        kolvyr_panic("index out of bounds");
        return 0;
    }
    return (size_t)idx;
}

"#,
        );
    }

    fn emit_types(&mut self, program: &Program) {
        // 1. Enums
        for item in &program.items {
            if let Item::Enum(e) = item {
                self.line(&format!("typedef enum {{"));
                for (idx, v) in e.variants.iter().enumerate() {
                    self.line(&format!("    TAG_{}_{} = {},", e.name, v.name, idx));
                }
                self.line(&format!("}} Tag_{};", e.name));
                self.line(&format!("typedef struct {{"));
                self.line(&format!("    Tag_{} tag;", e.name));
                let has_payload = e.variants.iter().any(|v| v.payload.is_some());
                if has_payload {
                    self.line("    union {");
                    for v in &e.variants {
                        if let Some(pt) = &v.payload {
                            self.line(&format!("        {} v_{};", self.c_type(pt), v.name));
                        }
                    }
                    self.line("    } data;");
                }
                self.line(&format!("}} S_{};", e.name));
            }
        }

        // 2. Option<T> monomorphs
        let opts: Vec<String> = self.option_types.iter().cloned().collect();
        for m in opts {
            let ct = unmangle_c_type(&m);
            self.line(&format!("typedef struct {{ bool is_some; {} value; }} Opt_{};", ct, m));
        }

        // 2b. Primitive Vec<T> monomorphs (before structs so structs can contain Vec<f64>/Vec<i64> fields!)
        let is_prim_mangle = |m: &str| matches!(m, "i64" | "u64" | "i32" | "u32" | "f64" | "f32" | "bool" | "str");
        let vecs: Vec<String> = self.vec_types.iter().cloned().collect();
        for m in vecs.iter().filter(|m| is_prim_mangle(m)) {
            let ct = unmangle_c_type(m);
            let vt = format!("Vec_{}", m);
            let _ = write!(
                self.out,
                r#"typedef struct {{
    {ct}* data;
    size_t len;
    size_t cap;
}} {vt};
static inline {vt} {vt}_new(void) {{ {vt} v = {{NULL, 0, 0}}; return v; }}
static inline void {vt}_reserve({vt}* v, size_t need) {{
    if (need <= v->cap) return;
    size_t nc = v->cap ? v->cap * 2 : 16;
    while (nc < need) nc *= 2;
    v->data = ({ct}*)realloc(v->data, nc * sizeof({ct}));
    if (!v->data) {{ fprintf(stderr, "kolvyr: out of memory\n"); exit(1); }}
    v->cap = nc;
}}
static inline void {vt}_push({vt}* v, {ct} item) {{
    if (v->len == v->cap) {vt}_reserve(v, v->cap ? v->cap * 2 : 16);
    v->data[v->len++] = item;
}}
static inline void {vt}_clear({vt}* v) {{ v->len = 0; }}
static inline void {vt}_free({vt}* v) {{ free(v->data); v->data = NULL; v->len = 0; v->cap = 0; }}
"#,
                ct = ct,
                vt = vt
            );
        }

        // 3. Structs (both AoS structs and row structs for SoA push/get)
        for item in &program.items {
            if let Item::Struct(s) = item {
                self.line("typedef struct {");
                for f in &s.fields {
                    self.line(&format!("    {} {};", self.c_type(&f.ty), f.name));
                }
                self.line(&format!("}} S_{};", s.name));
            }
        }

        // 4. Non-primitive Vec<T> monomorphs (struct element types)
        for m in vecs.iter().filter(|m| !is_prim_mangle(m)) {
            let ct = unmangle_c_type(m);
            let vt = format!("Vec_{}", m);
            let _ = write!(
                self.out,
                r#"typedef struct {{
    {ct}* data;
    size_t len;
    size_t cap;
}} {vt};
static inline {vt} {vt}_new(void) {{ {vt} v = {{NULL, 0, 0}}; return v; }}
static inline void {vt}_reserve({vt}* v, size_t need) {{
    if (need <= v->cap) return;
    size_t nc = v->cap ? v->cap * 2 : 16;
    while (nc < need) nc *= 2;
    v->data = ({ct}*)realloc(v->data, nc * sizeof({ct}));
    if (!v->data) {{ fprintf(stderr, "kolvyr: out of memory\n"); exit(1); }}
    v->cap = nc;
}}
static inline void {vt}_push({vt}* v, {ct} item) {{
    if (v->len == v->cap) {vt}_reserve(v, v->cap ? v->cap * 2 : 16);
    v->data[v->len++] = item;
}}
static inline void {vt}_clear({vt}* v) {{ v->len = 0; }}
static inline void {vt}_free({vt}* v) {{ free(v->data); v->data = NULL; v->len = 0; v->cap = 0; }}
"#,
                ct = ct,
                vt = vt
            );
        }

        // 4b. Emit Vec_T_clone for primitive vecs
        for m in vecs.iter().filter(|m| is_prim_mangle(m)) {
            let ct = unmangle_c_type(m);
            let vt = format!("Vec_{}", m);
            let _ = write!(
                self.out,
                r#"static inline {vt} {vt}_clone(const {vt}* v) {{
    {vt} out = {{ NULL, v->len, v->len }};
    if (v->len > 0) {{
        out.data = ({ct}*)malloc(v->len * sizeof({ct}));
        memcpy(out.data, v->data, v->len * sizeof({ct}));
    }}
    return out;
}}
"#,
                ct = ct,
                vt = vt
            );
        }

        // 4c. Map<K, V> open-addressing hash map monomorphs (ensure Option<V> is emitted BEFORE Map_get!)
        let maps: Vec<(String, String)> = self.map_types.iter().cloned().collect();
        for (_, vm) in &maps {
            if !self.option_types.contains(vm) {
                let vct = unmangle_c_type(vm);
                self.line(&format!("typedef struct {{ bool is_some; {} value; }} Opt_{};", vct, vm));
                self.option_types.insert(vm.clone());
            }
        }
        for (km, vm) in &maps {
            let kct = unmangle_c_type(km);
            let vct = unmangle_c_type(vm);
            let mt = format!("Map_{}_{}", km, vm);
            let opt_v = format!("Opt_{}", vm);
            let hash_fn = if km == "str" { "kolvyr_hash_str" } else if km == "u64" { "kolvyr_hash_u64" } else { "kolvyr_hash_i64" };
            let eq_fn = if km == "str" { "kolvyr_key_eq_str" } else if km == "u64" { "kolvyr_key_eq_u64" } else { "kolvyr_key_eq_i64" };
            let _ = write!(
                self.out,
                r#"typedef struct {{
    uint8_t* states; /* 0=empty, 1=filled, 2=tombstone */
    {kct}* keys;
    {vct}* vals;
    size_t len;
    size_t cap;
}} {mt};
static inline {mt} {mt}_new(void) {{ {mt} m = {{NULL, NULL, NULL, 0, 0}}; return m; }}
static inline void {mt}_set({mt}* m, {kct} k, {vct} v);
static inline void {mt}_grow({mt}* m, size_t nc) {{
    {mt} nm = {{ (uint8_t*)calloc(nc, 1), ({kct}*)calloc(nc, sizeof({kct})), ({vct}*)calloc(nc, sizeof({vct})), 0, nc }};
    for (size_t i = 0; i < m->cap; i++) {{
        if (m->states[i] == 1) {{
            uint64_t h = {hash_fn}(m->keys[i]);
            size_t idx = (size_t)(h & (nc - 1));
            while (nm.states[idx] == 1) idx = (idx + 1) & (nc - 1);
            nm.states[idx] = 1; nm.keys[idx] = m->keys[i]; nm.vals[idx] = m->vals[i]; nm.len++;
        }}
    }}
    free(m->states); free(m->keys); free(m->vals);
    *m = nm;
}}
static inline void {mt}_set({mt}* m, {kct} k, {vct} v) {{
    if (m->cap == 0 || (m->len + 1) * 10 >= m->cap * 7) {{
        {mt}_grow(m, m->cap ? m->cap * 2 : 16);
    }}
    uint64_t h = {hash_fn}(k);
    size_t idx = (size_t)(h & (m->cap - 1));
    size_t first_tomb = m->cap;
    while (m->states[idx] != 0) {{
        if (m->states[idx] == 1 && {eq_fn}(m->keys[idx], k)) {{
            m->vals[idx] = v;
            return;
        }}
        if (m->states[idx] == 2 && first_tomb == m->cap) first_tomb = idx;
        idx = (idx + 1) & (m->cap - 1);
    }}
    size_t slot = (first_tomb != m->cap) ? first_tomb : idx;
    m->states[slot] = 1; m->keys[slot] = k; m->vals[slot] = v; m->len++;
}}
static inline bool {mt}_contains(const {mt}* m, {kct} k) {{
    if (m->cap == 0) return false;
    size_t idx = (size_t)({hash_fn}(k) & (m->cap - 1));
    while (m->states[idx] != 0) {{
        if (m->states[idx] == 1 && {eq_fn}(m->keys[idx], k)) return true;
        idx = (idx + 1) & (m->cap - 1);
    }}
    return false;
}}
static inline {vct} {mt}_get_or(const {mt}* m, {kct} k, {vct} def) {{
    if (m->cap == 0) return def;
    size_t idx = (size_t)({hash_fn}(k) & (m->cap - 1));
    while (m->states[idx] != 0) {{
        if (m->states[idx] == 1 && {eq_fn}(m->keys[idx], k)) return m->vals[idx];
        idx = (idx + 1) & (m->cap - 1);
    }}
    return def;
}}
static inline {opt_v} {mt}_get(const {mt}* m, {kct} k) {{
    {opt_v} res; memset(&res, 0, sizeof(res));
    if (m->cap == 0) return res;
    size_t idx = (size_t)({hash_fn}(k) & (m->cap - 1));
    while (m->states[idx] != 0) {{
        if (m->states[idx] == 1 && {eq_fn}(m->keys[idx], k)) {{ res.is_some = true; res.value = m->vals[idx]; return res; }}
        idx = (idx + 1) & (m->cap - 1);
    }}
    return res;
}}
static inline bool {mt}_remove({mt}* m, {kct} k) {{
    if (m->cap == 0) return false;
    size_t idx = (size_t)({hash_fn}(k) & (m->cap - 1));
    while (m->states[idx] != 0) {{
        if (m->states[idx] == 1 && {eq_fn}(m->keys[idx], k)) {{ m->states[idx] = 2; m->len--; return true; }}
        idx = (idx + 1) & (m->cap - 1);
    }}
    return false;
}}
static inline void {mt}_clear({mt}* m) {{
    if (m->cap > 0) memset(m->states, 0, m->cap);
    m->len = 0;
}}
static inline void {mt}_free({mt}* m) {{
    free(m->states); free(m->keys); free(m->vals);
    m->states = NULL; m->keys = NULL; m->vals = NULL; m->len = 0; m->cap = 0;
}}
"#,
                kct = kct,
                vct = vct,
                mt = mt,
                opt_v = opt_v,
                hash_fn = hash_fn,
                eq_fn = eq_fn
            );
        }

        // 4e. Result<T, E> monomorphs
        let ress: Vec<(String, String)> = self.result_types.iter().cloned().collect();
        for (om, em) in &ress {
            let oct = unmangle_c_type(om);
            let ect = unmangle_c_type(em);
            let rt = format!("Res_{}_{}", om, em);
            let _ = write!(
                self.out,
                "typedef struct {{ bool is_ok; union {{ {oct} ok; {ect} err; }}; }} {rt};\n",
                oct = oct,
                ect = ect,
                rt = rt
            );
            let ok_free = free_expr_for_mangle(om, "r->ok");
            let err_free = free_expr_for_mangle(em, "r->err");
            let _ = write!(self.out, "static inline void {rt}_free({rt}* r) {{\n", rt = rt);
            if let Some(of) = ok_free {
                let _ = write!(self.out, "    if (r->is_ok) {{ {} }}\n", of);
            }
            if let Some(ef) = err_free {
                let _ = write!(self.out, "    if (!r->is_ok) {{ {} }}\n", ef);
            }
            let _ = write!(self.out, "}}\n");
        }

        // 4f. Closure value-type structs `Fn_<params>_to_<ret>` (64B inline capture buffer — zero heap!)
        let fns: Vec<(Vec<String>, String)> = self.fn_types.iter().cloned().collect();
        for (pm, rm) in &fns {
            let rct = unmangle_c_type(rm);
            let pname = if pm.is_empty() { "void".to_string() } else { pm.join("_") };
            let ft = format!("Fn_{}_to_{}", pname, rm);
            let mut c_args = vec!["const void*".to_string()];
            for p in pm {
                c_args.push(unmangle_c_type(p));
            }
            self.line(&format!(
                "typedef struct {{ {} (*call)({}); uint64_t env[8]; }} {};",
                rct,
                c_args.join(", "),
                ft
            ));
        }

        // 5. Table<S> SoA columnar monomorphs (64-byte aligned separate columns!)
        let tables: Vec<String> = self.table_types.iter().cloned().collect();
        for tname in tables {
            let Some(info) = self.env.structs.get(&tname) else {
                continue;
            };
            let tt = format!("Tbl_{}", tname);
            let st = format!("S_{}", tname);
            self.line(&format!("/* SoA Columnar Table<{}> — 64-byte aligned columns */", tname));
            self.line("typedef struct {");
            for (fname, fty) in &info.fields {
                self.line(&format!("    {}* __restrict {};", self.c_type(fty), fname));
            }
            self.line("    size_t len;");
            self.line("    size_t cap;");
            self.line(&format!("}} {};", tt));

            // new
            self.line(&format!("static inline {} {}_new(void) {{", tt, tt));
            self.indent += 1;
            self.line(&format!("{} t; memset(&t, 0, sizeof(t)); return t;", tt));
            self.indent -= 1;
            self.line("}");

            // reserve
            self.line(&format!("static inline void {}_reserve({}* t, size_t need) {{", tt, tt));
            self.indent += 1;
            self.line("if (need <= t->cap) return;");
            self.line("size_t old_cap = t->cap;");
            self.line("size_t nc = old_cap ? old_cap * 2 : 64;");
            self.line("while (nc < need) nc *= 2;");
            for (fname, fty) in &info.fields {
                let ct = self.c_type(fty);
                self.line(&format!(
                    "t->{f} = ({ct}*)kolvyr_aligned_realloc(t->{f}, 64, old_cap * sizeof({ct}), nc * sizeof({ct}));",
                    f = fname,
                    ct = ct
                ));
            }
            self.line("t->cap = nc;");
            self.indent -= 1;
            self.line("}");

            // with_capacity
            self.line(&format!("static inline {} {}_with_capacity(size_t cap) {{", tt, tt));
            self.indent += 1;
            self.line(&format!("{} t = {}_new(); {}_reserve(&t, cap); return t;", tt, tt, tt));
            self.indent -= 1;
            self.line("}");

            // push
            self.line(&format!("static inline void {}_push({}* t, {} row) {{", tt, tt, st));
            self.indent += 1;
            self.line(&format!("if (t->len == t->cap) {}_reserve(t, t->cap ? t->cap * 2 : 64);", tt));
            self.line("size_t i = t->len++;");
            for (fname, _) in &info.fields {
                self.line(&format!("t->{f}[i] = row.{f};", f = fname));
            }
            self.indent -= 1;
            self.line("}");

            // get
            self.line(&format!("static inline {} {}_get(const {}* t, size_t i) {{", st, tt, tt));
            self.indent += 1;
            self.line(&format!("{} row;", st));
            for (fname, _) in &info.fields {
                self.line(&format!("row.{f} = t->{f}[i];", f = fname));
            }
            self.line("return row;");
            self.indent -= 1;
            self.line("}");

            // swap_remove
            self.line(&format!("static inline void {}_swap_remove({}* t, size_t i) {{", tt, tt));
            self.indent += 1;
            self.line("if (t->len == 0 || i >= t->len) return;");
            self.line("size_t last = --t->len;");
            self.line("if (i != last) {");
            for (fname, _) in &info.fields {
                self.line(&format!("    t->{f}[i] = t->{f}[last];", f = fname));
            }
            self.line("}");
            self.indent -= 1;
            self.line("}");

            // clear
            self.line(&format!("static inline void {}_clear({}* t) {{ t->len = 0; }}", tt, tt));

            // free
            self.line(&format!("static inline void {}_free({}* t) {{", tt, tt));
            self.indent += 1;
            for (fname, _) in &info.fields {
                self.line(&format!("kolvyr_aligned_free(t->{}); t->{} = NULL;", fname, fname));
            }
            self.line("t->len = 0; t->cap = 0;");
            self.indent -= 1;
            self.line("}");
        }

        // 6. Auto-generated Recursive RAII destructors for owned structs (structs containing Vec/Table/Map/str/Result/owned struct)
        for item in &program.items {
            if let Item::Struct(s) = item {
                if !s.is_soa && is_owned_type(&TypeExpr::Named(s.name.clone()), self.env) {
                    self.line(&format!("/* Recursive RAII destructor for owned struct `{}` */", s.name));
                    self.line(&format!("static inline void S_{}_free(S_{}* s) {{", s.name, s.name));
                    self.indent += 1;
                    for f in &s.fields {
                        if let Some(fs) = self.field_free_stmt(&f.ty, &format!("s->{}", f.name)) {
                            self.line(&fs);
                        }
                    }
                    self.indent -= 1;
                    self.line("}");
                }
            }
        }
    }

    fn field_free_stmt(&self, ty: &TypeExpr, access: &str) -> Option<String> {
        match ty {
            TypeExpr::Vec(inner) => Some(format!("Vec_{}_free(&{});", mangle_ty(inner), access)),
            TypeExpr::Table(inner) => Some(format!("Tbl_{}_free(&{});", mangle_ty(inner), access)),
            TypeExpr::Map(k, v) => Some(format!("Map_{}_{}_free(&{});", mangle_ty(k), mangle_ty(v), access)),
            TypeExpr::Result(o, e) => Some(format!("Res_{}_{}_free(&{});", mangle_ty(o), mangle_ty(e), access)),
            TypeExpr::Str => Some(format!("kolvyr_str_free(&{});", access)),
            TypeExpr::Named(n) if is_owned_type(ty, self.env) => Some(format!("S_{}_free(&{});", n, access)),
            _ => None,
        }
    }

    fn emit_services_and_layers(&mut self, program: &Program) {
        let services: Vec<(String, Vec<ServiceMethodSig>)> = self
            .service_methods
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();

        // Forward declare vtable structs
        for (sname, methods) in &services {
            self.line(&format!("typedef struct {{"));
            for m in methods {
                let mut params_c = vec!["void* _ctx".to_string()];
                for p in &m.params {
                    params_c.push(self.c_param(p));
                }
                self.line(&format!(
                    "    {} (*{})({});",
                    self.c_type(&m.ret),
                    m.name,
                    params_c.join(", ")
                ));
            }
            self.line(&format!("}} Svc_{};", sname));
        }

        // Global KolvyrCtx holding active service vtables
        self.line("typedef struct {");
        self.line("    int _kolvyr_ctx_tag;");
        for (sname, _) in &services {
            self.line(&format!("    const Svc_{}* svc_{};", sname, sname));
        }
        self.line("} KolvyrCtx;");

        // Emit layer method functions & static vtables
        for item in &program.items {
            if let Item::Layer(l) = item {
                for m in &l.methods {
                    self.emit_layer_method(l, m);
                }
                self.line(&format!("static const Svc_{} LAYER_{} = {{", l.service, l.name));
                if let Some(sig_list) = self.service_methods.get(&l.service).cloned() {
                    for ms in &sig_list {
                        self.line(&format!("    .{} = fn_layer_{}_{},", ms.name, l.name, ms.name));
                    }
                }
                self.line("};");
            }
        }
    }

    fn emit_layer_method(&mut self, l: &LayerDef, m: &FnDef) {
        let mut params_c = vec!["void* _ctx_raw".to_string()];
        for p in &m.params {
            params_c.push(self.c_param(p));
        }
        self.line(&format!(
            "static {} fn_layer_{}_{}({}) {{",
            self.c_type(&m.ret),
            l.name,
            m.name,
            params_c.join(", ")
        ));
        self.indent += 1;
        self.line("KolvyrCtx* _ctx = (KolvyrCtx*)_ctx_raw; (void)_ctx;");
        self.current_fn_needs.clear();
        self.current_fn_needs.insert(l.service.clone());
        self.ptr_params = m
            .params
            .iter()
            .filter(|p| {
                p.mode == ParamMode::Mut
                    || (p.mode == ParamMode::Borrow && matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _)))
            })
            .map(|p| p.name.clone())
            .collect();
        self.current_ret = m.ret.clone();
        self.current_ensures = m.ensures.clone();
        self.old_expr_tmps.clear();
        self.elide_current_fn = self.elide_verified && self.verified_fns.contains(&m.full_name());
        self.locals.clear();
        self.push_scope();
        for p in &m.params {
            self.add_local(&p.name, &p.ty);
        }
        if self.elide_current_fn {
            self.line("/* [VERIFIED] runtime contracts & bounds checks elided */");
        } else {
            for req in &m.requires {
                let rc = self.emit_expr(req);
                self.line(&format!(
                    "if (!({})) kolvyr_panic(\"requires contract violated in {}.{}\");",
                    rc, l.name, m.name
                ));
            }
            self.snapshot_old_exprs(&m.ensures);
        }
        self.emit_stmts(&m.body);
        if m.ret == TypeExpr::Void && !self.elide_current_fn && !m.ensures.is_empty() {
            self.emit_ensures_checks(None);
        }
        self.pop_scope_and_free(None);
        self.elide_current_fn = false;
        self.indent -= 1;
        self.line("}");
    }

    fn emit_consts(&mut self, program: &Program) {
        for item in &program.items {
            if let Item::Const(c) = item {
                let expr_c = self.emit_expr(&c.value);
                self.line(&format!("static const {} C_{} = {};", self.c_type(&c.ty), c.name, expr_c));
            }
        }
    }

    fn c_param(&self, p: &Param) -> String {
        let base = self.c_type(&p.ty);
        if p.mode == ParamMode::Mut {
            format!("{}* {}", base, p.name)
        } else if p.mode == ParamMode::Borrow && matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _)) {
            format!("const {}* {}", base, p.name)
        } else {
            format!("{} {}", base, p.name)
        }
    }

    fn fn_c_name(&self, f: &FnDef) -> String {
        match &f.receiver {
            Some(r) => format!("fn_m_{}_{}", r, f.name),
            None if f.name == "main" => "fn_kolvyr_main".into(),
            None => format!("fn_u_{}", f.name),
        }
    }

    fn emit_fn_decls(&mut self, program: &Program) {
        for item in &program.items {
            if let Item::Fn(f) = item {
                let sig = self.fn_signature(f);
                self.line(&format!("{};", sig));
            }
        }
    }

    fn fn_signature(&self, f: &FnDef) -> String {
        let mut params_c = Vec::new();
        if !f.needs.is_empty() {
            params_c.push("KolvyrCtx* _ctx".to_string());
        }
        for p in &f.params {
            params_c.push(self.c_param(p));
        }
        let plist = if params_c.is_empty() { "void".into() } else { params_c.join(", ") };
        format!("static {} {}({})", self.c_type(&f.ret), self.fn_c_name(f), plist)
    }

    fn emit_fn_defs(&mut self, program: &Program) {
        for item in &program.items {
            if let Item::Fn(f) = item {
                let sig = self.fn_signature(f);
                self.line(&format!("{} {{", sig));
                self.indent += 1;
                if f.needs.is_empty() {
                    self.line("KolvyrCtx _local_ctx = {0}; KolvyrCtx* _ctx = &_local_ctx; (void)_ctx;");
                } else {
                    self.line("(void)_ctx;");
                }
                self.current_fn_needs = f.needs.iter().cloned().collect();
                self.ptr_params = f
                    .params
                    .iter()
                    .filter(|p| {
                        p.mode == ParamMode::Mut
                            || (p.mode == ParamMode::Borrow && matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _)))
                    })
                    .map(|p| p.name.clone())
                    .collect();
                self.fn_type_locals = f
                    .params
                    .iter()
                    .filter(|p| matches!(p.ty, TypeExpr::Fn(_, _)))
                    .map(|p| p.name.clone())
                    .collect();
                self.current_ret = f.ret.clone();
                self.current_ensures = f.ensures.clone();
                self.old_expr_tmps.clear();
                self.elide_current_fn = self.elide_verified && self.verified_fns.contains(&f.full_name());
                self.locals.clear();
                self.push_scope();
                // Track move params as owned in function body so they get freed on exit
                for p in &f.params {
                    if p.mode == ParamMode::Move {
                        self.add_local(&p.name, &p.ty);
                    }
                }
                if self.elide_current_fn {
                    self.line("/* [VERIFIED] runtime contracts & bounds checks elided */");
                } else {
                    for req in &f.requires {
                        let rc = self.emit_expr(req);
                        self.line(&format!(
                            "if (!({})) kolvyr_panic(\"requires contract violated in {}\");",
                            rc,
                            f.full_name()
                        ));
                    }
                    self.snapshot_old_exprs(&f.ensures);
                }
                self.emit_stmts(&f.body);
                if f.ret == TypeExpr::Void && !self.elide_current_fn && !f.ensures.is_empty() {
                    self.emit_ensures_checks(None);
                }
                self.pop_scope_and_free(None);
                self.elide_current_fn = false;
                self.indent -= 1;
                self.line("}");
            }
        }
    }

    fn emit_entry_main(&mut self, program: &Program) {
        let main_fn = program.items.iter().find_map(|i| match i {
            Item::Fn(f) if f.receiver.is_none() && f.name == "main" => Some(f),
            _ => None,
        });
        self.line("int main(int argc, char** argv) {");
        self.indent += 1;
        self.line("kolvyr_argc = argc; kolvyr_argv = argv;");
        self.line("KolvyrCtx _root_ctx = {0}; KolvyrCtx* _ctx = &_root_ctx; (void)_ctx;");
        if let Some(mf) = main_fn {
            let call = if mf.needs.is_empty() {
                "fn_kolvyr_main()".to_string()
            } else {
                "fn_kolvyr_main(_ctx)".to_string()
            };
            if mf.ret == TypeExpr::Void {
                self.line(&format!("{};", call));
                self.line("return 0;");
            } else {
                self.line(&format!("return (int)({});", call));
            }
        } else {
            self.line("return 0;");
        }
        self.indent -= 1;
        self.line("}");
    }

    fn emit_test_main(&mut self, program: &Program) {
        let tests: Vec<&TestDef> = program
            .items
            .iter()
            .filter_map(|i| match i {
                Item::Test(t) => Some(t),
                _ => None,
            })
            .collect();

        // Emit each test as a helper function
        for (idx, t) in tests.iter().enumerate() {
            self.line(&format!("static void fn_test_{}(void) {{", idx));
            self.indent += 1;
            self.line("KolvyrCtx _root_ctx = {0}; KolvyrCtx* _ctx = &_root_ctx; (void)_ctx;");
            self.current_fn_needs.clear();
            self.current_ret = TypeExpr::Void;
            self.current_ensures.clear();
            self.old_expr_tmps.clear();
            self.elide_current_fn = false;
            self.locals.clear();
            self.push_scope();
            self.emit_stmts(&t.body);
            self.pop_scope_and_free(None);
            self.indent -= 1;
            self.line("}");
        }

        self.line("int main(void) {");
        self.indent += 1;
        self.line("int passed = 0, failed = 0;");
        self.line(&format!("printf(\"Running {} test(s)...\\n\");", tests.len()));
        for (idx, t) in tests.iter().enumerate() {
            let esc = escape_c_str(&t.name);
            self.line("kolvyr_in_test = 1; kolvyr_test_failed = 0; kolvyr_test_err = NULL;");
            self.line(&format!("double _t0_{idx} = kolvyr_time_ms();"));
            self.line(&format!("fn_test_{idx}();"));
            self.line(&format!("double _dt_{idx} = kolvyr_time_ms() - _t0_{idx};"));
            self.line("kolvyr_in_test = 0;");
            self.line("if (kolvyr_test_failed) {");
            self.line(&format!(
                "    printf(\"  FAIL  {} (%.2f ms): %s\\n\", _dt_{idx}, kolvyr_test_err ? kolvyr_test_err : \"assertion failed\");",
                esc
            ));
            self.line("    failed++;");
            self.line("} else {");
            self.line(&format!("    printf(\"  PASS  {} (%.2f ms)\\n\", _dt_{idx});", esc));
            self.line("    passed++;");
            self.line("}");
        }
        self.line("printf(\"\\nResult: %d passed, %d failed\\n\", passed, failed);");
        self.line("return failed == 0 ? 0 : 1;");
        self.indent -= 1;
        self.line("}");
    }

    fn push_scope(&mut self) {
        self.locals.push(Vec::new());
    }

    fn add_local(&mut self, name: &str, ty: &TypeExpr) {
        if let Some(scope) = self.locals.last_mut() {
            scope.push(LocalBinding { name: name.to_string(), ty: ty.clone(), moved: false });
        }
    }

    fn mark_local_moved(&mut self, name: &str) {
        for scope in self.locals.iter_mut().rev() {
            if let Some(b) = scope.iter_mut().rev().find(|b| b.name == name) {
                b.moved = true;
                return;
            }
        }
    }

    fn free_stmt_for(&self, b: &LocalBinding) -> Option<String> {
        if b.moved {
            return None;
        }
        self.field_free_stmt(&b.ty, &b.name)
    }

    fn pop_scope_and_free(&mut self, keep_var: Option<&str>) {
        if let Some(scope) = self.locals.pop() {
            for b in scope.iter().rev() {
                if keep_var == Some(b.name.as_str()) {
                    continue;
                }
                if let Some(fs) = self.free_stmt_for(b) {
                    self.line(&fs);
                }
            }
        }
    }

    fn emit_free_all_except(&mut self, keep_var: Option<&str>) {
        let scopes = self.locals.clone();
        for scope in scopes.iter().rev() {
            for b in scope.iter().rev() {
                if keep_var == Some(b.name.as_str()) {
                    continue;
                }
                if let Some(fs) = self.free_stmt_for(b) {
                    self.line(&fs);
                }
            }
        }
    }

    fn emit_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.emit_stmt(s);
        }
    }

    fn emit_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, resolved_ty, .. } => {
                let effective_ty = if let Some(t) = ty {
                    t.clone()
                } else if *resolved_ty != TypeExpr::Unknown {
                    resolved_ty.clone()
                } else {
                    value.ty.clone()
                };
                let rhs = self.emit_expr(value);
                if let ExprKind::Move(mname) = &value.kind {
                    self.mark_local_moved(mname);
                } else if let ExprKind::Ident(src) = &value.kind {
                    if is_owned_type(&effective_ty, self.env) && !self.ptr_params.contains(src) {
                        self.mark_local_moved(src);
                    }
                }
                if name == "_" {
                    self.line(&format!("(void)({});", rhs));
                } else {
                    self.line(&format!("{} {} = {};", self.c_type(&effective_ty), name, rhs));
                    if matches!(effective_ty, TypeExpr::Fn(_, _)) {
                        self.fn_type_locals.insert(name.clone());
                    }
                    self.add_local(name, &effective_ty);
                }
            }
            Stmt::Assign { target, op, value, .. } => {
                if *op == AssignOp::Assign {
                    if let ExprKind::Ident(n) = &target.kind {
                        let rhs_ty = value.ty.clone();
                        if is_owned_type(&rhs_ty, self.env) {
                            let rhs_c = self.emit_expr(value);
                            if let ExprKind::Ident(src) = &value.kind {
                                if !self.ptr_params.contains(src) {
                                    self.mark_local_moved(src);
                                }
                            }
                            let tmp = self.next_tmp("re");
                            self.line(&format!("{} {} = {};", self.c_type(&rhs_ty), tmp, rhs_c));
                            if let Some(fs) = self.field_free_stmt(&rhs_ty, n) {
                                self.line(&fs);
                            }
                            self.line(&format!("{} = {};", n, tmp));
                            return;
                        }
                    }
                }
                let lhs = self.emit_expr(target);
                let rhs = self.emit_expr(value);
                let ops = match op {
                    AssignOp::Assign => "=",
                    AssignOp::AddAssign => "+=",
                    AssignOp::SubAssign => "-=",
                    AssignOp::MulAssign => "*=",
                    AssignOp::DivAssign => "/=",
                };
                self.line(&format!("{} {} {};", lhs, ops, rhs));
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let cc = self.emit_expr(cond);
                self.line(&format!("if ({}) {{", cc));
                self.indent += 1;
                self.push_scope();
                self.emit_stmts(then_body);
                self.pop_scope_and_free(None);
                self.indent -= 1;
                if let Some(eb) = else_body {
                    self.line("} else {");
                    self.indent += 1;
                    self.push_scope();
                    self.emit_stmts(eb);
                    self.pop_scope_and_free(None);
                    self.indent -= 1;
                }
                self.line("}");
            }
            Stmt::While { cond, invariants, body, .. } => {
                if !self.elide_current_fn {
                    for inv in invariants {
                        let ic = self.emit_expr(inv);
                        self.line(&format!("if (!({})) kolvyr_panic(\"loop invariant violated on entry\");", ic));
                    }
                }
                let cc = self.emit_expr(cond);
                self.line(&format!("while ({}) {{", cc));
                self.indent += 1;
                self.push_scope();
                self.emit_stmts(body);
                if !self.elide_current_fn {
                    for inv in invariants {
                        let ic = self.emit_expr(inv);
                        self.line(&format!("if (!({})) kolvyr_panic(\"loop invariant violated\");", ic));
                    }
                }
                self.pop_scope_and_free(None);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::ForRange { var, start, end, inclusive, invariants, body, .. } => {
                let sc = self.emit_expr(start);
                let ec = self.emit_expr(end);
                let cmp = if *inclusive { "<=" } else { "<" };
                let idx_ty = if start.ty.is_int() { self.c_type(&start.ty) } else { "int64_t".into() };
                let end_tmp = self.next_tmp("end");
                self.line(&format!("{} {} = {};", idx_ty, end_tmp, ec));
                self.line(&format!("for ({} {} = {}; {} {} {}; {}++) {{", idx_ty, var, sc, var, cmp, end_tmp, var));
                self.indent += 1;
                if !self.elide_current_fn {
                    for inv in invariants {
                        let ic = self.emit_expr(inv);
                        self.line(&format!("if (!({})) kolvyr_panic(\"loop invariant violated\");", ic));
                    }
                }
                self.push_scope();
                self.emit_stmts(body);
                self.pop_scope_and_free(None);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    let keep = match &v.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        ExprKind::Move(n) => Some(n.as_str()),
                        _ => None,
                    };
                    let expr_c = self.emit_expr(v);
                    let rtmp = self.next_tmp("ret");
                    self.line(&format!("{} {} = {};", self.c_type(&self.current_ret), rtmp, expr_c));
                    if !self.elide_current_fn && !self.current_ensures.is_empty() {
                        self.emit_ensures_checks(Some(&rtmp));
                    }
                    self.emit_free_all_except(keep);
                    self.line(&format!("return {};", rtmp));
                } else {
                    if !self.elide_current_fn && !self.current_ensures.is_empty() {
                        self.emit_ensures_checks(None);
                    }
                    self.emit_free_all_except(None);
                    self.line("return;");
                }
            }
            Stmt::Break { .. } => self.line("break;"),
            Stmt::Continue { .. } => self.line("continue;"),
            Stmt::Assert { cond, message, .. } => {
                let cc = self.emit_expr(cond);
                let msg = if let Some(m) = message {
                    if let ExprKind::Str(s) = &m.kind {
                        escape_c_str(s)
                    } else {
                        "assertion failed".into()
                    }
                } else {
                    "assertion failed".into()
                };
                let ret_stmt = if self.current_ret == TypeExpr::Void {
                    "return;".to_string()
                } else {
                    format!("return ({}){{0}};", self.c_type(&self.current_ret))
                };
                self.line(&format!("if (!({})) {{ kolvyr_panic(\"{}\"); {} }}", cc, msg, ret_stmt));
            }
            Stmt::Provide { layers, body, .. } => {
                let prev_ctx = self.next_tmp("prev_ctx");
                let new_ctx = self.next_tmp("ctx");
                self.line(&format!("KolvyrCtx {} = *_ctx;", prev_ctx));
                self.line(&format!("KolvyrCtx {} = *_ctx;", new_ctx));
                for l in layers {
                    if let Some(linfo) = self.env.layers.get(l) {
                        self.line(&format!("{}.svc_{} = &LAYER_{};", new_ctx, linfo.service, l));
                    }
                }
                self.line(&format!("_ctx = &{};", new_ctx));
                self.push_scope();
                self.emit_stmts(body);
                self.pop_scope_and_free(None);
                self.line(&format!("_ctx = &{};", prev_ctx));
            }
            Stmt::Sweep(sw) => self.emit_sweep(sw),
            Stmt::FusedSweep(fw) => self.emit_fused_sweep(fw),
            Stmt::ExprStmt { expr, .. } => {
                let e = self.emit_expr(expr);
                self.line(&format!("(void)({});", e));
            }
        }
    }

    fn is_ptr_expr(&self, expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Ident(n) if self.ptr_params.contains(n))
    }

    fn member_op(&self, expr: &Expr) -> &'static str {
        if self.is_ptr_expr(expr) { "->" } else { "." }
    }

    fn emit_hot_col_bindings(&mut self, tbl_expr_c: &str, tbl_is_ptr: bool, table_struct: &str, hot_cols: &BTreeSet<String>, prefix: &str) {
        let Some(info) = self.env.structs.get(table_struct) else {
            return;
        };
        let op = if tbl_is_ptr { "->" } else { "." };
        for col in hot_cols {
            if let Some(fty) = info.field_map.get(col) {
                let ct = self.c_type(fty);
                if self.shared_lib {
                    // External FFI buffers (Python/ctypes/NumPy) may be <64B aligned; GCC still emits AVX2 vmovupd
                    self.line(&format!(
                        "{ct}* __restrict {p}_{col} = ({tbl}){op}{col};",
                        ct = ct,
                        p = prefix,
                        col = col,
                        tbl = tbl_expr_c,
                        op = op
                    ));
                } else {
                    self.line(&format!(
                        "{ct}* __restrict {p}_{col} = ({ct}*)__builtin_assume_aligned(({tbl}){op}{col}, 64);",
                        ct = ct,
                        p = prefix,
                        col = col,
                        tbl = tbl_expr_c,
                        op = op
                    ));
                }
            }
        }
    }

    fn emit_sweep(&mut self, sw: &SweepStmt) {
        let Some(plan) = &sw.plan else {
            return;
        };
        let tbl_is_ptr = self.is_ptr_expr(&sw.table_expr);
        let op = if tbl_is_ptr { "->" } else { "." };
        let tbl_c = self.emit_expr(&sw.table_expr);
        let prefix = self.next_tmp("col");
        let n_var = self.next_tmp("n");
        let comment = format!(
            "/* Kolvyr SoA sweep on {} | hot: {} / {} cols ({:.1}% bandwidth saved) | simd: {} | parallel: {} */",
            plan.table_struct,
            plan.hot_cols.len(),
            plan.all_cols.len(),
            plan.bandwidth_saved_pct,
            plan.simd_vectorizable,
            plan.parallel
        );
        self.line("{");
        self.indent += 1;
        self.line(&comment);
        self.line(&format!("const size_t {} = ({}){}len;", n_var, tbl_c, op));
        self.emit_hot_col_bindings(&tbl_c, tbl_is_ptr, &plan.table_struct, &plan.hot_cols, &prefix);

        let prev_sweep = self.active_sweep.replace(ActiveSweep {
            var: sw.var.clone(),
            hot_cols: plan.hot_cols.clone(),
            col_prefix: prefix,
        });

        if sw.parallel {
            self.line("#pragma omp parallel for schedule(static)");
        } else if plan.simd_vectorizable {
            self.line("#pragma GCC ivdep");
        }
        self.line(&format!("for (size_t _i = 0; _i < {}; _i++) {{", n_var));
        self.indent += 1;
        if !self.elide_current_fn {
            for inv in &sw.invariants {
                let ic = self.emit_expr(inv);
                self.line(&format!("if (!({})) kolvyr_panic(\"sweep invariant violated\");", ic));
            }
        }
        self.emit_stage_body(&sw.predicate, &sw.body, plan.branchless_mask);
        self.indent -= 1;
        self.line("}");

        self.active_sweep = prev_sweep;
        self.indent -= 1;
        self.line("}");
    }

    fn emit_fused_sweep(&mut self, fw: &FusedSweepStmt) {
        let plan = &fw.plan;
        let prefix = self.next_tmp("col");
        let n_var = self.next_tmp("n");
        let comment = format!(
            "/* Kolvyr FUSED SoA sweep ({} stages merged) on {} | hot: {} / {} cols ({:.1}% bandwidth saved) | simd: {} | parallel: {} */",
            fw.stages.len(),
            plan.table_struct,
            plan.hot_cols.len(),
            plan.all_cols.len(),
            plan.bandwidth_saved_pct,
            plan.simd_vectorizable,
            plan.parallel
        );
        self.line("{");
        self.indent += 1;
        self.line(&comment);
        let tbl_is_ptr = self.ptr_params.contains(&fw.table_var);
        let op = if tbl_is_ptr { "->" } else { "." };
        self.line(&format!("const size_t {} = ({}){}len;", n_var, fw.table_var, op));
        self.emit_hot_col_bindings(&fw.table_var, tbl_is_ptr, &plan.table_struct, &plan.hot_cols, &prefix);

        let prev_sweep = self.active_sweep.replace(ActiveSweep {
            var: fw.var.clone(),
            hot_cols: plan.hot_cols.clone(),
            col_prefix: prefix,
        });

        if fw.parallel {
            self.line("#pragma omp parallel for schedule(static)");
        } else if plan.simd_vectorizable {
            self.line("#pragma GCC ivdep");
        }
        self.line(&format!("for (size_t _i = 0; _i < {}; _i++) {{", n_var));
        self.indent += 1;
        if !self.elide_current_fn {
            for inv in &fw.invariants {
                let ic = self.emit_expr(inv);
                self.line(&format!("if (!({})) kolvyr_panic(\"sweep invariant violated\");", ic));
            }
        }
        for (idx, st) in fw.stages.iter().enumerate() {
            self.line(&format!("/* fused stage {} */", idx + 1));
            self.emit_stage_body(&st.predicate, &st.body, plan.simd_vectorizable);
        }
        self.indent -= 1;
        self.line("}");

        self.active_sweep = prev_sweep;
        self.indent -= 1;
        self.line("}");
    }

    fn emit_stage_body(&mut self, predicate: &Option<Expr>, body: &[Stmt], branchless: bool) {
        if let Some(pred) = predicate {
            let pred_c = self.emit_expr(pred);
            if branchless && body.iter().all(|s| matches!(s, Stmt::Assign { .. })) {
                // Emit branchless predicated arithmetic so GCC 16 emits AVX2 vblendvpd / vcmppd
                let cvar = self.next_tmp("mask");
                self.line(&format!("const int {} = ({});", cvar, pred_c));
                for s in body {
                    if let Stmt::Assign { target, op, value, .. } = s {
                        let lhs = self.emit_expr(target);
                        let rhs = self.emit_expr(value);
                        let expr_val = match op {
                            AssignOp::Assign => format!("({}) ? ({}) : ({})", cvar, rhs, lhs),
                            AssignOp::AddAssign => format!("({}) ? (({}) + ({})) : ({})", cvar, lhs, rhs, lhs),
                            AssignOp::SubAssign => format!("({}) ? (({}) - ({})) : ({})", cvar, lhs, rhs, lhs),
                            AssignOp::MulAssign => format!("({}) ? (({}) * ({})) : ({})", cvar, lhs, rhs, lhs),
                            AssignOp::DivAssign => format!("({}) ? (({}) / ({})) : ({})", cvar, lhs, rhs, lhs),
                        };
                        self.line(&format!("{} = {};", lhs, expr_val));
                    }
                }
            } else {
                self.line(&format!("if ({}) {{", pred_c));
                self.indent += 1;
                self.emit_stmts(body);
                self.indent -= 1;
                self.line("}");
            }
        } else {
            self.emit_stmts(body);
        }
    }

    fn emit_expr(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Int(n) => format!("((int64_t){}LL)", n),
            ExprKind::Float(f) => {
                let s = format!("{:?}", f);
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    s
                } else {
                    format!("{}.0", s)
                }
            }
            ExprKind::Bool(b) => if *b { "true".into() } else { "false".into() },
            ExprKind::Char(c) => format!("((uint32_t){})", *c as u32),
            ExprKind::Str(s) => format!("kolvyr_str_lit(\"{}\")", escape_c_str(s)),
            ExprKind::InterpStr(parts) => {
                let mut fmt = String::new();
                let mut args = Vec::new();
                for p in parts {
                    match p {
                        InterpExprPart::Literal(lit) => {
                            for ch in lit.chars() {
                                if ch == '%' {
                                    fmt.push_str("%%");
                                } else {
                                    fmt.push(ch);
                                }
                            }
                        }
                        InterpExprPart::Expr(sub) => {
                            let c_expr = self.emit_expr(sub);
                            match &sub.ty {
                                TypeExpr::I64 | TypeExpr::I32 => {
                                    fmt.push_str("%lld");
                                    args.push(format!("(long long)({})", c_expr));
                                }
                                TypeExpr::U64 | TypeExpr::U32 => {
                                    fmt.push_str("%llu");
                                    args.push(format!("(unsigned long long)({})", c_expr));
                                }
                                TypeExpr::F64 | TypeExpr::F32 => {
                                    fmt.push_str("%.6g");
                                    args.push(format!("(double)({})", c_expr));
                                }
                                TypeExpr::Bool => {
                                    fmt.push_str("%s");
                                    args.push(format!("(({}) ? \"true\" : \"false\")", c_expr));
                                }
                                TypeExpr::Str => {
                                    fmt.push_str("%.*s");
                                    let tmp = c_expr;
                                    args.push(format!("(int)({}).len, ({}).ptr", tmp, tmp));
                                }
                                _ => {
                                    fmt.push_str("%lld");
                                    args.push(format!("(long long)({})", c_expr));
                                }
                            }
                        }
                    }
                }
                if args.is_empty() {
                    format!("kolvyr_str_lit(\"{}\")", escape_c_str(&fmt))
                } else {
                    format!("kolvyr_str_fmt(\"{}\", {})", escape_c_str(&fmt), args.join(", "))
                }
            }
            ExprKind::Ident(name) => {
                if self.env.consts.contains_key(name) {
                    format!("C_{}", name)
                } else {
                    name.clone()
                }
            }
            ExprKind::Move(name) => {
                self.mark_local_moved(name);
                name.clone()
            }
            ExprKind::MutArg(inner) => {
                if self.is_ptr_expr(inner) {
                    self.emit_expr(inner)
                } else {
                    let inner_c = self.emit_expr(inner);
                    format!("&({})", inner_c)
                }
            }
            ExprKind::Old(inner) => {
                if let Some(tmp) = self.old_expr_tmps.get(&expr.span.start) {
                    tmp.clone()
                } else {
                    self.emit_expr(inner)
                }
            }
            ExprKind::Forall { var, table, body } => {
                let is_ptr = self.is_ptr_expr(table);
                let op = if is_ptr { "->" } else { "." };
                let tbl_c = self.emit_expr(table);
                let ok_var = self.next_tmp("fa");
                let idx_var = self.next_tmp("fi");
                let is_table = matches!(table.ty, TypeExpr::Table(_));
                let row_decl = match &table.ty {
                    TypeExpr::Table(inner) => {
                        let m = mangle_ty(inner);
                        let ptr_c = if is_ptr { tbl_c.clone() } else { format!("&({})", tbl_c) };
                        format!("{} {} = Tbl_{}_get({}, {});", self.c_type(inner), var, m, ptr_c, idx_var)
                    }
                    TypeExpr::Vec(inner) => {
                        format!("{} {} = ({}){}data[{}];", self.c_type(inner), var, tbl_c, op, idx_var)
                    }
                    _ => format!("int64_t {} = 0;", var),
                };
                let _ = is_table;
                let pred_c = self.emit_expr(body);
                format!(
                    "({{ bool {ok} = true; for (size_t {i} = 0; {i} < ({tbl}){op}len; {i}++) {{ {rdecl} if (!({pred})) {{ {ok} = false; break; }} }} {ok}; }})",
                    ok = ok_var,
                    i = idx_var,
                    tbl = tbl_c,
                    op = op,
                    rdecl = row_decl,
                    pred = pred_c
                )
            }
            ExprKind::Cast { expr: inner, ty } => {
                format!("(({})({}))", self.c_type(ty), self.emit_expr(inner))
            }
            ExprKind::Unary { op, expr: inner } => {
                let sym = match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "!",
                };
                format!("({}({}))", sym, self.emit_expr(inner))
            }
            ExprKind::Binary { op, left, right } => {
                let l = self.emit_expr(left);
                let r = self.emit_expr(right);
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
                format!("(({}) {} ({}))", l, sym, r)
            }
            ExprKind::FieldAccess { object, field } => {
                // Check if this is an SoA sweep column access: `p.x` -> `_col_1_x[_i]`
                if let Some(ref sw) = self.active_sweep {
                    if let ExprKind::Ident(n) = &object.kind {
                        if n == &sw.var && sw.hot_cols.contains(field) {
                            return format!("{}_{}[_i]", sw.col_prefix, field);
                        }
                    }
                }
                // Direct zero-copy SoA column indexing: `tbl[i].col` -> `(tbl.col[(size_t)(i)])` or `(tbl->col[(size_t)(i)])`
                if let ExprKind::Index { object: tbl_expr, index: idx_expr } = &object.kind {
                    if matches!(tbl_expr.ty, TypeExpr::Table(_)) {
                        let op = self.member_op(tbl_expr);
                        let tbl_c = self.emit_expr(tbl_expr);
                        let idx_c = self.emit_expr(idx_expr);
                        if self.elide_current_fn {
                            return format!("(({}){}{}[(size_t)({})])", tbl_c, op, field, idx_c);
                        } else {
                            return format!(
                                "(({}){}{}[kolvyr_check_idx((int64_t)({}), ({}){}len)])",
                                tbl_c, op, field, idx_c, tbl_c, op
                            );
                        }
                    }
                }
                let op = self.member_op(object);
                let obj_c = self.emit_expr(object);
                if matches!(object.ty, TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Str) && field == "len" {
                    format!("((uint64_t)({}){}len)", obj_c, op)
                } else {
                    format!("({}){}{}", obj_c, op, field)
                }
            }
            ExprKind::Index { object, index } => {
                let is_ptr = self.is_ptr_expr(object);
                let op = if is_ptr { "->" } else { "." };
                let obj_c = self.emit_expr(object);
                let idx_c = self.emit_expr(index);
                let safe_idx = if self.elide_current_fn {
                    format!("(size_t)({})", idx_c)
                } else {
                    format!("kolvyr_check_idx((int64_t)({}), ({}){}len)", idx_c, obj_c, op)
                };
                match &object.ty {
                    TypeExpr::Table(inner) => {
                        let ptr_c = if is_ptr { obj_c } else { format!("&({})", obj_c) };
                        format!("Tbl_{}_get({}, {})", mangle_ty(inner), ptr_c, safe_idx)
                    }
                    _ => format!("({}){}data[{}]", obj_c, op, safe_idx),
                }
            }
            ExprKind::StructInit { name, fields, .. } => {
                let mut parts = Vec::new();
                for (fname, fexpr) in fields {
                    let fc = self.emit_expr(fexpr);
                    if let ExprKind::Ident(src) = &fexpr.kind {
                        if is_owned_type(&fexpr.ty, self.env) && !self.ptr_params.contains(src) {
                            self.mark_local_moved(src);
                        }
                    }
                    parts.push(format!(".{} = {}", fname, fc));
                }
                format!("(S_{}){{ {} }}", name, parts.join(", "))
            }
            ExprKind::EnumInit { enum_name, variant, payload } => {
                if variant == "Some" {
                    let p = payload.as_ref().unwrap();
                    let pc = self.emit_expr(p);
                    format!("(Opt_{}){{ .is_some = true, .value = {} }}", mangle_ty(&p.ty), pc)
                } else if variant == "None" {
                    let opt_ty = match &expr.ty {
                        TypeExpr::Option(inner) if **inner != TypeExpr::Unknown => mangle_ty(inner),
                        _ => "int64_t".into(),
                    };
                    format!("(Opt_{}){{ .is_some = false }}", opt_ty)
                } else if variant == "Ok" {
                    let p = payload.as_ref().unwrap();
                    let pc = self.emit_expr(p);
                    if let ExprKind::Ident(src) = &p.kind {
                        if is_owned_type(&p.ty, self.env) && !self.ptr_params.contains(src) {
                            self.mark_local_moved(src);
                        }
                    }
                    let (om, em) = match &expr.ty {
                        TypeExpr::Result(o, e) => (mangle_ty(o), mangle_ty(e)),
                        _ => (mangle_ty(&p.ty), "str".into()),
                    };
                    format!("(Res_{}_{}){{ .is_ok = true, .ok = {} }}", om, em, pc)
                } else if variant == "Err" {
                    let p = payload.as_ref().unwrap();
                    let pc = self.emit_expr(p);
                    if let ExprKind::Ident(src) = &p.kind {
                        if is_owned_type(&p.ty, self.env) && !self.ptr_params.contains(src) {
                            self.mark_local_moved(src);
                        }
                    }
                    let (om, em) = match &expr.ty {
                        TypeExpr::Result(o, e) => (mangle_ty(o), mangle_ty(e)),
                        _ => ("i64".into(), mangle_ty(&p.ty)),
                    };
                    format!("(Res_{}_{}){{ .is_ok = false, .err = {} }}", om, em, pc)
                } else {
                    let en = enum_name.clone().unwrap_or_else(|| {
                        self.env
                            .enums
                            .iter()
                            .find(|(_, info)| info.variants.contains_key(variant))
                            .map(|(n, _)| n.clone())
                            .unwrap_or_default()
                    });
                    if let Some(p) = payload {
                        format!(
                            "(S_{}){{ .tag = TAG_{}_{}, .data.v_{} = {} }}",
                            en,
                            en,
                            variant,
                            variant,
                            self.emit_expr(p)
                        )
                    } else {
                        format!("(S_{}){{ .tag = TAG_{}_{} }}", en, en, variant)
                    }
                }
            }
            ExprKind::Try(inner) => {
                let res_c = self.emit_expr(inner);
                let tmp = self.next_tmp("try");
                let rct = self.c_type(&inner.ty);
                self.line(&format!("{} {} = {};", rct, tmp, res_c));
                self.line(&format!("if (!{}.is_ok) {{", tmp));
                self.indent += 1;
                let ret_ct = self.c_type(&self.current_ret);
                self.emit_free_all_except(None);
                self.line(&format!("return ({}){{ .is_ok = false, .err = {}.err }};", ret_ct, tmp));
                self.indent -= 1;
                self.line("}");
                format!("{}.ok", tmp)
            }
            ExprKind::Closure { params, ret, body, tail, captures } => {
                self.emit_closure_expr(params, ret, body, tail.as_deref(), captures)
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    if self.fn_type_locals.contains(fname) {
                        let mut c_args = vec![format!("{}.env", fname)];
                        for a in args {
                            c_args.push(self.emit_expr(a));
                        }
                        return format!("{}.call({})", fname, c_args.join(", "));
                    }
                    if let Some(builtin) = self.emit_builtin_call(fname, args) {
                        return builtin;
                    }
                    let mut c_args = Vec::new();
                    if let Some(sig) = self.env.functions.get(fname) {
                        if !sig.needs.is_empty() {
                            c_args.push("_ctx".to_string());
                        }
                        for (i, a) in args.iter().enumerate() {
                            let ac = self.emit_call_arg(a, sig.params.get(i));
                            c_args.push(ac);
                        }
                    } else {
                        for a in args {
                            c_args.push(self.emit_expr(a));
                        }
                    }
                    let cname = if fname == "main" {
                        "fn_kolvyr_main".into()
                    } else {
                        format!("fn_u_{}", fname)
                    };
                    return format!("{}({})", cname, c_args.join(", "));
                }
                let cc = self.emit_expr(callee);
                let ca: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                format!("{}({})", cc, ca.join(", "))
            }
            ExprKind::MethodCall { receiver, method, type_args, args } => {
                if let ExprKind::Ident(name) = &receiver.kind {
                    if name == "Vec" && method == "new" {
                        let m = type_args.first().map(mangle_ty).unwrap_or_else(|| "i64".into());
                        return format!("Vec_{}_new()", m);
                    }
                    if name == "Table" && method == "new" {
                        let m = type_args.first().map(mangle_ty).unwrap_or_default();
                        return format!("Tbl_{}_new()", m);
                    }
                    if name == "Table" && method == "with_capacity" {
                        let m = type_args.first().map(mangle_ty).unwrap_or_default();
                        let cap_c = args.first().map(|a| self.emit_expr(a)).unwrap_or_else(|| "64".into());
                        return format!("Tbl_{}_with_capacity((size_t)({}))", m, cap_c);
                    }
                    if name == "Map" && method == "new" {
                        let km = type_args.first().map(mangle_ty).unwrap_or_else(|| "str".into());
                        let vm = type_args.get(1).map(mangle_ty).unwrap_or_else(|| "i64".into());
                        return format!("Map_{}_{}_new()", km, vm);
                    }
                    if self.env.services.contains_key(name) {
                        let mut c_args = vec!["(void*)_ctx".to_string()];
                        for a in args {
                            c_args.push(self.emit_expr(a));
                        }
                        return format!("_ctx->svc_{}->{}({})", name, method, c_args.join(", "));
                    }
                    let full = format!("{}.{}", name, method);
                    if let Some(sig) = self.env.functions.get(&full) {
                        let mut c_args = Vec::new();
                        if !sig.needs.is_empty() {
                            c_args.push("_ctx".to_string());
                        }
                        for (i, a) in args.iter().enumerate() {
                            c_args.push(self.emit_call_arg(a, sig.params.get(i)));
                        }
                        return format!("fn_m_{}_{}({})", name, method, c_args.join(", "));
                    }
                }

                let is_ptr = self.is_ptr_expr(receiver);
                let op = if is_ptr { "->" } else { "." };
                let rc = self.emit_expr(receiver);
                let rptr = if is_ptr { rc.clone() } else { format!("&({})", rc) };
                match &receiver.ty {
                    TypeExpr::Vec(inner) => {
                        let vt = format!("Vec_{}", mangle_ty(inner));
                        match method.as_str() {
                            "push" => format!("{}_push({}, {})", vt, rptr, self.emit_expr(&args[0])),
                            "reserve" => format!("{}_reserve({}, (size_t)({}))", vt, rptr, self.emit_expr(&args[0])),
                            "clear" => format!("{}_clear({})", vt, rptr),
                            "len" => format!("((uint64_t)({}){}len)", rc, op),
                            "clone" => format!("{}_clone({})", vt, rptr),
                            "get" => format!("({}){}data[(size_t)({})]", rc, op, self.emit_expr(&args[0])),
                            _ => format!("{}_{}({})", vt, method, rptr),
                        }
                    }
                    TypeExpr::Table(inner) => {
                        let tt = format!("Tbl_{}", mangle_ty(inner));
                        match method.as_str() {
                            "push" => format!("{}_push({}, {})", tt, rptr, self.emit_expr(&args[0])),
                            "reserve" => format!("{}_reserve({}, (size_t)({}))", tt, rptr, self.emit_expr(&args[0])),
                            "clear" => format!("{}_clear({})", tt, rptr),
                            "swap_remove" => format!("{}_swap_remove({}, (size_t)({}))", tt, rptr, self.emit_expr(&args[0])),
                            "len" => format!("((uint64_t)({}){}len)", rc, op),
                            "get" => format!("{}_get({}, (size_t)({}))", tt, rptr, self.emit_expr(&args[0])),
                            _ => format!("{}_{}({})", tt, method, rptr),
                        }
                    }
                    TypeExpr::Map(k, v) => {
                        let mt = format!("Map_{}_{}", mangle_ty(k), mangle_ty(v));
                        match method.as_str() {
                            "set" => format!("{}_set({}, {}, {})", mt, rptr, self.emit_expr(&args[0]), self.emit_expr(&args[1])),
                            "get" => format!("{}_get({}, {})", mt, rptr, self.emit_expr(&args[0])),
                            "get_or" => format!("{}_get_or({}, {}, {})", mt, rptr, self.emit_expr(&args[0]), self.emit_expr(&args[1])),
                            "contains" => format!("{}_contains({}, {})", mt, rptr, self.emit_expr(&args[0])),
                            "remove" => format!("{}_remove({}, {})", mt, rptr, self.emit_expr(&args[0])),
                            "clear" => format!("{}_clear({})", mt, rptr),
                            "len" => format!("((uint64_t)({}){}len)", rc, op),
                            _ => format!("{}_{}({})", mt, method, rptr),
                        }
                    }
                    TypeExpr::Option(_) => match method.as_str() {
                        "is_some" => format!("(({}).is_some)", rc),
                        "is_none" => format!("(!({}).is_some)", rc),
                        "unwrap_or" => format!("(({}).is_some ? ({}).value : ({}))", rc, rc, self.emit_expr(&args[0])),
                        _ => "0".into(),
                    },
                    TypeExpr::Result(_, _) => match method.as_str() {
                        "is_ok" => format!("(({}).is_ok)", rc),
                        "is_err" => format!("(!({}).is_ok)", rc),
                        "unwrap_or" => format!("(({}).is_ok ? ({}).ok : ({}))", rc, rc, self.emit_expr(&args[0])),
                        _ => "0".into(),
                    },
                    TypeExpr::Str if method == "len" => format!("((uint64_t)({}){}len)", rc, op),
                    TypeExpr::Str if method == "clone" => format!("kolvyr_str_clone({})", rc),
                    TypeExpr::Named(sname) => {
                        let full = format!("{}.{}", sname, method);
                        let mut c_args = Vec::new();
                        if let Some(sig) = self.env.functions.get(&full) {
                            if !sig.needs.is_empty() {
                                c_args.push("_ctx".to_string());
                            }
                            let mut self_arg = rc;
                            if let Some(p0) = sig.params.first() {
                                if p0.mode == ParamMode::Mut {
                                    if !is_ptr {
                                        self_arg = format!("&({})", self_arg);
                                    }
                                }
                            }
                            c_args.push(self_arg);
                            for (i, a) in args.iter().enumerate() {
                                c_args.push(self.emit_call_arg(a, sig.params.get(i + 1)));
                            }
                        } else {
                            c_args.push(rc);
                            for a in args {
                                c_args.push(self.emit_expr(a));
                            }
                        }
                        format!("fn_m_{}_{}({})", sname, method, c_args.join(", "))
                    }
                    _ => {
                        let ca: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                        format!("{}({})", method, ca.join(", "))
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => self.emit_match_expr(scrutinee, arms, &expr.ty),
            ExprKind::SweepReduce { parallel, var, table_expr, predicate, op, body, plan } => {
                self.emit_sweep_reduce(*parallel, var, table_expr, predicate, *op, body, plan.as_ref(), &expr.ty)
            }
            ExprKind::Block(stmts, tail) => {
                let res_tmp = self.next_tmp("blk");
                let has_val = tail.is_some() && expr.ty != TypeExpr::Void;
                if has_val {
                    let rt = self.c_type(&expr.ty);
                    self.line(&format!("{} {};", rt, res_tmp));
                }
                self.line("{");
                self.indent += 1;
                self.push_scope();
                self.emit_stmts(stmts);
                if let Some(t) = tail {
                    let tc = self.emit_expr(t);
                    if has_val {
                        self.line(&format!("{} = {};", res_tmp, tc));
                    } else {
                        self.line(&format!("(void)({});", tc));
                    }
                }
                self.pop_scope_and_free(None);
                self.indent -= 1;
                self.line("}");
                if has_val { res_tmp } else { "0".into() }
            }
        }
    }

    fn emit_call_arg(&mut self, arg: &Expr, param: Option<&Param>) -> String {
        if let Some(p) = param {
            if p.mode == ParamMode::Move {
                if let ExprKind::Ident(n) = &arg.kind {
                    self.mark_local_moved(n);
                } else if let ExprKind::Move(n) = &arg.kind {
                    self.mark_local_moved(n);
                }
            }
            if p.mode == ParamMode::Borrow && matches!(p.ty, TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _)) {
                let already_ptr = self.is_ptr_expr(arg);
                let ac = self.emit_expr(arg);
                return if already_ptr { ac } else { format!("&({})", ac) };
            }
            if p.mode == ParamMode::Mut {
                if !matches!(arg.kind, ExprKind::MutArg(_)) {
                    let already_ptr = self.is_ptr_expr(arg);
                    let ac = self.emit_expr(arg);
                    return if already_ptr { ac } else { format!("&({})", ac) };
                }
            }
        }
        self.emit_expr(arg)
    }

    fn emit_builtin_call(&mut self, name: &str, args: &[Expr]) -> Option<String> {
        match name {
            "print" => {
                let s = self.emit_expr(&args[0]);
                Some(format!("kolvyr_print_str({})", s))
            }
            "println" => {
                let s = self.emit_expr(&args[0]);
                Some(format!("kolvyr_println_str({})", s))
            }
            "time_ns" => Some("kolvyr_time_ns()".into()),
            "time_ms" => Some("kolvyr_time_ms()".into()),
            "abs_f64" => Some(format!("fabs((double)({}))", self.emit_expr(&args[0]))),
            "sqrt" => Some(format!("sqrt((double)({}))", self.emit_expr(&args[0]))),
            "sin" => Some(format!("sin((double)({}))", self.emit_expr(&args[0]))),
            "cos" => Some(format!("cos((double)({}))", self.emit_expr(&args[0]))),
            "exp" => Some(format!("exp((double)({}))", self.emit_expr(&args[0]))),
            "log" => Some(format!("log((double)({}))", self.emit_expr(&args[0]))),
            "log2" => Some(format!("log2((double)({}))", self.emit_expr(&args[0]))),
            "log10" => Some(format!("log10((double)({}))", self.emit_expr(&args[0]))),
            "tanh" => Some(format!("tanh((double)({}))", self.emit_expr(&args[0]))),
            "tan" => Some(format!("tan((double)({}))", self.emit_expr(&args[0]))),
            "pow" => Some(format!("pow((double)({}), (double)({}))", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "floor" => Some(format!("floor((double)({}))", self.emit_expr(&args[0]))),
            "ceil" => Some(format!("ceil((double)({}))", self.emit_expr(&args[0]))),
            "min_f64" => Some(format!("fmin((double)({}), (double)({}))", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "max_f64" => Some(format!("fmax((double)({}), (double)({}))", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "clamp_f64" => Some(format!(
                "fmin(fmax((double)({}), (double)({})), (double)({}))",
                self.emit_expr(&args[0]),
                self.emit_expr(&args[1]),
                self.emit_expr(&args[2])
            )),
            "rng_seed" => Some(format!("kolvyr_rng_seed((uint64_t)({}))", self.emit_expr(&args[0]))),
            "rand_u64" => Some("kolvyr_rand_u64()".into()),
            "rand_int" => Some(format!("kolvyr_rand_int((int64_t)({}))", self.emit_expr(&args[0]))),
            "rand_f64" => Some("kolvyr_rand_f64()".into()),
            "rand_normal" => Some("kolvyr_rand_normal()".into()),
            "read_file" => Some(format!("kolvyr_read_file({})", self.emit_expr(&args[0]))),
            "write_file" => Some(format!("kolvyr_write_file({}, {})", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "str_byte_at" => Some(format!("kolvyr_str_byte_at({}, (int64_t)({}))", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "char_from_byte" => Some(format!("kolvyr_char_from_byte((int64_t)({}))", self.emit_expr(&args[0]))),
            "vec_zeros_f64" => {
                let n = self.emit_expr(&args[0]);
                Some(format!(
                    "({{ size_t _zn = (size_t)({}); Vec_f64 _zv = {{ (double*)calloc(_zn ? _zn : 1, sizeof(double)), _zn, _zn ? _zn : 1 }}; _zv; }})",
                    n
                ))
            }
            "vec_zeros_i64" => {
                let n = self.emit_expr(&args[0]);
                Some(format!(
                    "({{ size_t _zn = (size_t)({}); Vec_i64 _zv = {{ (int64_t*)calloc(_zn ? _zn : 1, sizeof(int64_t)), _zn, _zn ? _zn : 1 }}; _zv; }})",
                    n
                ))
            }
            "vec_fill_f64" => {
                let target_is_ptr = match &args[0].kind {
                    ExprKind::MutArg(inner) => self.is_ptr_expr(inner),
                    _ => self.is_ptr_expr(&args[0]),
                };
                let vc = self.emit_expr(&args[0]);
                let vptr = match &args[0].kind {
                    ExprKind::MutArg(_) => vc,
                    _ if target_is_ptr => vc,
                    _ => format!("&({})", vc),
                };
                let val = self.emit_expr(&args[1]);
                Some(format!(
                    "({{ Vec_f64* _fp = ({}); double _fv = (double)({}); for (size_t _fi = 0; _fi < _fp->len; _fi++) _fp->data[_fi] = _fv; }})",
                    vptr, val
                ))
            }
            "args_len" => Some("kolvyr_args_len()".into()),
            "arg_at" => Some(format!("kolvyr_arg_at((int64_t)({}))", self.emit_expr(&args[0]))),
            "read_line" => Some("kolvyr_read_line()".into()),
            "str_eq" => Some(format!("kolvyr_str_eq({}, {})", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "str_starts_with" => Some(format!("kolvyr_str_starts_with({}, {})", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "str_concat" => Some(format!("kolvyr_str_concat({}, {})", self.emit_expr(&args[0]), self.emit_expr(&args[1]))),
            "parse_i64" => Some(format!("kolvyr_parse_i64({})", self.emit_expr(&args[0]))),
            "parse_f64" => Some(format!("kolvyr_parse_f64({})", self.emit_expr(&args[0]))),
            "write_f64_file" => {
                let p = self.emit_expr(&args[0]);
                let is_ptr = self.is_ptr_expr(&args[1]);
                let op = if is_ptr { "->" } else { "." };
                let v = self.emit_expr(&args[1]);
                Some(format!("kolvyr_write_f64_buf({}, ({}){}data, ({}){}len)", p, v, op, v, op))
            }
            "read_f64_file" => {
                let p = self.emit_expr(&args[0]);
                Some(format!(
                    "({{ size_t _rn = 0; double* _rd = kolvyr_read_f64_buf({}, &_rn); Vec_f64 _rv = {{ _rd, _rn, _rn }}; _rv; }})",
                    p
                ))
            }
            "blas_dot" => {
                let a = self.emit_vec_data_expr(&args[0]);
                let b = self.emit_vec_data_expr(&args[1]);
                let n = self.emit_expr(&args[2]);
                Some(format!("kolvyr_blas_dot({}, {}, (int64_t)({}))", a, b, n))
            }
            "blas_axpy" => {
                let al = self.emit_expr(&args[0]);
                let x = self.emit_vec_data_expr(&args[1]);
                let y = self.emit_vec_data_expr(&args[2]);
                let n = self.emit_expr(&args[3]);
                Some(format!("kolvyr_blas_axpy((double)({}), {}, {}, (int64_t)({}))", al, x, y, n))
            }
            "blas_gemv" => {
                let a = self.emit_vec_data_expr(&args[0]);
                let x = self.emit_vec_data_expr(&args[1]);
                let y = self.emit_vec_data_expr(&args[2]);
                let m = self.emit_expr(&args[3]);
                let k = self.emit_expr(&args[4]);
                Some(format!("kolvyr_blas_gemv({}, {}, {}, (int64_t)({}), (int64_t)({}))", a, x, y, m, k))
            }
            "blas_gemm" => {
                let a = self.emit_vec_data_expr(&args[0]);
                let b = self.emit_vec_data_expr(&args[1]);
                let c = self.emit_vec_data_expr(&args[2]);
                let m = self.emit_expr(&args[3]);
                let k = self.emit_expr(&args[4]);
                let n = self.emit_expr(&args[5]);
                Some(format!("kolvyr_blas_gemm({}, {}, {}, (int64_t)({}), (int64_t)({}), (int64_t)({}))", a, b, c, m, k, n))
            }
            "blas_gemm_nt" => {
                let a = self.emit_vec_data_expr(&args[0]);
                let b = self.emit_vec_data_expr(&args[1]);
                let c = self.emit_vec_data_expr(&args[2]);
                let m = self.emit_expr(&args[3]);
                let k = self.emit_expr(&args[4]);
                let n = self.emit_expr(&args[5]);
                Some(format!("kolvyr_blas_gemm_nt({}, {}, {}, (int64_t)({}), (int64_t)({}), (int64_t)({}))", a, b, c, m, k, n))
            }
            "blas_gemm_tn" => {
                let a = self.emit_vec_data_expr(&args[0]);
                let b = self.emit_vec_data_expr(&args[1]);
                let c = self.emit_vec_data_expr(&args[2]);
                let m = self.emit_expr(&args[3]);
                let k = self.emit_expr(&args[4]);
                let n = self.emit_expr(&args[5]);
                Some(format!("kolvyr_blas_gemm_tn({}, {}, {}, (int64_t)({}), (int64_t)({}), (int64_t)({}))", a, b, c, m, k, n))
            }
            "to_f64" => Some(format!("((double)({}))", self.emit_expr(&args[0]))),
            "to_i64" => Some(format!("((int64_t)({}))", self.emit_expr(&args[0]))),
            "to_u64" => Some(format!("((uint64_t)({}))", self.emit_expr(&args[0]))),
            "fmt_f64" => {
                let v = self.emit_expr(&args[0]);
                let p = args.get(1).map(|a| self.emit_expr(a)).unwrap_or_else(|| "2".into());
                Some(format!("kolvyr_fmt_f64((double)({}), {})", v, p))
            }
            "approx_eq" => {
                let a = self.emit_expr(&args[0]);
                let b = self.emit_expr(&args[1]);
                let e = args.get(2).map(|x| self.emit_expr(x)).unwrap_or_else(|| "1e-6".into());
                Some(format!("kolvyr_approx_eq((double)({}), (double)({}), (double)({}))", a, b, e))
            }
            _ => None,
        }
    }

    fn emit_match_expr(&mut self, scrutinee: &Expr, arms: &[MatchArm], ret_ty: &TypeExpr) -> String {
        let sc = self.emit_expr(scrutinee);
        let sc_tmp = self.next_tmp("match");
        let res_tmp = self.next_tmp("mres");
        self.line(&format!("{} {} = {};", self.c_type(&scrutinee.ty), sc_tmp, sc));
        let has_val = *ret_ty != TypeExpr::Void;
        if has_val {
            self.line(&format!("{} {} = {{0}};", self.c_type(ret_ty), res_tmp));
        }

        for (i, arm) in arms.iter().enumerate() {
            let kw = if i == 0 { "if" } else { "else if" };
            match &arm.pattern {
                Pattern::Wildcard | Pattern::Ident(_) => {
                    if i == 0 {
                        self.line("{");
                    } else {
                        self.line("else {");
                    }
                    self.indent += 1;
                    if let Pattern::Ident(b) = &arm.pattern {
                        self.line(&format!("{} {} = {};", self.c_type(&scrutinee.ty), b, sc_tmp));
                    }
                }
                Pattern::Int(n) => {
                    self.line(&format!("{} ({} == {}) {{", kw, sc_tmp, n));
                    self.indent += 1;
                }
                Pattern::Bool(b) => {
                    self.line(&format!("{} ({} == {}) {{", kw, sc_tmp, if *b { "true" } else { "false" }));
                    self.indent += 1;
                }
                Pattern::Variant { enum_name, variant, binding } => {
                    if variant == "Some" {
                        self.line(&format!("{} ({}.is_some) {{", kw, sc_tmp));
                        self.indent += 1;
                        if let Some(b) = binding {
                            let inner_ct = match &scrutinee.ty {
                                TypeExpr::Option(t) => self.c_type(t),
                                _ => "int64_t".into(),
                            };
                            self.line(&format!("{} {} = {}.value;", inner_ct, b, sc_tmp));
                        }
                    } else if variant == "None" {
                        self.line(&format!("{} (!{}.is_some) {{", kw, sc_tmp));
                        self.indent += 1;
                    } else if variant == "Ok" {
                        self.line(&format!("{} ({}.is_ok) {{", kw, sc_tmp));
                        self.indent += 1;
                        if let Some(b) = binding {
                            let ok_ct = match &scrutinee.ty {
                                TypeExpr::Result(o, _) => self.c_type(o),
                                _ => "int64_t".into(),
                            };
                            self.line(&format!("{} {} = {}.ok;", ok_ct, b, sc_tmp));
                        }
                    } else if variant == "Err" {
                        self.line(&format!("{} (!{}.is_ok) {{", kw, sc_tmp));
                        self.indent += 1;
                        if let Some(b) = binding {
                            let err_ct = match &scrutinee.ty {
                                TypeExpr::Result(_, e) => self.c_type(e),
                                _ => "KolvyrStr".into(),
                            };
                            self.line(&format!("{} {} = {}.err;", err_ct, b, sc_tmp));
                        }
                    } else {
                        let en = enum_name.clone().unwrap_or_else(|| match &scrutinee.ty {
                            TypeExpr::Named(n) => n.clone(),
                            _ => String::new(),
                        });
                        self.line(&format!("{} ({}.tag == TAG_{}_{}) {{", kw, sc_tmp, en, variant));
                        self.indent += 1;
                        if let Some(b) = binding {
                            let pt = self
                                .env
                                .enums
                                .get(&en)
                                .and_then(|e| e.variants.get(variant))
                                .and_then(|p| p.clone())
                                .unwrap_or(TypeExpr::I64);
                            self.line(&format!("{} {} = {}.data.v_{};", self.c_type(&pt), b, sc_tmp, variant));
                        }
                    }
                }
            }
            let bc = self.emit_expr(&arm.body);
            if has_val {
                self.line(&format!("{} = {};", res_tmp, bc));
            } else {
                self.line(&format!("(void)({});", bc));
            }
            self.indent -= 1;
            self.line("}");
        }
        if has_val { res_tmp } else { "0".into() }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_sweep_reduce(
        &mut self,
        parallel: bool,
        var: &str,
        table_expr: &Expr,
        predicate: &Option<Box<Expr>>,
        op: ReduceOp,
        body: &Expr,
        plan: Option<&SoaPlan>,
        ret_ty: &TypeExpr,
    ) -> String {
        let Some(plan) = plan else {
            return "0".into();
        };
        let tbl_is_ptr = self.is_ptr_expr(table_expr);
        let mem_op = if tbl_is_ptr { "->" } else { "." };
        let tbl_c = self.emit_expr(table_expr);
        let prefix = self.next_tmp("col");
        let n_var = self.next_tmp("n");
        let acc = self.next_tmp("acc");
        let ct = self.c_type(ret_ty);
        let (init, red_clause) = match op {
            ReduceOp::Sum => ("0".to_string(), format!("reduction(+:{})", acc)),
            ReduceOp::Count => ("0ULL".to_string(), format!("reduction(+:{})", acc)),
            ReduceOp::Min => (
                if ret_ty.is_float() { "DBL_MAX".into() } else { "INT64_MAX".into() },
                format!("reduction(min:{})", acc),
            ),
            ReduceOp::Max => (
                if ret_ty.is_float() { "-DBL_MAX".into() } else { "INT64_MIN".into() },
                format!("reduction(max:{})", acc),
            ),
        };

        self.line(&format!("{} {} = {};", ct, acc, init));
        self.line("{");
        self.indent += 1;
        self.line(&format!(
            "/* Kolvyr SoA sweep reduce ({}) on {} | hot: {} / {} cols ({:.1}% bandwidth saved) | simd: {} | parallel: {} */",
            op.name(),
            plan.table_struct,
            plan.hot_cols.len(),
            plan.all_cols.len(),
            plan.bandwidth_saved_pct,
            plan.simd_vectorizable,
            parallel
        ));
        self.line(&format!("const size_t {} = ({}){}len;", n_var, tbl_c, mem_op));
        self.emit_hot_col_bindings(&tbl_c, tbl_is_ptr, &plan.table_struct, &plan.hot_cols, &prefix);

        let prev_sweep = self.active_sweep.replace(ActiveSweep {
            var: var.to_string(),
            hot_cols: plan.hot_cols.clone(),
            col_prefix: prefix,
        });

        if parallel {
            self.line(&format!("#pragma omp parallel for schedule(static) {}", red_clause));
        } else if plan.simd_vectorizable {
            self.line(&format!("#pragma omp simd {}", red_clause));
        }
        self.line(&format!("for (size_t _i = 0; _i < {}; _i++) {{", n_var));
        self.indent += 1;
        let pred_c = predicate.as_ref().map(|p| self.emit_expr(p));
        let body_c = self.emit_expr(body);
        match (op, pred_c) {
            (ReduceOp::Count, Some(pc)) => {
                self.line(&format!("{} += ({}) ? 1ULL : 0ULL;", acc, pc));
            }
            (ReduceOp::Count, None) => {
                self.line(&format!("{} += 1ULL;", acc));
            }
            (ReduceOp::Sum, Some(pc)) => {
                self.line(&format!("{} += ({}) ? (({})({})) : ({})0;", acc, pc, ct, body_c, ct));
            }
            (ReduceOp::Sum, None) => {
                self.line(&format!("{} += ({})({});", acc, ct, body_c));
            }
            (ReduceOp::Min, Some(pc)) => {
                self.line(&format!("{} _v = ({}) ? (({})({})) : {}; if (_v < {}) {} = _v;", ct, pc, ct, body_c, init, acc, acc));
            }
            (ReduceOp::Min, None) => {
                self.line(&format!("{} _v = ({})({}); if (_v < {}) {} = _v;", ct, ct, body_c, acc, acc));
            }
            (ReduceOp::Max, Some(pc)) => {
                self.line(&format!("{} _v = ({}) ? (({})({})) : {}; if (_v > {}) {} = _v;", ct, pc, ct, body_c, init, acc, acc));
            }
            (ReduceOp::Max, None) => {
                self.line(&format!("{} _v = ({})({}); if (_v > {}) {} = _v;", ct, ct, body_c, acc, acc));
            }
        }
        self.indent -= 1;
        self.line("}");

        self.active_sweep = prev_sweep;
        self.indent -= 1;
        self.line("}");
        acc
    }

    fn emit_vec_data_expr(&mut self, arg: &Expr) -> String {
        let is_ptr = match &arg.kind {
            ExprKind::MutArg(inner) => self.is_ptr_expr(inner),
            _ => self.is_ptr_expr(arg),
        };
        let op = if is_ptr || matches!(&arg.kind, ExprKind::MutArg(_)) { "->" } else { "." };
        let ac = self.emit_expr(arg);
        format!("({}){}data", ac, op)
    }

    fn emit_closure_expr(
        &mut self,
        params: &[(String, TypeExpr)],
        ret: &TypeExpr,
        body: &[Stmt],
        tail: Option<&Expr>,
        captures: &[(String, TypeExpr)],
    ) -> String {
        self.closure_counter += 1;
        let id = self.closure_counter;
        let pm: Vec<String> = params.iter().map(|(_, t)| mangle_ty(t)).collect();
        let pname = if pm.is_empty() { "void".to_string() } else { pm.join("_") };
        let rm = mangle_ty(ret);
        let fn_struct = format!("Fn_{}_to_{}", pname, rm);
        let tramp_name = format!("fn_clo_{}", id);
        let env_struct = format!("Env_clo_{}", id);

        // Emit capture env struct & static trampoline function
        let mut def = String::new();
        if !captures.is_empty() {
            let _ = writeln!(def, "typedef struct {{");
            for (cn, ct) in captures {
                let _ = writeln!(def, "    {} {};", self.c_type(ct), cn);
            }
            let _ = writeln!(def, "}} {};", env_struct);
        }

        let mut c_params = vec!["const void* _env_raw".to_string()];
        for (pn, pt) in params {
            c_params.push(format!("{} {}", self.c_type(pt), pn));
        }
        let _ = writeln!(def, "static {} {}({}) {{", self.c_type(ret), tramp_name, c_params.join(", "));
        if !captures.is_empty() {
            let _ = writeln!(def, "    {} _env;", env_struct);
            let _ = writeln!(def, "    memcpy(&_env, _env_raw, sizeof({}));", env_struct);
            for (cn, ct) in captures {
                let _ = writeln!(def, "    {} {} = _env.{};", self.c_type(ct), cn, cn);
            }
        } else {
            let _ = writeln!(def, "    (void)_env_raw;");
        }

        // Save codegen state and emit body into trampoline
        let saved_out = std::mem::take(&mut self.out);
        let saved_indent = self.indent;
        let saved_locals = std::mem::take(&mut self.locals);
        let saved_ptr_params = std::mem::take(&mut self.ptr_params);
        let saved_ret = self.current_ret.clone();
        self.indent = 1;
        self.push_scope();
        self.current_ret = ret.clone();
        self.emit_stmts(body);
        if let Some(t) = tail {
            let tc = self.emit_expr(t);
            if *ret == TypeExpr::Void {
                self.line(&format!("(void)({});", tc));
            } else {
                self.line(&format!("return {};", tc));
            }
        }
        self.pop_scope_and_free(None);
        let body_c = std::mem::replace(&mut self.out, saved_out);
        self.indent = saved_indent;
        self.locals = saved_locals;
        self.ptr_params = saved_ptr_params;
        self.current_ret = saved_ret;

        def.push_str(&body_c);
        def.push_str("}\n");
        self.closure_defs.push(def);

        // Emit local closure struct value with inline captured environment
        let ctmp = self.next_tmp("clo");
        self.line(&format!("{} {} = {{ .call = {} }};", fn_struct, ctmp, tramp_name));
        if !captures.is_empty() {
            let etmp = self.next_tmp("env");
            let mut inits = Vec::new();
            for (cn, _) in captures {
                inits.push(format!(".{} = {}", cn, cn));
            }
            self.line(&format!("{} {} = {{ {} }};", env_struct, etmp, inits.join(", ")));
            self.line(&format!("memcpy({}.env, &{}, sizeof({}));", ctmp, etmp, env_struct));
        }
        ctmp
    }

    fn snapshot_old_exprs(&mut self, ensures: &[(String, Expr)]) {
        for (_, ens) in ensures {
            self.collect_and_snapshot_old(ens);
        }
    }

    fn collect_and_snapshot_old(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Old(inner) => {
                if !self.old_expr_tmps.contains_key(&expr.span.start) {
                    let val_c = self.emit_expr(inner);
                    let tmp = self.next_tmp("old");
                    let ty = if inner.ty != TypeExpr::Unknown { &inner.ty } else { &expr.ty };
                    self.line(&format!("{} {} = {};", self.c_type(ty), tmp, val_c));
                    self.old_expr_tmps.insert(expr.span.start, tmp);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.collect_and_snapshot_old(left);
                self.collect_and_snapshot_old(right);
            }
            ExprKind::Unary { expr: e, .. } | ExprKind::Cast { expr: e, .. } | ExprKind::MutArg(e) | ExprKind::Try(e) => {
                self.collect_and_snapshot_old(e);
            }
            ExprKind::FieldAccess { object, .. } => self.collect_and_snapshot_old(object),
            ExprKind::Index { object, index } => {
                self.collect_and_snapshot_old(object);
                self.collect_and_snapshot_old(index);
            }
            ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                for a in args {
                    self.collect_and_snapshot_old(a);
                }
            }
            ExprKind::Forall { table, body, .. } => {
                self.collect_and_snapshot_old(table);
                self.collect_and_snapshot_old(body);
            }
            _ => {}
        }
    }

    fn emit_ensures_checks(&mut self, ret_tmp: Option<&str>) {
        let clauses = self.current_ensures.clone();
        for (binder, ens) in clauses {
            self.line("{");
            self.indent += 1;
            if let (Some(rt), true) = (ret_tmp, binder != "_") {
                self.line(&format!("{} {} = {};", self.c_type(&self.current_ret), binder, rt));
            }
            let ec = self.emit_expr(&ens);
            self.line(&format!(
                "if (!({})) kolvyr_panic(\"ensures contract violated\");",
                ec
            ));
            self.indent -= 1;
            self.line("}");
        }
    }
}

fn free_expr_for_mangle(m: &str, access: &str) -> Option<String> {
    match m {
        "str" => Some(format!("kolvyr_str_free(&{});", access)),
        _ if m.starts_with("Vec_") || m.starts_with("Tbl_") || m.starts_with("Map_") => {
            Some(format!("{}_free(&{});", m, access))
        }
        _ => None,
    }
}

fn mangle_ty(ty: &TypeExpr) -> String {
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
        TypeExpr::Generic(n, args) => format!("{}__{}", n, args.iter().map(mangle_ty).collect::<Vec<_>>().join("__")),
        TypeExpr::Vec(t) => format!("Vec_{}", mangle_ty(t)),
        TypeExpr::Table(t) => format!("Tbl_{}", mangle_ty(t)),
        TypeExpr::Map(k, v) => format!("Map_{}_{}", mangle_ty(k), mangle_ty(v)),
        TypeExpr::Option(t) => format!("Opt_{}", mangle_ty(t)),
        TypeExpr::Result(o, e) => format!("Res_{}_{}", mangle_ty(o), mangle_ty(e)),
        TypeExpr::Fn(ps, r) => {
            let pm = if ps.is_empty() { "void".to_string() } else { ps.iter().map(mangle_ty).collect::<Vec<_>>().join("_") };
            format!("Fn_{}_to_{}", pm, mangle_ty(r))
        }
        TypeExpr::Unknown => "i64".into(),
    }
}

fn unmangle_c_type(m: &str) -> String {
    match m {
        "i64" => "int64_t".into(),
        "u64" => "uint64_t".into(),
        "i32" => "int32_t".into(),
        "u32" => "uint32_t".into(),
        "f64" => "double".into(),
        "f32" => "float".into(),
        "bool" => "bool".into(),
        "str" => "KolvyrStr".into(),
        "void" => "void".into(),
        other if other.starts_with("Vec_")
            || other.starts_with("Tbl_")
            || other.starts_with("Map_")
            || other.starts_with("Opt_")
            || other.starts_with("Res_")
            || other.starts_with("Fn_") => other.to_string(),
        other => format!("S_{}", other),
    }
}

fn escape_c_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c => out.push(c),
        }
    }
    out
}
