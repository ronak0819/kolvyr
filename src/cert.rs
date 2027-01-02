use crate::agent_json::{json_esc, render_capabilities_json};
use crate::ast::Program;
use crate::sema::{CapabilityPolicy, CapabilityReport};
use crate::smt::ProofStatus;
use crate::soa_opt::InspectReport;
use crate::span::LineIndex;
use crate::verify::VerifyReport;

#[derive(Debug, Clone)]
pub struct CertOptions {
    pub strict: bool,
    pub fp_strict: bool,
    pub policy: CapabilityPolicy,
    pub binary_sha256: Option<String>,
}

/// Pure-Rust FIPS 180-4 SHA-256 implementation (zero external crate dependencies).
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in padded.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }

        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);

        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        hex.push_str(&format!("{:08x}", word));
    }
    hex
}

pub fn build_certificate_json(
    file: &str,
    source: &str,
    c_code: &str,
    cuda_code: &str,
    _program: &Program,
    report: &VerifyReport,
    caps: &CapabilityReport,
    soa: &InspectReport,
    opts: &CertOptions,
) -> String {
    let idx = LineIndex::new(source);
    let src_hash = sha256_hex(source.as_bytes());
    let c_hash = sha256_hex(c_code.as_bytes());
    let cu_hash = sha256_hex(cuda_code.as_bytes());
    let bin_hash_json = match &opts.binary_sha256 {
        Some(h) => format!("\"{}\"", json_esc(h)),
        None => "null".into(),
    };
    let denied: Vec<String> = opts
        .policy
        .deny_effects
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();

    let mut soa_structs_json = Vec::new();
    for s in &soa.soa_structs {
        soa_structs_json.push(format!(
            "      {{ \"name\": \"{}\", \"fields\": {}, \"aos_row_bytes\": {}, \"column_alignment\": 64 }}",
            json_esc(&s.name),
            s.field_count,
            s.aos_row_bytes
        ));
    }
    let mut sweeps_json = Vec::new();
    for sw in &soa.sweeps {
        let p = &sw.plan;
        let hot: Vec<String> = p.hot_cols.iter().map(|c| format!("\"{}\"", json_esc(c))).collect();
        let cold: Vec<String> = p.cold_cols.iter().map(|c| format!("\"{}\"", json_esc(c))).collect();
        sweeps_json.push(format!(
            "      {{ \"location\": \"{}\", \"kind\": \"{}\", \"table\": \"{}\", \"parallel\": {}, \"fused_stages\": {}, \"simd_vectorizable\": {}, \"branchless_mask\": {}, \"hot_cols\": [{}], \"cold_cols\": [{}], \"hot_bytes_per_row\": {}, \"aos_row_bytes\": {}, \"bandwidth_saved_pct\": {:.1} }}",
            json_esc(&sw.location),
            json_esc(&sw.kind),
            json_esc(&p.table_struct),
            p.parallel,
            p.fused_count,
            p.simd_vectorizable,
            p.branchless_mask,
            hot.join(", "),
            cold.join(", "),
            p.hot_bytes_per_row,
            p.aos_row_bytes,
            p.bandwidth_saved_pct
        ));
    }

    let mut fn_entries = Vec::new();
    for fr in &report.functions {
        let mut obs = Vec::new();
        for obr in &fr.obligations {
            let (line, col) = idx.line_col(obr.obligation.span.start);
            let (status_s, engine_s) = match &obr.status {
                ProofStatus::Proved { engine } => ("proved", (*engine).to_string()),
                ProofStatus::Disproved { engine, .. } => ("disproved", (*engine).to_string()),
                ProofStatus::Unknown { reason } => ("unknown", reason.clone()),
            };
            obs.push(format!(
                "          {{ \"id\": \"{}\", \"kind\": \"{}\", \"code\": \"{}\", \"line\": {}, \"col\": {}, \"status\": \"{}\", \"engine\": \"{}\", \"description\": \"{}\" }}",
                json_esc(&obr.obligation.id),
                obr.obligation.kind.label(),
                obr.obligation.kind.code(),
                line,
                col,
                status_s,
                json_esc(&engine_s),
                json_esc(&obr.obligation.description)
            ));
        }
        let obs_block = if obs.is_empty() {
            "[]".to_string()
        } else {
            format!("[\n{}\n        ]", obs.join(",\n"))
        };
        fn_entries.push(format!(
            "      {{\n        \"name\": \"{}\",\n        \"verified\": {},\n        \"obligations\": {}\n      }}",
            json_esc(&fr.name),
            fr.verified,
            obs_block
        ));
    }

    let arith_model = if opts.fp_strict {
        "IEEE-754 QF_FP (RNE, finite inputs, overflow-to-Inf and NaN checked via Z3) for eligible f64 obligations; transcendental functions (exp/log/sin/cos/tan/tanh/pow) fall back to Real arithmetic (QF_NIRA) with domain axioms."
    } else {
        "Real-arithmetic model for f64/f32 (rounding, subnormals, and NaN bit-patterns are not bit-blasted unless --fp-strict is enabled); exact integer arithmetic with interval-triggered overflow checks."
    };

    let body = format!(
        r#"  "schema": "kolvyr.proof.cert.v1",
  "kolvyr_version": "0.6.0",
  "status": "certified",
  "source_file": "{file}",
  "source_sha256": "{src_hash}",
  "artifact_c_sha256": "{c_hash}",
  "artifact_cuda_sha256": "{cu_hash}",
  "artifact_binary_sha256": {bin_hash},
  "policy": {{ "strict": {strict}, "fp_strict": {fp_strict}, "require_pure": {req_pure}, "deny_effects": [{denied}] }},
  "z3_available": {z3_ok},
  "elapsed_ms": {elapsed:.3},
  "capabilities": {caps_json},
  "trust_boundary": {{
    "arithmetic_model": "{arith_model}",
    "domain_proofs": "Proves explicit requires/ensures/invariant/forall contracts, division/modulo by zero, Vec/Table indexing bounds, and sqrt (>= 0) / log (> 0) domain obligations, plus domain axioms for abs_f64, exp (> 0; x <= 0 => exp(x) <= 1), sqrt (>= 0), min_f64, max_f64, clamp_f64.",
    "ffi_boundary": "Inner loops of verified functions elide redundant bounds/contract checks; scalar requires preconditions are re-checked at untrusted Python/TS/C FFI entrypoints (raising ValueError / RangeError on violation), while forall table invariants remain caller obligations across raw pointers."
  }},
  "soa_metrics": {{
    "fused_sweep_count": {fused},
    "soa_structs": [
{soa_structs}
    ],
    "sweeps": [
{sweeps}
    ]
  }},
  "verification": {{
    "total": {total},
    "proved": {proved},
    "disproved": {disproved},
    "unknown": {unknown},
    "functions": [
{fns}
    ]
  }}"#,
        file = json_esc(file),
        src_hash = src_hash,
        c_hash = c_hash,
        cu_hash = cu_hash,
        bin_hash = bin_hash_json,
        strict = opts.strict,
        fp_strict = opts.fp_strict,
        req_pure = opts.policy.require_pure,
        denied = denied.join(", "),
        arith_model = arith_model,
        z3_ok = report.z3_available,
        elapsed = report.elapsed_ms,
        caps_json = render_capabilities_json(caps),
        fused = soa.fused_count,
        soa_structs = soa_structs_json.join(",\n"),
        sweeps = sweeps_json.join(",\n"),
        total = report.total,
        proved = report.proved,
        disproved = report.disproved,
        unknown = report.unknown,
        fns = fn_entries.join(",\n")
    );

    let cert_hash = sha256_hex(body.as_bytes());
    format!("{{\n{},\n  \"certificate_sha256\": \"{}\"\n}}\n", body, cert_hash)
}
