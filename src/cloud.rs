//! Upgrade 5B: Zero-dependency HTTP/1.1 Cloud Compile & Proof API server + client.
//!
//! Pure std Rust (`std::net::{TcpListener, TcpStream}` + pure-Rust RFC 4648 base64).
//! Supports:
//!   GET  /health
//!   POST /v1/verify
//!   POST /v1/certify
//!   POST /v1/spec
//!   POST /v1/explain
//!   POST /v1/compile/wasm

use crate::agent_json::{self, json_esc};
use crate::cert;
use crate::codegen;
use crate::cuda_gen;
use crate::mcp::{self, JsonVal};
use crate::mono;
use crate::parser;
use crate::sema::{self, CapabilityPolicy};
use crate::soa_opt;
use crate::spec;
use crate::verify::{self, VerifyOptions};
use crate::wasm_gen;

use std::collections::BTreeSet;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Command, Stdio};
use std::time::Duration;
#[cfg(test)]
use std::net::SocketAddr;
#[cfg(test)]
use std::sync::atomic::{AtomicBool, Ordering};
#[cfg(test)]
use std::sync::Arc;
#[cfg(test)]
use std::thread;

const MAX_BODY_BYTES: usize = 2 * 1024 * 1024; // 2 MiB safety cap

// ---------------------------------------------------------------------------
// Pure-Rust RFC 4648 Base64
// ---------------------------------------------------------------------------

const B64_CHARS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

pub(crate) fn base64_encode(data: &[u8]) -> String {
    let mut out = String::with_capacity((data.len() + 2) / 3 * 4);
    let mut i = 0;
    while i < data.len() {
        let b0 = data[i] as u32;
        let b1 = if i + 1 < data.len() { data[i + 1] as u32 } else { 0 };
        let b2 = if i + 2 < data.len() { data[i + 2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64_CHARS[((triple >> 18) & 0x3F) as usize] as char);
        out.push(B64_CHARS[((triple >> 12) & 0x3F) as usize] as char);
        if i + 1 < data.len() {
            out.push(B64_CHARS[((triple >> 6) & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        if i + 2 < data.len() {
            out.push(B64_CHARS[(triple & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        i += 3;
    }
    out
}

fn b64_val(b: u8) -> Option<u32> {
    match b {
        b'A'..=b'Z' => Some((b - b'A') as u32),
        b'a'..=b'z' => Some((b - b'a' + 26) as u32),
        b'0'..=b'9' => Some((b - b'0' + 52) as u32),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

pub(crate) fn base64_decode(s: &str) -> Result<Vec<u8>, String> {
    let bytes: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    if bytes.len() % 4 != 0 {
        return Err("invalid base64 length".into());
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    let mut i = 0;
    while i < bytes.len() {
        let c0 = b64_val(bytes[i]).ok_or("invalid base64 char")?;
        let c1 = b64_val(bytes[i + 1]).ok_or("invalid base64 char")?;
        let p2 = bytes[i + 2] == b'=';
        let p3 = bytes[i + 3] == b'=';
        let c2 = if p2 { 0 } else { b64_val(bytes[i + 2]).ok_or("invalid base64 char")? };
        let c3 = if p3 { 0 } else { b64_val(bytes[i + 3]).ok_or("invalid base64 char")? };
        let triple = (c0 << 18) | (c1 << 12) | (c2 << 6) | c3;
        out.push(((triple >> 16) & 0xFF) as u8);
        if !p2 {
            out.push(((triple >> 8) & 0xFF) as u8);
        }
        if !p3 {
            out.push((triple & 0xFF) as u8);
        }
        i += 4;
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// HTTP/1.1 Server
// ---------------------------------------------------------------------------

pub fn run_serve(host: &str, port: u16) -> Result<(), String> {
    let addr = format!("{}:{}", host, port);
    let listener = TcpListener::bind(&addr)
        .map_err(|e| format!("failed to bind cloud server on `{}`: {}", addr, e))?;
    let local = listener.local_addr().map_err(|e| e.to_string())?;
    println!("Kolvyr Cloud Compile & Proof API v0.6.0 listening on http://{}", local);
    println!("Endpoints: GET /health | POST /v1/verify | POST /v1/certify | POST /v1/spec | POST /v1/explain | POST /v1/compile/wasm");
    for stream in listener.incoming() {
        if let Ok(st) = stream {
            let _ = handle_connection(st);
        }
    }
    Ok(())
}

/// Spawns a non-blocking HTTP server thread suitable for automated tests.
#[cfg(test)]
pub fn spawn_server(addr: &str) -> Result<(SocketAddr, Arc<AtomicBool>), String> {
    let listener = TcpListener::bind(addr)
        .map_err(|e| format!("failed to bind `{}`: {}", addr, e))?;
    let local = listener.local_addr().map_err(|e| e.to_string())?;
    listener
        .set_nonblocking(true)
        .map_err(|e| format!("set_nonblocking failed: {}", e))?;
    let stop = Arc::new(AtomicBool::new(false));
    let stop_cl = stop.clone();
    thread::spawn(move || {
        while !stop_cl.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = handle_connection(stream);
                }
                Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });
    Ok((local, stop))
}

fn read_http_request(stream: &mut TcpStream) -> Result<(String, String, String), String> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let header_end = loop {
        let n = stream.read(&mut chunk).map_err(|e| format!("read error: {}", e))?;
        if n == 0 {
            return Err("empty HTTP request".into());
        }
        buf.extend_from_slice(&chunk[..n]);
        if buf.len() > MAX_BODY_BYTES + 65536 {
            return Err("request too large".into());
        }
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos;
        }
    };

    let header_str = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = header_str.lines();
    let req_line = lines.next().ok_or("missing request line")?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next().ok_or("missing method")?.to_string();
    let path = parts.next().ok_or("missing path")?.to_string();

    let mut content_len = 0usize;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse::<usize>().unwrap_or(0);
            }
        }
    }
    if content_len > MAX_BODY_BYTES {
        return Err("request body exceeds 2 MiB limit".into());
    }

    let mut body = buf[header_end + 4..].to_vec();
    while body.len() < content_len {
        let n = stream.read(&mut chunk).map_err(|e| format!("body read error: {}", e))?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&chunk[..n]);
    }
    body.truncate(content_len);
    let body_str = String::from_utf8_lossy(&body).to_string();
    Ok((method, path, body_str))
}

fn write_http_response(stream: &mut TcpStream, status: u16, reason: &str, content_type: &str, body: &str) {
    let header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        status,
        reason,
        content_type,
        body.len()
    );
    let _ = stream.write_all(header.as_bytes());
    let _ = stream.write_all(body.as_bytes());
    let _ = stream.flush();
}

fn handle_connection(mut stream: TcpStream) -> Result<(), String> {
    let (method, path, body) = match read_http_request(&mut stream) {
        Ok(x) => x,
        Err(e) => {
            write_http_response(
                &mut stream,
                400,
                "Bad Request",
                "application/json",
                &format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e)),
            );
            return Err(e);
        }
    };

    if method == "OPTIONS" {
        write_http_response(&mut stream, 204, "No Content", "text/plain", "");
        return Ok(());
    }

    let route = path.split('?').next().unwrap_or(&path);
    let (status, reason, resp_body) = match (method.as_str(), route) {
        ("GET", "/health") => (
            200,
            "OK",
            format!(
                "{{\"ok\":true,\"service\":\"kolvyr-cloud\",\"version\":\"0.6.0\",\"z3_available\":{}}}\n",
                crate::smt::z3_available()
            ),
        ),
        ("POST", "/v1/verify") => handle_verify(&body),
        ("POST", "/v1/certify") => handle_certify(&body),
        ("POST", "/v1/spec") => handle_spec(&body),
        ("POST", "/v1/explain") => handle_explain(&body),
        ("POST", "/v1/compile/wasm") => handle_compile_wasm(&body),
        _ => (
            404,
            "Not Found",
            "{\"ok\":false,\"error\":\"endpoint not found\"}\n".to_string(),
        ),
    };

    write_http_response(&mut stream, status, reason, "application/json", &resp_body);
    Ok(())
}

fn extract_policy(v: &JsonVal) -> CapabilityPolicy {
    let mut deny_effects = BTreeSet::new();
    if let Some(arr) = v.get("deny_effects").and_then(JsonVal::as_arr) {
        for item in arr {
            if let Some(s) = item.as_str() {
                if !s.is_empty() {
                    deny_effects.insert(s.to_string());
                }
            }
        }
    }
    let require_pure = v.get("require_pure").and_then(JsonVal::as_bool).unwrap_or(false);
    CapabilityPolicy { deny_effects, require_pure }
}

fn handle_verify(body: &str) -> (u16, &'static str, String) {
    let v = match mcp::parse_json(body) {
        Ok(x) => x,
        Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let Some(code) = v.get("code").and_then(JsonVal::as_str) else {
        return (400, "Bad Request", "{\"ok\":false,\"error\":\"missing `code`\"}\n".into());
    };
    let strict = v.get("strict").and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = v.get("fp_strict").and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(&v);

    let mut prog = match parser::parse(code) {
        Ok(p) => p,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    mono::monomorphize(&mut prog);
    let env = match sema::check_with_policy(&mut prog, &policy) {
        Ok(e) => e,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program_with_opts(&prog, &env, VerifyOptions { strict, fp_strict });
    let ok = vr.disproved == 0 && (!strict || vr.unknown == 0);
    let json = agent_json::render_verify_json(&vr, &caps, "<cloud.kvr>", code, strict, &[]);
    (if ok { 200 } else { 422 }, if ok { "OK" } else { "Unprocessable Entity" }, json)
}

fn handle_certify(body: &str) -> (u16, &'static str, String) {
    let v = match mcp::parse_json(body) {
        Ok(x) => x,
        Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let Some(code) = v.get("code").and_then(JsonVal::as_str) else {
        return (400, "Bad Request", "{\"ok\":false,\"error\":\"missing `code`\"}\n".into());
    };
    let strict = v.get("strict").and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = v.get("fp_strict").and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(&v);

    let mut prog = match parser::parse(code) {
        Ok(p) => p,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    mono::monomorphize(&mut prog);
    let env = match sema::check_with_policy(&mut prog, &policy) {
        Ok(e) => e,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    let soa = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program_with_opts(&prog, &env, VerifyOptions { strict, fp_strict });
    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        return (
            422,
            "Unprocessable Entity",
            agent_json::render_verify_json(&vr, &caps, "<cloud.kvr>", code, strict, &[]),
        );
    }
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
    let cj = cert::build_certificate_json(
        "<cloud.kvr>",
        code,
        &c_code,
        &cu_code,
        &prog,
        &vr,
        &caps,
        &soa,
        &cert::CertOptions { strict, fp_strict, policy, binary_sha256: None },
    );
    (200, "OK", cj)
}

fn handle_spec(body: &str) -> (u16, &'static str, String) {
    let v = match mcp::parse_json(body) {
        Ok(x) => x,
        Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let Some(code) = v.get("code").and_then(JsonVal::as_str) else {
        return (400, "Bad Request", "{\"ok\":false,\"error\":\"missing `code`\"}\n".into());
    };
    let rules: Vec<String> = v
        .get("rules")
        .and_then(JsonVal::as_arr)
        .map(|arr| arr.iter().filter_map(|x| x.as_str().map(String::from)).collect())
        .unwrap_or_default();
    let mut prog = match parser::parse(code) {
        Ok(p) => p,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    mono::monomorphize(&mut prog);
    let env = match sema::check(&mut prog) {
        Ok(e) => e,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    let _ = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let rep = spec::synthesize_spec("<cloud.kvr>", code, &prog, &env, &caps, &rules);
    (200, "OK", spec::render_spec_json(&rep))
}

fn handle_explain(body: &str) -> (u16, &'static str, String) {
    let v = match mcp::parse_json(body) {
        Ok(x) => x,
        Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let rep = if let Some(cj) = v.get("cert_json").and_then(JsonVal::as_str) {
        match spec::explain_cert_json(cj) {
            Ok(r) => r,
            Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
        }
    } else if let Some(code) = v.get("code").and_then(JsonVal::as_str) {
        let strict = v.get("strict").and_then(JsonVal::as_bool).unwrap_or(true);
        let fp_strict = v.get("fp_strict").and_then(JsonVal::as_bool).unwrap_or(false);
        let policy = extract_policy(&v);
        let mut prog = match parser::parse(code) {
            Ok(p) => p,
            Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
        };
        mono::monomorphize(&mut prog);
        let env = match sema::check_with_policy(&mut prog, &policy) {
            Ok(e) => e,
            Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
        };
        let soa = soa_opt::optimize_and_plan(&mut prog, &env);
        let caps = sema::analyze_capabilities(&prog, &env);
        let vr = verify::verify_program_with_opts(&prog, &env, VerifyOptions { strict, fp_strict });
        spec::explain_program("<cloud.kvr>", code, &prog, &env, &vr, &caps, &soa, strict, fp_strict, &policy)
    } else {
        return (400, "Bad Request", "{\"ok\":false,\"error\":\"provide `code` or `cert_json`\"}\n".into());
    };
    (200, "OK", spec::render_explain_json(&rep))
}

fn handle_compile_wasm(body: &str) -> (u16, &'static str, String) {
    let v = match mcp::parse_json(body) {
        Ok(x) => x,
        Err(e) => return (400, "Bad Request", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let Some(code) = v.get("code").and_then(JsonVal::as_str) else {
        return (400, "Bad Request", "{\"ok\":false,\"error\":\"missing `code`\"}\n".into());
    };
    let stem: String = v
        .get("name")
        .and_then(JsonVal::as_str)
        .unwrap_or("kernel")
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    let stem = if stem.is_empty() { "kernel".to_string() } else { stem };
    let strict = v.get("strict").and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = v.get("fp_strict").and_then(JsonVal::as_bool).unwrap_or(false);
    let emit_ts = v.get("emit_ts").and_then(JsonVal::as_bool).unwrap_or(true);
    let emit_wat = v.get("emit_wat").and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(&v);

    let mut prog = match parser::parse(code) {
        Ok(p) => p,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    mono::monomorphize(&mut prog);
    let env = match sema::check_with_policy(&mut prog, &policy) {
        Ok(e) => e,
        Err(ds) => return (422, "Unprocessable Entity", agent_json::render_check_json("<cloud.kvr>", code, false, None, &ds, None)),
    };
    let soa = soa_opt::optimize_and_plan(&mut prog, &env);
    let caps = sema::analyze_capabilities(&prog, &env);
    let vr = verify::verify_program_with_opts(&prog, &env, VerifyOptions { strict, fp_strict });
    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        return (
            422,
            "Unprocessable Entity",
            agent_json::render_verify_json(&vr, &caps, "<cloud.kvr>", code, strict, &[]),
        );
    }

    let verified_fns = verify::verified_fn_set(&vr);
    let wout = match wasm_gen::emit_wasm_module(&prog, &env, true, &verified_fns) {
        Ok(w) => w,
        Err(e) => return (422, "Unprocessable Entity", format!("{{\"ok\":false,\"error\":\"{}\"}}\n", json_esc(&e))),
    };
    let wasm_sha = cert::sha256_hex(&wout.wasm_bytes);
    let wasm_b64 = base64_encode(&wout.wasm_bytes);
    let wasm_filename = format!("{}.wasm", stem);
    let ts_json = if emit_ts {
        format!("\"{}\"", json_esc(&wasm_gen::emit_ts_wrapper(&prog, &env, &wasm_filename, true, &caps, &wasm_sha, true)))
    } else {
        "null".into()
    };
    let js_json = if emit_ts {
        format!("\"{}\"", json_esc(&wasm_gen::emit_ts_wrapper(&prog, &env, &wasm_filename, true, &caps, &wasm_sha, false)))
    } else {
        "null".into()
    };
    let wat_json = if emit_wat {
        format!("\"{}\"", json_esc(&wout.wat_text))
    } else {
        "null".into()
    };

    let c_code = codegen::emit_c_with_opts(
        &prog,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns,
            shared_lib: false,
        },
    );
    let cu_code = cuda_gen::emit_cuda(&prog, &env);
    let cert_json = cert::build_certificate_json(
        "<cloud.kvr>",
        code,
        &c_code,
        &cu_code,
        &prog,
        &vr,
        &caps,
        &soa,
        &cert::CertOptions { strict, fp_strict, policy: policy.clone(), binary_sha256: Some(wasm_sha.clone()) },
    );
    let exp = spec::explain_program("<cloud.kvr>", code, &prog, &env, &vr, &caps, &soa, strict, fp_strict, &policy);
    let receipt_arr: Vec<String> = exp.receipt_lines.iter().map(|l| format!("\"{}\"", json_esc(l))).collect();
    let badge_md = spec::render_explain_markdown(&exp);

    let resp = format!(
        "{{\n  \"ok\": true,\n  \"name\": \"{}\",\n  \"wasm_base64\": \"{}\",\n  \"wasm_bytes\": {},\n  \"wasm_sha256\": \"{}\",\n  \"ts_wrapper\": {},\n  \"js_wrapper\": {},\n  \"wat\": {},\n  \"proof_cert\": {},\n  \"receipt_lines\": [{}],\n  \"pr_badge\": \"{}\"\n}}\n",
        json_esc(&stem),
        wasm_b64,
        wout.wasm_bytes.len(),
        wasm_sha,
        ts_json,
        js_json,
        wat_json,
        cert_json.trim_end(),
        receipt_arr.join(","),
        json_esc(&badge_md)
    );
    (200, "OK", resp)
}

// ---------------------------------------------------------------------------
// HTTP/1.1 Client (`--cloud <url>`)
// ---------------------------------------------------------------------------

pub fn cloud_post_json(base_url: &str, path: &str, body_json: &str) -> Result<(u16, String), String> {
    let trimmed = base_url.trim_end_matches('/');
    let full_url = format!("{}{}", trimmed, path);

    if let Some(rest) = full_url.strip_prefix("http://") {
        let (host_port, req_path) = match rest.find('/') {
            Some(i) => (&rest[..i], &rest[i..]),
            None => (rest, "/"),
        };
        let mut stream = TcpStream::connect(if host_port.contains(':') {
            host_port.to_string()
        } else {
            format!("{}:80", host_port)
        })
        .map_err(|e| format!("failed to connect to `{}`: {}", host_port, e))?;
        let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
        let req = format!(
            "POST {} HTTP/1.1\r\nHost: {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            req_path,
            host_port,
            body_json.len(),
            body_json
        );
        stream
            .write_all(req.as_bytes())
            .map_err(|e| format!("HTTP write failed: {}", e))?;
        let mut raw = Vec::new();
        stream
            .read_to_end(&mut raw)
            .map_err(|e| format!("HTTP read failed: {}", e))?;
        let resp = String::from_utf8_lossy(&raw).to_string();
        let (hdr, body) = resp
            .split_once("\r\n\r\n")
            .ok_or("malformed HTTP response from cloud server")?;
        let status_code = hdr
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|s| s.parse::<u16>().ok())
            .unwrap_or(500);
        return Ok((status_code, body.to_string()));
    }

    if full_url.starts_with("https://") {
        let mut child = Command::new("curl")
            .args([
                "-sS",
                "-w",
                "\n%{http_code}",
                "-X",
                "POST",
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
                &full_url,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("failed to spawn `curl` for HTTPS cloud request: {}", e))?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(body_json.as_bytes());
        }
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        if !out.status.success() {
            return Err(format!("HTTPS cloud request failed: {}", String::from_utf8_lossy(&out.stderr)));
        }
        let (body, code_s) = stdout.rsplit_once('\n').unwrap_or((&stdout, "200"));
        let status = code_s.trim().parse::<u16>().unwrap_or(200);
        return Ok((status, body.to_string()));
    }

    Err(format!("unsupported cloud URL scheme: `{}` (expected http:// or https://)", base_url))
}
