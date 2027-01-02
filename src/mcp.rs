//! Zero-dependency MCP (Model Context Protocol) JSON-RPC 2.0 stdio server.
//!
//! Run with: `kolvyr mcp`
//!
//! Exposes 5 tools for Claude Code, Cursor, Windsurf, Codex, and Antigravity:
//!   - `kolvyr_verify`
//!   - `kolvyr_certify`
//!   - `kolvyr_inspect`
//!   - `kolvyr_emit_cuda`
//!   - `kolvyr_build_shared`

use crate::agent_json::{self, json_esc};
use crate::cert;
use crate::codegen;
use crate::cuda_gen;
use crate::ffi_gen;
use crate::loader;
use crate::lock;
use crate::mono;
use crate::sema::{self, CapabilityPolicy};
use crate::soa_opt;
use crate::spec;
use crate::toolchain;
use crate::verify;
use crate::wasm_gen;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

// ---------------------------------------------------------------------------
// Minimal zero-dependency JSON parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub(crate) fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub(crate) fn as_f64(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) => Some(*n),
            _ => None,
        }
    }

    pub(crate) fn as_u64(&self) -> Option<u64> {
        match self {
            JsonVal::Num(n) if *n >= 0.0 => Some(*n as u64),
            _ => None,
        }
    }

    pub(crate) fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }

    pub(crate) fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            JsonVal::Obj(o) => Some(o),
            _ => None,
        }
    }

    pub(crate) fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?.get(key)
    }

    pub(crate) fn to_json_string(&self) -> String {
        match self {
            JsonVal::Null => "null".into(),
            JsonVal::Bool(b) => if *b { "true" } else { "false" }.into(),
            JsonVal::Num(n) => {
                if n.fract() == 0.0 && n.abs() < 9.0e15 {
                    format!("{}", *n as i64)
                } else {
                    format!("{}", n)
                }
            }
            JsonVal::Str(s) => format!("\"{}\"", json_esc(s)),
            JsonVal::Arr(items) => {
                let parts: Vec<String> = items.iter().map(JsonVal::to_json_string).collect();
                format!("[{}]", parts.join(","))
            }
            JsonVal::Obj(map) => {
                let parts: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("\"{}\":{}", json_esc(k), v.to_json_string()))
                    .collect();
                format!("{{{}}}", parts.join(","))
            }
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool(false)),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b'[') => self.parse_arr(),
            Some(b'{') => self.parse_obj(),
            Some(b'-') | Some(b'0'..=b'9') => self.parse_num(),
            Some(c) => Err(format!("unexpected byte '{}' at {}", c as char, self.pos)),
            None => Err("unexpected end of JSON".into()),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at {}", self.pos))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err("unterminated escape".into());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = self
                            .bytes
                            .get(self.pos..self.pos + 4)
                            .ok_or("incomplete \\u escape")?;
                        let s = std::str::from_utf8(hex).map_err(|_| "bad \\u utf8")?;
                        let cp = u32::from_str_radix(s, 16).map_err(|_| "bad \\u hex")?;
                        self.pos += 4;
                        if (0xD800..=0xDBFF).contains(&cp)
                            && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                        {
                            let lo_hex = self
                                .bytes
                                .get(self.pos + 2..self.pos + 6)
                                .ok_or("incomplete surrogate pair")?;
                            let lo_s = std::str::from_utf8(lo_hex).map_err(|_| "bad surrogate utf8")?;
                            let lo = u32::from_str_radix(lo_s, 16).map_err(|_| "bad surrogate hex")?;
                            if (0xDC00..=0xDFFF).contains(&lo) {
                                self.pos += 6;
                                let combined = 0x10000 + (((cp - 0xD800) << 10) | (lo - 0xDC00));
                                if let Some(ch) = char::from_u32(combined) {
                                    out.push(ch);
                                }
                                continue;
                            }
                        }
                        if let Some(ch) = char::from_u32(cp) {
                            out.push(ch);
                        }
                    }
                    other => return Err(format!("invalid escape '\\{}'", other as char)),
                }
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                // Decode multi-byte UTF-8 sequence starting at self.pos - 1
                let start = self.pos - 1;
                let rest = std::str::from_utf8(&self.bytes[start..])
                    .map_err(|e| {
                        let valid = e.valid_up_to();
                        if valid == 0 { "invalid UTF-8 in JSON string" } else { "" }
                    });
                let ch = match rest {
                    Ok(s) => s.chars().next().ok_or("empty utf8")?,
                    Err(msg) => {
                        if !msg.is_empty() {
                            return Err(msg.into());
                        }
                        // Fallback: decode single char up to 4 bytes
                        let end = (start + 4).min(self.bytes.len());
                        let mut found = None;
                        for len in 2..=4 {
                            if start + len <= end {
                                if let Ok(s) = std::str::from_utf8(&self.bytes[start..start + len]) {
                                    found = s.chars().next();
                                    break;
                                }
                            }
                        }
                        found.ok_or("invalid UTF-8 sequence")?
                    }
                };
                self.pos = start + ch.len_utf8();
                out.push(ch);
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e') | Some(b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                self.pos += 1;
            }
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "bad num utf8")?;
        let n = s.parse::<f64>().map_err(|_| format!("invalid number `{}`", s))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err("expected ',' or ']' in array".into()),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':' in object".into());
            }
            self.pos += 1;
            let v = self.parse_val()?;
            map.insert(k, v);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err("expected ',' or '}' in object".into()),
            }
        }
    }
}

pub fn parse_json(s: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser::new(s);
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes at offset {}", p.pos));
    }
    Ok(val)
}

// ---------------------------------------------------------------------------
// Temp file helper with automatic cleanup
// ---------------------------------------------------------------------------

struct TempFile {
    path: PathBuf,
}

impl TempFile {
    fn new(prefix: &str, ext: &str, contents: &str) -> Result<Self, String> {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "kolvyr_mcp_{}_{}_{}.{}",
            prefix,
            std::process::id(),
            id,
            ext
        ));
        fs::write(&path, contents)
            .map_err(|e| format!("failed to write temp file `{}`: {}", path.display(), e))?;
        Ok(Self { path })
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

// ---------------------------------------------------------------------------
// MCP stdio loop & request dispatcher
// ---------------------------------------------------------------------------

pub fn run_mcp_server() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    for line_res in stdin.lock().lines() {
        let line = line_res.map_err(|e| format!("stdin read error: {}", e))?;
        if line.trim().is_empty() {
            continue;
        }
        if let Some(resp) = handle_json_rpc_line(&line) {
            writeln!(out, "{}", resp).map_err(|e| format!("stdout write error: {}", e))?;
            out.flush().map_err(|e| format!("stdout flush error: {}", e))?;
        }
    }
    Ok(())
}

pub fn handle_json_rpc_line(line: &str) -> Option<String> {
    let req = match parse_json(line) {
        Ok(v) => v,
        Err(e) => {
            return Some(rpc_error("null", -32700, &format!("Parse error: {}", e)));
        }
    };

    let method = match req.get("method").and_then(JsonVal::as_str) {
        Some(m) => m,
        None => {
            let id_json = req.get("id").map(JsonVal::to_json_string).unwrap_or_else(|| "null".into());
            return Some(rpc_error(&id_json, -32600, "Invalid Request: missing method"));
        }
    };

    // Notifications (no `id` field) must not produce a response.
    let id_val = match req.get("id") {
        Some(id) => id,
        None => return None,
    };
    let id_json = id_val.to_json_string();
    let params = req.get("params");

    let resp = match method {
        "initialize" => {
            let result = format!(
                "{{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"kolvyr-mcp\",\"version\":\"0.6.0\"}}}}",
            );
            rpc_ok(&id_json, &result)
        }
        "ping" => rpc_ok(&id_json, "{}"),
        "tools/list" => rpc_ok(&id_json, &tools_list_json()),
        "tools/call" => {
            let tool_name = params
                .and_then(|p| p.get("name"))
                .and_then(JsonVal::as_str)
                .unwrap_or("");
            let args = params.and_then(|p| p.get("arguments"));
            let (text, is_error) = dispatch_tool(tool_name, args);
            let result = format!(
                "{{\"content\":[{{\"type\":\"text\",\"text\":\"{}\"}}],\"isError\":{}}}",
                json_esc(&text),
                is_error
            );
            rpc_ok(&id_json, &result)
        }
        other => rpc_error(&id_json, -32601, &format!("Method not found: {}", other)),
    };

    Some(resp)
}

fn rpc_ok(id_json: &str, result_json: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{}}}", id_json, result_json)
}

fn rpc_error(id_json: &str, code: i32, msg: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{},\"error\":{{\"code\":{},\"message\":\"{}\"}}}}",
        id_json,
        code,
        json_esc(msg)
    )
}

fn tools_list_json() -> String {
    r#"{"tools":[
  {
    "name":"kolvyr_verify",
    "description":"Formally verify Kolvyr (.kvr) code with the built-in symbolic prover + Z3 SMT-LIB2 backend (optional IEEE-754 QF_FP via fp_strict) and enforce zero-trust capability sandboxing (--deny-effect / --require-pure). Returns structured JSON with ok, capabilities, counterexamples, and repair_hint strings for self-repair.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code to verify"},
        "strict":{"type":"boolean","description":"Fail on unknown proof obligations (default: true)"},
        "fp_strict":{"type":"boolean","description":"Use Z3 IEEE-754 QF_FP for eligible f64 obligations (default: false)"},
        "require_pure":{"type":"boolean","description":"Reject any function with needs/provide or impure builtins (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names (e.g. [\"Net\", \"FileSystem\"])"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_certify",
    "description":"Verify Kolvyr (.kvr) code and emit a FIPS 180-4 SHA-256 verifiable kolvyr.proof.cert.v1 JSON certificate binding source, C, CUDA, obligations, solver engines, capability surface, SoA metrics, and trust boundaries.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code to certify"},
        "strict":{"type":"boolean","description":"Fail on unknown obligations (default: true)"},
        "fp_strict":{"type":"boolean","description":"Use Z3 IEEE-754 QF_FP for eligible f64 obligations (default: false)"},
        "require_pure":{"type":"boolean","description":"Enforce pure-only code (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_inspect",
    "description":"Inspect Structure-of-Arrays (soa struct) layouts, hot/cold column liveness pruning, DRAM/PCIe bandwidth savings, SIMD eligibility, and adjacent sweep fusion as JSON.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code to inspect"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_emit_cuda",
    "description":"Generate standalone CUDA/cuBLAS (.cu) kernels from Kolvyr (.kvr) code with hot-column-only PCIe transfers and cublasDgemm lowering.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_build_shared",
    "description":"Proof-gate verify and compile Kolvyr (.kvr) code into a native shared library (.dll/.so), C ABI header (.h), zero-dependency Python ctypes wrapper (*_kolvyr.py) with boundary precondition guards, and SHA-256 proof certificate (*.proof.json).",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code with export fn entrypoints"},
        "name":{"type":"string","description":"Output library stem name (default: kolvyr_kernel)"},
        "output_dir":{"type":"string","description":"Directory to write compiled artifacts (default: OS temp subdir)"},
        "strict":{"type":"boolean","description":"Fail on unknown obligations (default: true)"},
        "require_pure":{"type":"boolean","description":"Enforce pure-only code (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_spec",
    "description":"Synthesize missing requires/ensures contracts and loop invariants from Kolvyr (.kvr) code and optional plain-English rules, patch the source, and re-verify before/after.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code"},
        "rules":{"type":"array","items":{"type":"string"},"description":"Plain-English rules (e.g. [\"eps must be positive\", \"result between 0 and 1\", \"no network\"])"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_explain",
    "description":"Generate a 5-line Proof Receipt, Shields.io Markdown PR badge, or JSON summary from Kolvyr (.kvr) source code or an existing kolvyr.proof.cert.v1 JSON certificate.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code"},
        "cert_json":{"type":"string","description":"Existing kolvyr.proof.cert.v1 JSON string"},
        "format":{"type":"string","description":"Output format: receipt | markdown | json (default: receipt)"},
        "strict":{"type":"boolean","description":"Fail on unknown obligations (default: true)"},
        "require_pure":{"type":"boolean","description":"Enforce pure-only code (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names"}
      }
    }
  },
  {
    "name":"kolvyr_build_wasm",
    "description":"Proof-gate verify and compile Kolvyr (.kvr) code directly to a standalone WebAssembly 1.0 binary (.wasm) with zero external Wasm toolchain, plus TypeScript (.ts), ESM JS (.mjs), optional WAT (.wat), and SHA-256 proof certificate (*.proof.json).",
    "inputSchema":{
      "type":"object",
      "properties":{
        "code":{"type":"string","description":"Kolvyr (.kvr) source code with export fn entrypoints"},
        "name":{"type":"string","description":"Output module stem name (default: kolvyr_kernel)"},
        "output_dir":{"type":"string","description":"Directory to write compiled artifacts (default: OS temp subdir)"},
        "emit_ts":{"type":"boolean","description":"Emit .ts and .mjs wrappers (default: true)"},
        "emit_wat":{"type":"boolean","description":"Emit human-readable .wat summary (default: false)"},
        "strict":{"type":"boolean","description":"Fail on unknown obligations (default: true)"},
        "fp_strict":{"type":"boolean","description":"Use Z3 IEEE-754 QF_FP for eligible f64 obligations (default: false)"},
        "require_pure":{"type":"boolean","description":"Enforce pure-only code (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names"}
      },
      "required":["code"]
    }
  },
  {
    "name":"kolvyr_lock",
    "description":"Generate or check an AI regression proof-lock manifest (kolvyr.lock.v1) to block contract weakening, function removal, or capability escalation while allowing safe body refactors.",
    "inputSchema":{
      "type":"object",
      "properties":{
        "action":{"type":"string","description":"generate | check (default: generate)"},
        "files":{"type":"array","items":{"type":"object"},"description":"List of {path, code} entries"},
        "lock_json":{"type":"string","description":"Existing kolvyr.lock.v1 JSON string (required when action=check)"},
        "strict":{"type":"boolean","description":"Fail on unknown obligations (default: true)"},
        "fp_strict":{"type":"boolean","description":"Use Z3 IEEE-754 QF_FP for eligible f64 obligations (default: false)"},
        "require_pure":{"type":"boolean","description":"Enforce pure-only code (default: false)"},
        "deny_effects":{"type":"array","items":{"type":"string"},"description":"Forbidden service names"}
      },
      "required":["files"]
    }
  }
]}"#.replace('\n', "")
}

// ---------------------------------------------------------------------------
// Tool implementations
// ---------------------------------------------------------------------------

fn extract_policy(args: Option<&JsonVal>) -> CapabilityPolicy {
    let mut deny_effects = BTreeSet::new();
    if let Some(arr) = args.and_then(|a| a.get("deny_effects")).and_then(JsonVal::as_arr) {
        for item in arr {
            if let Some(s) = item.as_str() {
                if !s.is_empty() {
                    deny_effects.insert(s.to_string());
                }
            }
        }
    }
    let require_pure = args
        .and_then(|a| a.get("require_pure"))
        .and_then(JsonVal::as_bool)
        .unwrap_or(false);
    CapabilityPolicy { deny_effects, require_pure }
}

fn sanitize_stem(name: &str) -> String {
    let s: String = name
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if s.is_empty() { "kolvyr_kernel".into() } else { s }
}

fn dispatch_tool(name: &str, args: Option<&JsonVal>) -> (String, bool) {
    match name {
        "kolvyr_verify" => tool_verify(args),
        "kolvyr_certify" => tool_certify(args),
        "kolvyr_inspect" => tool_inspect(args),
        "kolvyr_emit_cuda" => tool_emit_cuda(args),
        "kolvyr_build_shared" => tool_build_shared(args),
        "kolvyr_spec" => tool_spec(args),
        "kolvyr_explain" => tool_explain(args),
        "kolvyr_build_wasm" => tool_build_wasm(args),
        "kolvyr_lock" => tool_lock(args),
        other => (
            format!("{{\"ok\":false,\"error\":\"unknown tool `{}`\"}}", json_esc(other)),
            true,
        ),
    }
}

fn tool_verify(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(args);

    let tmp = match TempFile::new("verify", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let file_label = "<mcp_input.kvr>";
    let (mut program, source) = match loader::load_program(&tmp.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_check_json(file_label, &source, false, None, &ds, None),
                true,
            );
        }
    };
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
    let ok = vr.disproved == 0 && (!strict || vr.unknown == 0);
    let json = agent_json::render_verify_json(&vr, &caps, file_label, &source, strict, &[]);
    (json, !ok)
}

fn tool_certify(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(args);

    let tmp = match TempFile::new("certify", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let file_label = "<mcp_input.kvr>";
    let (mut program, source) = match loader::load_program(&tmp.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_check_json(file_label, &source, false, None, &ds, None),
                true,
            );
        }
    };
    let soa_report = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        let json = agent_json::render_verify_json(&vr, &caps, file_label, &source, strict, &[]);
        return (json, true);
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
    let cert_json = cert::build_certificate_json(
        file_label,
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
            binary_sha256: None,
        },
    );
    (cert_json, false)
}

fn tool_inspect(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let tmp = match TempFile::new("inspect", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let (mut program, source) = match loader::load_program(&tmp.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check(&mut program) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_check_json("<mcp_input.kvr>", &source, false, None, &ds, None),
                true,
            );
        }
    };
    let report = soa_opt::optimize_and_plan(&mut program, &env);
    let mut soa_items = Vec::new();
    for s in &report.soa_structs {
        let cols: Vec<String> = s
            .columns
            .iter()
            .map(|(n, t, sz)| format!("{{\"name\":\"{}\",\"type\":\"{}\",\"bytes\":{}}}", json_esc(n), json_esc(t), sz))
            .collect();
        soa_items.push(format!(
            "{{\"name\":\"{}\",\"field_count\":{},\"aos_row_bytes\":{},\"column_alignment\":64,\"columns\":[{}]}}",
            json_esc(&s.name),
            s.field_count,
            s.aos_row_bytes,
            cols.join(",")
        ));
    }
    let mut sweep_items = Vec::new();
    for sw in &report.sweeps {
        let p = &sw.plan;
        let hot: Vec<String> = p.hot_cols.iter().map(|c| format!("\"{}\"", json_esc(c))).collect();
        let cold: Vec<String> = p.cold_cols.iter().map(|c| format!("\"{}\"", json_esc(c))).collect();
        sweep_items.push(format!(
            "{{\"location\":\"{}\",\"kind\":\"{}\",\"table\":\"{}\",\"parallel\":{},\"fused_stages\":{},\"simd_vectorizable\":{},\"branchless_mask\":{},\"hot_cols\":[{}],\"cold_cols\":[{}],\"hot_bytes_per_row\":{},\"aos_row_bytes\":{},\"bandwidth_saved_pct\":{:.1}}}",
            json_esc(&sw.location),
            json_esc(&sw.kind),
            json_esc(&p.table_struct),
            p.parallel,
            p.fused_count,
            p.simd_vectorizable,
            p.branchless_mask,
            hot.join(","),
            cold.join(","),
            p.hot_bytes_per_row,
            p.aos_row_bytes,
            p.bandwidth_saved_pct
        ));
    }
    let out = format!(
        "{{\"ok\":true,\"fused_count\":{},\"soa_structs\":[{}],\"sweeps\":[{}]}}",
        report.fused_count,
        soa_items.join(","),
        sweep_items.join(",")
    );
    (out, false)
}

fn tool_emit_cuda(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let tmp = match TempFile::new("cuda", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let (mut program, source) = match loader::load_program(&tmp.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check(&mut program) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_check_json("<mcp_input.kvr>", &source, false, None, &ds, None),
                true,
            );
        }
    };
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let cuda_code = cuda_gen::emit_cuda(&program, &env);
    (cuda_code, false)
}

fn tool_build_shared(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let stem = sanitize_stem(
        args.and_then(|a| a.get("name"))
            .and_then(JsonVal::as_str)
            .unwrap_or("kolvyr_kernel"),
    );
    let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(args);

    let out_dir: PathBuf = match args.and_then(|a| a.get("output_dir")).and_then(JsonVal::as_str) {
        Some(d) if !d.is_empty() => PathBuf::from(d),
        _ => {
            let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            std::env::temp_dir().join(format!("kolvyr_mcp_build_{}_{}", std::process::id(), id))
        }
    };
    if let Err(e) = fs::create_dir_all(&out_dir) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&format!("failed to create output_dir: {}", e))), true);
    }

    let tmp_kvr = match TempFile::new("build", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let (mut program, source) = match loader::load_program(&tmp_kvr.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_build_json("<mcp_input.kvr>", &source, false, None, None, &ds),
                true,
            );
        }
    };
    let soa_report = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        return (
            agent_json::render_verify_json(&vr, &caps, "<mcp_input.kvr>", &source, strict, &[]),
            true,
        );
    }

    let verified_fns = verify::verified_fn_set(&vr);
    let c_code = codegen::emit_c_with_opts(
        &program,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns: verified_fns.clone(),
            shared_lib: true,
        },
    );
    let tmp_c = match TempFile::new("build", "c", &c_code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };

    let lib_filename = if cfg!(windows) {
        format!("{}.dll", stem)
    } else {
        format!("lib{}.so", stem)
    };
    let lib_path = out_dir.join(&lib_filename);
    let copts = toolchain::CompileOptions { release: true, vec_report: false };
    if let Err(e) = toolchain::compile_shared(&tmp_c.path, &lib_path, &copts) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true);
    }

    let header_path = out_dir.join(format!("{}.h", stem));
    let h_code = ffi_gen::emit_c_header(&program, &env, &stem, true, &caps);
    if let Err(e) = fs::write(&header_path, &h_code) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
    }

    let py_path = out_dir.join(format!("{}_kolvyr.py", stem));
    let py_code = ffi_gen::emit_python_wrapper(&program, &env, &lib_filename, true, &caps);
    if let Err(e) = fs::write(&py_path, &py_code) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
    }

    let bin_sha = fs::read(&lib_path).ok().map(|b| cert::sha256_hex(&b));
    let cuda_code = cuda_gen::emit_cuda(&program, &env);
    let cert_json = cert::build_certificate_json(
        "<mcp_input.kvr>",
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
            binary_sha256: bin_sha,
        },
    );
    let cert_path = out_dir.join(format!("{}.proof.json", stem));
    if let Err(e) = fs::write(&cert_path, &cert_json) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
    }

    let import_snippet = format!(
        "import sys; sys.path.insert(0, r'{}'); import {}_kolvyr as kv",
        out_dir.display(),
        stem
    );
    let out = format!(
        "{{\n  \"ok\": true,\n  \"library\": \"{}\",\n  \"header\": \"{}\",\n  \"python_wrapper\": \"{}\",\n  \"proof_cert\": \"{}\",\n  \"python_import\": \"{}\",\n  \"summary\": {{ \"total\": {}, \"proved\": {}, \"disproved\": {}, \"unknown\": {}, \"pure\": {} }}\n}}",
        json_esc(&lib_path.display().to_string()),
        json_esc(&header_path.display().to_string()),
        json_esc(&py_path.display().to_string()),
        json_esc(&cert_path.display().to_string()),
        json_esc(&import_snippet),
        vr.total,
        vr.proved,
        vr.disproved,
        vr.unknown,
        caps.pure
    );
    let _ = Path::new("");
    (out, false)
}

fn tool_spec(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let rules: Vec<String> = args
        .and_then(|a| a.get("rules"))
        .and_then(JsonVal::as_arr)
        .map(|arr| arr.iter().filter_map(|v| v.as_str().map(String::from)).collect())
        .unwrap_or_default();

    let tmp = match TempFile::new("spec", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let (mut program, source) = match loader::load_program(&tmp.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check(&mut program) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_check_json("<mcp_input.kvr>", &source, false, None, &ds, None),
                true,
            );
        }
    };
    let _ = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let rep = spec::synthesize_spec("<mcp_input.kvr>", &source, &program, &env, &caps, &rules);
    (spec::render_spec_json(&rep), !rep.verified_after_patch)
}

fn tool_explain(args: Option<&JsonVal>) -> (String, bool) {
    let format_mode = args
        .and_then(|a| a.get("format"))
        .and_then(JsonVal::as_str)
        .unwrap_or("receipt");
    let rep = if let Some(cj) = args.and_then(|a| a.get("cert_json")).and_then(JsonVal::as_str) {
        match spec::explain_cert_json(cj) {
            Ok(r) => r,
            Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
        }
    } else if let Some(code) = args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
        let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
        let policy = extract_policy(args);
        let tmp = match TempFile::new("explain", "kvr", code) {
            Ok(t) => t,
            Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
        };
        let (mut program, source) = match loader::load_program(&tmp.path) {
            Ok(x) => x,
            Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
        };
        mono::monomorphize(&mut program);
        let env = match sema::check_with_policy(&mut program, &policy) {
            Ok(e) => e,
            Err(ds) => {
                return (
                    agent_json::render_check_json("<mcp_input.kvr>", &source, false, None, &ds, None),
                    true,
                );
            }
        };
        let soa = soa_opt::optimize_and_plan(&mut program, &env);
        let caps = sema::analyze_capabilities(&program, &env);
        let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
        spec::explain_program("<mcp_input.kvr>", &source, &program, &env, &vr, &caps, &soa, strict, fp_strict, &policy)
    } else {
        return ("{\"ok\":false,\"error\":\"provide either `code` or `cert_json`\"}".into(), true);
    };

    let text = match format_mode {
        "markdown" | "pr-badge" => spec::render_explain_markdown(&rep),
        "json" => spec::render_explain_json(&rep),
        _ => spec::render_explain_receipt(&rep),
    };
    (text, !rep.certified)
}

fn tool_build_wasm(args: Option<&JsonVal>) -> (String, bool) {
    let code = match args.and_then(|a| a.get("code")).and_then(JsonVal::as_str) {
        Some(c) => c,
        None => return ("{\"ok\":false,\"error\":\"missing required argument `code`\"}".into(), true),
    };
    let stem = sanitize_stem(
        args.and_then(|a| a.get("name"))
            .and_then(JsonVal::as_str)
            .unwrap_or("kolvyr_kernel"),
    );
    let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let emit_ts = args.and_then(|a| a.get("emit_ts")).and_then(JsonVal::as_bool).unwrap_or(true);
    let emit_wat = args.and_then(|a| a.get("emit_wat")).and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(args);

    let out_dir: PathBuf = match args.and_then(|a| a.get("output_dir")).and_then(JsonVal::as_str) {
        Some(d) if !d.is_empty() => PathBuf::from(d),
        _ => {
            let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
            std::env::temp_dir().join(format!("kolvyr_mcp_wasm_{}_{}", std::process::id(), id))
        }
    };
    if let Err(e) = fs::create_dir_all(&out_dir) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&format!("failed to create output_dir: {}", e))), true);
    }

    let tmp_kvr = match TempFile::new("wasm", "kvr", code) {
        Ok(t) => t,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let (mut program, source) = match loader::load_program(&tmp_kvr.path) {
        Ok(x) => x,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    mono::monomorphize(&mut program);
    let env = match sema::check_with_policy(&mut program, &policy) {
        Ok(e) => e,
        Err(ds) => {
            return (
                agent_json::render_build_json("<mcp_input.kvr>", &source, false, None, None, &ds),
                true,
            );
        }
    };
    let soa_report = soa_opt::optimize_and_plan(&mut program, &env);
    let caps = sema::analyze_capabilities(&program, &env);
    let vr = verify::verify_program_with_opts(&program, &env, verify::VerifyOptions { strict, fp_strict });
    if vr.disproved > 0 || (strict && vr.unknown > 0) {
        return (
            agent_json::render_verify_json(&vr, &caps, "<mcp_input.kvr>", &source, strict, &[]),
            true,
        );
    }

    let verified_fns = verify::verified_fn_set(&vr);
    let wout = match wasm_gen::emit_wasm_module(&program, &env, true, &verified_fns) {
        Ok(w) => w,
        Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    };
    let wasm_filename = format!("{}.wasm", stem);
    let wasm_path = out_dir.join(&wasm_filename);
    if let Err(e) = fs::write(&wasm_path, &wout.wasm_bytes) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
    }
    let wasm_sha = cert::sha256_hex(&wout.wasm_bytes);

    let mut ts_json = "null".to_string();
    let mut js_json = "null".to_string();
    if emit_ts {
        let tp = out_dir.join(format!("{}.ts", stem));
        let jp = out_dir.join(format!("{}.mjs", stem));
        let ts_code = wasm_gen::emit_ts_wrapper(&program, &env, &wasm_filename, true, &caps, &wasm_sha, true);
        let js_code = wasm_gen::emit_ts_wrapper(&program, &env, &wasm_filename, true, &caps, &wasm_sha, false);
        if let Err(e) = fs::write(&tp, &ts_code) {
            return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
        }
        if let Err(e) = fs::write(&jp, &js_code) {
            return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
        }
        ts_json = format!("\"{}\"", json_esc(&tp.display().to_string()));
        js_json = format!("\"{}\"", json_esc(&jp.display().to_string()));
    }

    let mut wat_json = "null".to_string();
    if emit_wat {
        let wp = out_dir.join(format!("{}.wat", stem));
        if let Err(e) = fs::write(&wp, &wout.wat_text) {
            return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
        }
        wat_json = format!("\"{}\"", json_esc(&wp.display().to_string()));
    }

    let c_code = codegen::emit_c_with_opts(
        &program,
        &env,
        &codegen::CodegenOptions {
            test_mode: false,
            elide_verified: true,
            verified_fns,
            shared_lib: false,
        },
    );
    let cuda_code = cuda_gen::emit_cuda(&program, &env);
    let cert_json = cert::build_certificate_json(
        "<mcp_input.kvr>",
        &source,
        &c_code,
        &cuda_code,
        &program,
        &vr,
        &caps,
        &soa_report,
        &cert::CertOptions { strict, fp_strict, policy, binary_sha256: Some(wasm_sha.clone()) },
    );
    let cert_path = out_dir.join(format!("{}.proof.json", stem));
    if let Err(e) = fs::write(&cert_path, &cert_json) {
        return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e.to_string())), true);
    }

    let out = format!(
        "{{\n  \"ok\": true,\n  \"wasm\": \"{}\",\n  \"wasm_bytes\": {},\n  \"wasm_sha256\": \"{}\",\n  \"ts_wrapper\": {},\n  \"js_wrapper\": {},\n  \"wat\": {},\n  \"proof_cert\": \"{}\",\n  \"exports\": {},\n  \"imports\": {},\n  \"summary\": {{ \"total\": {}, \"proved\": {}, \"disproved\": {}, \"unknown\": {}, \"pure\": {} }}\n}}",
        json_esc(&wasm_path.display().to_string()),
        wout.wasm_bytes.len(),
        wasm_sha,
        ts_json,
        js_json,
        wat_json,
        json_esc(&cert_path.display().to_string()),
        format!("[{}]", wout.exports.iter().map(|s| format!("\"{}\"", json_esc(s))).collect::<Vec<_>>().join(",")),
        format!("[{}]", wout.imports.iter().map(|s| format!("\"{}\"", json_esc(s))).collect::<Vec<_>>().join(",")),
        vr.total,
        vr.proved,
        vr.disproved,
        vr.unknown,
        caps.pure
    );
    (out, false)
}

fn tool_lock(args: Option<&JsonVal>) -> (String, bool) {
    let action = args
        .and_then(|a| a.get("action"))
        .and_then(JsonVal::as_str)
        .unwrap_or("generate");
    let Some(files_arr) = args.and_then(|a| a.get("files")).and_then(JsonVal::as_arr) else {
        return ("{\"ok\":false,\"error\":\"missing required array argument `files`\"}".into(), true);
    };
    let mut entries = Vec::new();
    let mut current_map = BTreeMap::new();
    for item in files_arr {
        let p = item.get("path").and_then(JsonVal::as_str).unwrap_or("kernel.kvr").to_string();
        let c = item.get("code").and_then(JsonVal::as_str).unwrap_or("").to_string();
        current_map.insert(p.clone(), c.clone());
        entries.push((p, c));
    }

    if action == "check" {
        let Some(lj) = args.and_then(|a| a.get("lock_json")).and_then(JsonVal::as_str) else {
            return ("{\"ok\":false,\"error\":\"missing `lock_json` for action=check\"}".into(), true);
        };
        let lf = match lock::parse_lock_json(lj) {
            Ok(x) => x,
            Err(e) => return (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
        };
        let rep = lock::check_against_lock_sources(&lf, &current_map);
        return (lock::render_lock_check_json(&rep), !rep.ok);
    }

    let strict = args.and_then(|a| a.get("strict")).and_then(JsonVal::as_bool).unwrap_or(true);
    let fp_strict = args.and_then(|a| a.get("fp_strict")).and_then(JsonVal::as_bool).unwrap_or(false);
    let policy = extract_policy(args);
    let lp = lock::LockPolicy {
        strict,
        fp_strict,
        require_pure: policy.require_pure,
        deny_effects: policy.deny_effects,
    };
    match lock::generate_lock_from_sources(&entries, &lp) {
        Ok(lf) => (lock::render_lock_json(&lf), false),
        Err(e) => (format!("{{\"ok\":false,\"error\":\"{}\"}}", json_esc(&e)), true),
    }
}
