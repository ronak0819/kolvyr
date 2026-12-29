#![allow(dead_code)]

use std::fmt;

/// Byte-offset span inside a single source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end: end.max(start) }
    }

    pub fn join(self, other: Span) -> Span {
        Span::new(self.start.min(other.start), self.end.max(other.end))
    }
}

/// Maps byte offsets to 1-based `(line, col)` pairs.
#[derive(Debug, Clone)]
pub struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    pub fn new(source: &str) -> Self {
        let mut line_starts = vec![0];
        for (i, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Self { line_starts }
    }

    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        let line_idx = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        (line_idx + 1, offset.saturating_sub(line_start) + 1)
    }

    pub fn line_text<'a>(&self, source: &'a str, line_num: usize) -> &'a str {
        let idx = line_num.saturating_sub(1);
        if idx >= self.line_starts.len() {
            return "";
        }
        let start = self.line_starts[idx];
        let end = if idx + 1 < self.line_starts.len() {
            self.line_starts[idx + 1]
        } else {
            source.len()
        };
        source[start..end].trim_end_matches(|c| c == '\r' || c == '\n')
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    pub note: Option<String>,
    pub secondary: Option<(Span, String)>,
}

impl Diagnostic {
    pub fn error(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Error,
            code,
            message: message.into(),
            span,
            note: None,
            secondary: None,
        }
    }

    pub fn warning(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self {
            severity: Severity::Warning,
            code,
            message: message.into(),
            span,
            note: None,
            secondary: None,
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary = Some((span, label.into()));
        self
    }

    pub fn render(&self, filename: &str, source: &str) -> String {
        let index = LineIndex::new(source);
        let (line, col) = index.line_col(self.span.start);
        let sev = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        let mut out = String::new();
        out.push_str(&format!("{}[{}]: {}\n", sev, self.code, self.message));
        out.push_str(&format!("  --> {}:{}:{}\n", filename, line, col));

        let line_text = index.line_text(source, line);
        let line_w = line.to_string().len().max(2);
        let pad = " ".repeat(line_w);
        out.push_str(&format!("{} |\n", pad));
        out.push_str(&format!("{:>width$} | {}\n", line, line_text, width = line_w));

        let len = if self.span.end > self.span.start {
            let (end_line, end_col) = index.line_col(self.span.end);
            if end_line == line {
                end_col.saturating_sub(col).max(1)
            } else {
                line_text.len().saturating_sub(col.saturating_sub(1)).max(1)
            }
        } else {
            1
        };
        let caret_pad = " ".repeat(col.saturating_sub(1));
        let carets = "^".repeat(len.min(80));
        out.push_str(&format!("{} | {}{}\n", pad, caret_pad, carets));

        if let Some((sec_span, ref label)) = self.secondary {
            let (s_line, s_col) = index.line_col(sec_span.start);
            let s_text = index.line_text(source, s_line);
            out.push_str(&format!("{} | ... {}:{} {}\n", pad, s_line, s_col, label));
            out.push_str(&format!("{:>width$} | {}\n", s_line, s_text, width = line_w));
        }

        if let Some(ref note) = self.note {
            out.push_str(&format!("{} = note: {}\n", pad, note));
        }
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

pub fn render_diagnostics(diags: &[Diagnostic], filename: &str, source: &str) -> String {
    let mut out = String::new();
    for d in diags {
        out.push_str(&d.render(filename, source));
    }
    out
}
