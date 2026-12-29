use crate::span::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Identifiers & literals
    Ident(String),
    Int(i64),
    Float(f64),
    Str(String),
    /// String with `${expr}` interpolation parts: alternating raw text and expression source.
    InterpStr(Vec<StrPart>),
    Char(char),

    // Keywords
    Fn,
    Struct,
    Soa,
    Enum,
    Service,
    Layer,
    Needs,
    Provide,
    Requires,
    Ensures,
    Invariant,
    Pure,
    Forall,
    Old,
    Let,
    Const,
    Mut,
    Move,
    If,
    Else,
    While,
    For,
    In,
    Match,
    Return,
    Break,
    Continue,
    Sweep,
    Parallel,
    Where,
    Reduce,
    Sum,
    Min,
    Max,
    Count,
    Test,
    True,
    False,
    Pub,
    Priv,
    Export,
    Assert,
    As,
    Import,

    // Operators & punctuation
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    Eq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    AndAnd,
    OrOr,
    Bang,
    DotDot,
    DotDotEq,
    Arrow,
    FatArrow,
    Dot,
    Colon,
    Comma,
    Semi,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Pipe,
    Question,
    At,

    Newline,
    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StrPart {
    Literal(String),
    Expr(String, usize), // expression text, byte offset in file
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl TokenKind {
    pub fn is_eof(&self) -> bool {
        matches!(self, TokenKind::Eof)
    }

    pub fn describe(&self) -> String {
        match self {
            TokenKind::Ident(s) => format!("identifier `{}`", s),
            TokenKind::Int(n) => format!("integer `{}`", n),
            TokenKind::Float(f) => format!("float `{}`", f),
            TokenKind::Str(_) | TokenKind::InterpStr(_) => "string literal".to_string(),
            TokenKind::Char(c) => format!("char `{}`", c),
            TokenKind::Newline => "newline".to_string(),
            TokenKind::Eof => "end of file".to_string(),
            other => format!("{:?}", other),
        }
    }
}

pub fn lex(source: &str) -> Result<Vec<Token>, Vec<Diagnostic>> {
    let mut lexer = Lexer::new(source);
    lexer.run();
    if lexer.errors.is_empty() {
        Ok(lexer.tokens)
    } else {
        Err(lexer.errors)
    }
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    errors: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            tokens: Vec::new(),
            errors: Vec::new(),
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_next(&self) -> Option<u8> {
        self.bytes.get(self.pos + 1).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn push(&mut self, kind: TokenKind, start: usize, end: usize) {
        self.tokens.push(Token { kind, span: Span::new(start, end) });
    }

    fn run(&mut self) {
        while let Some(b) = self.peek() {
            match b {
                b' ' | b'\t' | b'\r' => {
                    self.pos += 1;
                }
                b'\n' => {
                    let start = self.pos;
                    self.pos += 1;
                    // Collapse consecutive newlines.
                    if !matches!(self.tokens.last().map(|t| &t.kind), Some(TokenKind::Newline) | None) {
                        self.push(TokenKind::Newline, start, self.pos);
                    }
                }
                b'/' if self.peek_next() == Some(b'/') => {
                    self.pos += 2;
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                b'"' => self.lex_string(),
                b'\'' => self.lex_char(),
                b'0'..=b'9' => self.lex_number(),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident_or_kw(),
                b'+' => self.lex_eq_op(TokenKind::Plus, TokenKind::PlusEq),
                b'-' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'>') {
                        self.pos += 1;
                        self.push(TokenKind::Arrow, start, self.pos);
                    } else if self.peek() == Some(b'=') {
                        self.pos += 1;
                        self.push(TokenKind::MinusEq, start, self.pos);
                    } else {
                        self.push(TokenKind::Minus, start, self.pos);
                    }
                }
                b'*' => self.lex_eq_op(TokenKind::Star, TokenKind::StarEq),
                b'/' => self.lex_eq_op(TokenKind::Slash, TokenKind::SlashEq),
                b'%' => self.single(TokenKind::Percent),
                b'=' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'=') {
                        self.pos += 1;
                        self.push(TokenKind::EqEq, start, self.pos);
                    } else if self.peek() == Some(b'>') {
                        self.pos += 1;
                        self.push(TokenKind::FatArrow, start, self.pos);
                    } else {
                        self.push(TokenKind::Eq, start, self.pos);
                    }
                }
                b'!' => self.lex_eq_op(TokenKind::Bang, TokenKind::BangEq),
                b'<' => self.lex_eq_op(TokenKind::Lt, TokenKind::LtEq),
                b'>' => self.lex_eq_op(TokenKind::Gt, TokenKind::GtEq),
                b'&' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'&') {
                        self.pos += 1;
                        self.push(TokenKind::AndAnd, start, self.pos);
                    } else {
                        self.errors.push(Diagnostic::error(
                            "E0001",
                            "unexpected `&`; did you mean `&&`?",
                            Span::new(start, self.pos),
                        ));
                    }
                }
                b'|' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'|') {
                        self.pos += 1;
                        self.push(TokenKind::OrOr, start, self.pos);
                    } else {
                        self.push(TokenKind::Pipe, start, self.pos);
                    }
                }
                b'.' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'.') {
                        self.pos += 1;
                        if self.peek() == Some(b'=') {
                            self.pos += 1;
                            self.push(TokenKind::DotDotEq, start, self.pos);
                        } else {
                            self.push(TokenKind::DotDot, start, self.pos);
                        }
                    } else {
                        self.push(TokenKind::Dot, start, self.pos);
                    }
                }
                b':' => self.single(TokenKind::Colon),
                b',' => self.single(TokenKind::Comma),
                b';' => self.single(TokenKind::Semi),
                b'(' => self.single(TokenKind::LParen),
                b')' => self.single(TokenKind::RParen),
                b'{' => self.single(TokenKind::LBrace),
                b'}' => self.single(TokenKind::RBrace),
                b'[' => self.single(TokenKind::LBracket),
                b']' => self.single(TokenKind::RBracket),
                b'?' => self.single(TokenKind::Question),
                b'@' => self.single(TokenKind::At),
                _ => {
                    let start = self.pos;
                    self.pos += 1;
                    self.errors.push(Diagnostic::error(
                        "E0002",
                        format!("unexpected character `{}`", b as char),
                        Span::new(start, self.pos),
                    ));
                }
            }
        }
        self.push(TokenKind::Eof, self.pos, self.pos);
    }

    fn single(&mut self, kind: TokenKind) {
        let start = self.pos;
        self.pos += 1;
        self.push(kind, start, self.pos);
    }

    fn lex_eq_op(&mut self, plain: TokenKind, with_eq: TokenKind) {
        let start = self.pos;
        self.pos += 1;
        if self.peek() == Some(b'=') {
            self.pos += 1;
            self.push(with_eq, start, self.pos);
        } else {
            self.push(plain, start, self.pos);
        }
    }

    fn lex_ident_or_kw(&mut self) {
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let text = &self.src[start..self.pos];
        let kind = match text {
            "fn" => TokenKind::Fn,
            "struct" => TokenKind::Struct,
            "soa" => TokenKind::Soa,
            "enum" => TokenKind::Enum,
            "service" => TokenKind::Service,
            "layer" => TokenKind::Layer,
            "needs" => TokenKind::Needs,
            "provide" => TokenKind::Provide,
            "requires" => TokenKind::Requires,
            "ensures" => TokenKind::Ensures,
            "invariant" => TokenKind::Invariant,
            "pure" => TokenKind::Pure,
            "forall" => TokenKind::Forall,
            "old" => TokenKind::Old,
            "let" => TokenKind::Let,
            "const" => TokenKind::Const,
            "mut" => TokenKind::Mut,
            "move" => TokenKind::Move,
            "if" => TokenKind::If,
            "else" => TokenKind::Else,
            "while" => TokenKind::While,
            "for" => TokenKind::For,
            "in" => TokenKind::In,
            "match" => TokenKind::Match,
            "return" => TokenKind::Return,
            "break" => TokenKind::Break,
            "continue" => TokenKind::Continue,
            "sweep" => TokenKind::Sweep,
            "parallel" => TokenKind::Parallel,
            "where" => TokenKind::Where,
            "reduce" => TokenKind::Reduce,
            "sum" => TokenKind::Sum,
            "min" => TokenKind::Min,
            "max" => TokenKind::Max,
            "count" => TokenKind::Count,
            "test" => TokenKind::Test,
            "true" => TokenKind::True,
            "false" => TokenKind::False,
            "pub" => TokenKind::Pub,
            "priv" => TokenKind::Priv,
            "export" => TokenKind::Export,
            "assert" => TokenKind::Assert,
            "as" => TokenKind::As,
            "import" => TokenKind::Import,
            _ => TokenKind::Ident(text.to_string()),
        };
        self.push(kind, start, self.pos);
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        let mut is_float = false;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.peek() == Some(b'.') && self.peek_next().map(|c| c.is_ascii_digit()).unwrap_or(false) {
            is_float = true;
            self.pos += 1;
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() || b == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        if matches!(self.peek(), Some(b'e') | Some(b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+') | Some(b'-')) {
                self.pos += 1;
            }
            while let Some(b) = self.peek() {
                if b.is_ascii_digit() || b == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }

        let num_str: String = self.src[start..self.pos].chars().filter(|&c| c != '_').collect();

        // Allow optional numeric suffix (f64, f32, i64, u64, i32, u32)
        if let Some(b) = self.peek() {
            if b == b'f' || b == b'i' || b == b'u' {
                let s_start = self.pos;
                self.pos += 1;
                while let Some(c) = self.peek() {
                    if c.is_ascii_digit() {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let suffix = &self.src[s_start..self.pos];
                if suffix == "f64" || suffix == "f32" {
                    is_float = true;
                }
            }
        }

        if is_float {
            match num_str.parse::<f64>() {
                Ok(v) => self.push(TokenKind::Float(v), start, self.pos),
                Err(_) => self.errors.push(Diagnostic::error(
                    "E0003",
                    format!("invalid float literal `{}`", num_str),
                    Span::new(start, self.pos),
                )),
            }
        } else {
            match num_str.parse::<i64>() {
                Ok(v) => self.push(TokenKind::Int(v), start, self.pos),
                Err(_) => self.errors.push(Diagnostic::error(
                    "E0004",
                    format!("invalid integer literal `{}`", num_str),
                    Span::new(start, self.pos),
                )),
            }
        }
    }

    fn lex_char(&mut self) {
        let start = self.pos;
        self.pos += 1; // opening '
        let ch = match self.advance() {
            Some(b'\\') => match self.advance() {
                Some(b'n') => '\n',
                Some(b'r') => '\r',
                Some(b't') => '\t',
                Some(b'\\') => '\\',
                Some(b'\'') => '\'',
                Some(b'0') => '\0',
                Some(other) => other as char,
                None => {
                    self.errors.push(Diagnostic::error("E0005", "unterminated char escape", Span::new(start, self.pos)));
                    return;
                }
            },
            Some(b) => b as char,
            None => {
                self.errors.push(Diagnostic::error("E0005", "unterminated char literal", Span::new(start, self.pos)));
                return;
            }
        };
        if self.peek() == Some(b'\'') {
            self.pos += 1;
            self.push(TokenKind::Char(ch), start, self.pos);
        } else {
            self.errors.push(Diagnostic::error("E0005", "unterminated char literal", Span::new(start, self.pos)));
        }
    }

    fn lex_string(&mut self) {
        let start = self.pos;
        self.pos += 1; // opening "
        let mut buf = String::new();
        let mut parts: Vec<StrPart> = Vec::new();
        let mut has_interp = false;

        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                if has_interp {
                    if !buf.is_empty() {
                        parts.push(StrPart::Literal(buf));
                    }
                    self.push(TokenKind::InterpStr(parts), start, self.pos);
                } else {
                    self.push(TokenKind::Str(buf), start, self.pos);
                }
                return;
            } else if b == b'\\' {
                self.pos += 1;
                match self.advance() {
                    Some(b'n') => buf.push('\n'),
                    Some(b'r') => buf.push('\r'),
                    Some(b't') => buf.push('\t'),
                    Some(b'\\') => buf.push('\\'),
                    Some(b'"') => buf.push('"'),
                    Some(b'$') => buf.push('$'),
                    Some(b'0') => buf.push('\0'),
                    Some(other) => {
                        buf.push('\\');
                        buf.push(other as char);
                    }
                    None => break,
                }
            } else if b == b'$' && self.peek_next() == Some(b'{') {
                has_interp = true;
                if !buf.is_empty() {
                    parts.push(StrPart::Literal(std::mem::take(&mut buf)));
                }
                self.pos += 2; // consume ${
                let expr_start = self.pos;
                let mut depth = 1usize;
                while let Some(c) = self.peek() {
                    if c == b'{' {
                        depth += 1;
                        self.pos += 1;
                    } else if c == b'}' {
                        depth -= 1;
                        if depth == 0 {
                            let expr_src = self.src[expr_start..self.pos].to_string();
                            parts.push(StrPart::Expr(expr_src, expr_start));
                            self.pos += 1;
                            break;
                        }
                        self.pos += 1;
                    } else if c == b'"' {
                        // skip nested string inside interpolation
                        self.pos += 1;
                        while let Some(sc) = self.peek() {
                            if sc == b'\\' {
                                self.pos += 2;
                            } else if sc == b'"' {
                                self.pos += 1;
                                break;
                            } else {
                                self.pos += 1;
                            }
                        }
                    } else {
                        self.pos += 1;
                    }
                }
                if depth != 0 {
                    self.errors.push(Diagnostic::error(
                        "E0006",
                        "unterminated `${...}` string interpolation",
                        Span::new(expr_start, self.pos),
                    ));
                    return;
                }
            } else if b == b'\n' {
                self.errors.push(Diagnostic::error(
                    "E0007",
                    "unterminated string literal",
                    Span::new(start, self.pos),
                ));
                return;
            } else {
                // Handle UTF-8 char boundary cleanly
                let ch = self.src[self.pos..].chars().next().unwrap();
                buf.push(ch);
                self.pos += ch.len_utf8();
            }
        }

        self.errors.push(Diagnostic::error(
            "E0007",
            "unterminated string literal",
            Span::new(start, self.pos),
        ));
    }
}
