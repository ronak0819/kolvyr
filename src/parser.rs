use crate::ast::*;
use crate::lexer::{lex, StrPart, Token, TokenKind};
use crate::span::{Diagnostic, Span};

pub fn parse(source: &str) -> Result<Program, Vec<Diagnostic>> {
    let tokens = lex(source)?;
    let mut parser = Parser::new(tokens);
    let program = parser.parse_program();
    if parser.errors.is_empty() {
        Ok(program)
    } else {
        Err(parser.errors)
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    errors: Vec<Diagnostic>,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0, errors: Vec::new() }
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens.get(self.pos + offset).unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline) {
            self.advance();
        }
    }

    fn skip_stmt_sep(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semi) {
            self.advance();
        }
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if std::mem::discriminant(&self.peek().kind) == std::mem::discriminant(expected) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: TokenKind, label: &str) -> Option<Token> {
        if std::mem::discriminant(&self.peek().kind) == std::mem::discriminant(&expected) {
            Some(self.advance())
        } else {
            let tok = self.peek().clone();
            self.errors.push(Diagnostic::error(
                "E0101",
                format!("expected {}, found {}", label, tok.kind.describe()),
                tok.span,
            ));
            None
        }
    }

    fn expect_ident(&mut self, label: &str) -> Option<(String, Span)> {
        match self.peek().kind.clone() {
            TokenKind::Ident(s) => {
                let sp = self.advance().span;
                Some((s, sp))
            }
            // Allow contextual names like `sum`, `min`, `max`, `count` as identifiers in field/var/method slots
            TokenKind::Sum => Some(("sum".into(), self.advance().span)),
            TokenKind::Min => Some(("min".into(), self.advance().span)),
            TokenKind::Max => Some(("max".into(), self.advance().span)),
            TokenKind::Count => Some(("count".into(), self.advance().span)),
            TokenKind::As => Some(("as".into(), self.advance().span)),
            TokenKind::Old => Some(("old".into(), self.advance().span)),
            _ => {
                let tok = self.peek().clone();
                self.errors.push(Diagnostic::error(
                    "E0102",
                    format!("expected {}, found {}", label, tok.kind.describe()),
                    tok.span,
                ));
                None
            }
        }
    }

    fn sync_top_level(&mut self) {
        while !self.peek().kind.is_eof() {
            if matches!(
                self.peek().kind,
                TokenKind::Pub
                    | TokenKind::Priv
                    | TokenKind::Export
                    | TokenKind::Pure
                    | TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Soa
                    | TokenKind::Enum
                    | TokenKind::Service
                    | TokenKind::Layer
                    | TokenKind::Const
                    | TokenKind::Test
                    | TokenKind::Import
            ) {
                break;
            }
            self.advance();
        }
    }

    fn parse_program(&mut self) -> Program {
        let mut items = Vec::new();
        self.skip_stmt_sep();
        while !self.peek().kind.is_eof() {
            match self.parse_item() {
                Some(item) => items.push(item),
                None => self.sync_top_level(),
            }
            self.skip_stmt_sep();
        }
        Program { items }
    }

    fn parse_item(&mut self) -> Option<Item> {
        let mut is_pub = false;
        let mut is_export = false;
        let mut is_pure = false;
        loop {
            if self.eat(&TokenKind::Pub) {
                is_pub = true;
            } else if self.eat(&TokenKind::Priv) {
                is_pub = false;
            } else if self.eat(&TokenKind::Export) {
                is_export = true;
            } else if self.eat(&TokenKind::Pure) {
                is_pure = true;
            } else {
                break;
            }
        }
        match self.peek().kind.clone() {
            TokenKind::Import => {
                let start = self.advance().span;
                let path = match self.peek().kind.clone() {
                    TokenKind::Str(s) => {
                        self.advance();
                        s
                    }
                    _ => {
                        let tok = self.peek().clone();
                        self.errors.push(Diagnostic::error("E0107", "expected module path string after `import`", tok.span));
                        return None;
                    }
                };
                let alias = if self.eat(&TokenKind::As) {
                    Some(self.expect_ident("module alias")?.0)
                } else {
                    None
                };
                let end = self.peek().span;
                Some(Item::Import { path, alias, span: start.join(end) })
            }
            TokenKind::Soa => {
                let start = self.advance().span;
                self.expect(TokenKind::Struct, "`struct` after `soa`")?;
                Some(Item::Struct(self.parse_struct_body(is_pub, true, start)?))
            }
            TokenKind::Struct => {
                let start = self.advance().span;
                Some(Item::Struct(self.parse_struct_body(is_pub, false, start)?))
            }
            TokenKind::Enum => Some(Item::Enum(self.parse_enum(is_pub)?)),
            TokenKind::Service => Some(Item::Service(self.parse_service(is_pub)?)),
            TokenKind::Layer => Some(Item::Layer(self.parse_layer(is_pub)?)),
            TokenKind::Fn => Some(Item::Fn(self.parse_fn(is_pub, is_pure, is_export)?)),
            TokenKind::Const => Some(Item::Const(self.parse_const(is_pub)?)),
            TokenKind::Test => Some(Item::Test(self.parse_test()?)),
            _ => {
                let tok = self.peek().clone();
                self.errors.push(Diagnostic::error(
                    "E0100",
                    format!("unexpected top-level token {}", tok.kind.describe()),
                    tok.span,
                ));
                None
            }
        }
    }

    fn parse_struct_body(&mut self, is_pub: bool, is_soa: bool, start: Span) -> Option<StructDef> {
        let (name, _) = self.expect_ident("struct name")?;
        let type_params = self.parse_type_params();
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let f_start = self.peek().span;
            let f_pub = if self.eat(&TokenKind::Pub) {
                true
            } else {
                self.eat(&TokenKind::Priv);
                is_pub
            };
            let (fname, _) = self.expect_ident("field name")?;
            self.expect(TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            let end = self.peek().span;
            fields.push(FieldDef { is_pub: f_pub, name: fname, ty, span: f_start.join(end) });
            self.eat(&TokenKind::Comma);
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(StructDef { is_pub, is_soa, name, type_params, fields, span: start.join(end) })
    }

    fn parse_type_params(&mut self) -> Vec<String> {
        let mut params = Vec::new();
        if self.eat(&TokenKind::Lt) {
            while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
                if let Some((tp, _)) = self.expect_ident("type parameter") {
                    params.push(tp);
                } else {
                    break;
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Gt, "`>`");
        }
        params
    }

    fn parse_enum(&mut self, is_pub: bool) -> Option<EnumDef> {
        let start = self.advance().span;
        let (name, _) = self.expect_ident("enum name")?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut variants = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let (vname, vspan) = self.expect_ident("variant name")?;
            let payload = if self.eat(&TokenKind::LParen) {
                let t = self.parse_type()?;
                self.expect(TokenKind::RParen, "`)`")?;
                Some(t)
            } else {
                None
            };
            variants.push(VariantDef { name: vname, payload, span: vspan });
            self.eat(&TokenKind::Comma);
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(EnumDef { is_pub, name, variants, span: start.join(end) })
    }

    fn parse_service(&mut self, is_pub: bool) -> Option<ServiceDef> {
        let start = self.advance().span;
        let (name, _) = self.expect_ident("service name")?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut methods = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let mstart = self.expect(TokenKind::Fn, "`fn`")?.span;
            let (mname, _) = self.expect_ident("method name")?;
            let params = self.parse_params()?;
            let ret = if self.eat(&TokenKind::Arrow) {
                self.parse_type()?
            } else {
                TypeExpr::Void
            };
            let mend = self.peek().span;
            methods.push(ServiceMethodSig { name: mname, params, ret, span: mstart.join(mend) });
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(ServiceDef { is_pub, name, methods, span: start.join(end) })
    }

    fn parse_layer(&mut self, is_pub: bool) -> Option<LayerDef> {
        let start = self.advance().span;
        let (base_name, _) = self.expect_ident("layer name")?;
        let name = if self.eat(&TokenKind::Dot) {
            let (sub, _) = self.expect_ident("layer variant name")?;
            format!("{}_{}", base_name, sub)
        } else {
            base_name
        };
        self.expect(TokenKind::Colon, "`:`")?;
        let (service, _) = self.expect_ident("service name")?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut methods = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let m_pub = self.eat(&TokenKind::Pub);
            if !m_pub {
                self.eat(&TokenKind::Priv);
            }
            let m_pure = self.eat(&TokenKind::Pure);
            methods.push(self.parse_fn(m_pub, m_pure, false)?);
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(LayerDef { is_pub, name, service, methods, span: start.join(end) })
    }

    fn parse_fn(&mut self, is_pub: bool, mut is_pure: bool, is_export: bool) -> Option<FnDef> {
        let start = self.expect(TokenKind::Fn, "`fn`")?.span;
        let (first, _) = self.expect_ident("function name")?;
        let (receiver, name) = if self.eat(&TokenKind::Dot) {
            let (m, _) = self.expect_ident("method name")?;
            (Some(first), m)
        } else {
            (None, first)
        };
        let type_params = self.parse_type_params();
        let params = self.parse_params()?;
        let ret = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::Void
        };
        self.skip_newlines();
        let mut needs = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            if self.eat(&TokenKind::Pure) {
                is_pure = true;
                self.skip_newlines();
            } else if self.eat(&TokenKind::Needs) {
                self.expect(TokenKind::LBrace, "`{`")?;
                self.skip_newlines();
                while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                    let (svc, _) = self.expect_ident("service name")?;
                    needs.push(svc);
                    self.eat(&TokenKind::Comma);
                    self.skip_newlines();
                }
                self.expect(TokenKind::RBrace, "`}`")?;
                self.skip_newlines();
            } else if self.eat(&TokenKind::Requires) {
                self.expect(TokenKind::LBrace, "`{`")?;
                self.skip_newlines();
                let cond = self.parse_expr()?;
                self.skip_newlines();
                self.expect(TokenKind::RBrace, "`}`")?;
                requires.push(cond);
                self.skip_newlines();
            } else if self.eat(&TokenKind::Ensures) {
                self.expect(TokenKind::LBrace, "`{`")?;
                self.skip_newlines();
                let (binder, cond) = if matches!(&self.peek().kind, TokenKind::Ident(_))
                    && matches!(self.peek_at(1).kind, TokenKind::FatArrow)
                {
                    let (b, _) = self.expect_ident("ensures result binder")?;
                    self.expect(TokenKind::FatArrow, "`=>`")?;
                    self.skip_newlines();
                    (b, self.parse_expr()?)
                } else {
                    ("_".to_string(), self.parse_expr()?)
                };
                self.skip_newlines();
                self.expect(TokenKind::RBrace, "`}`")?;
                ensures.push((binder, cond));
                self.skip_newlines();
            } else {
                break;
            }
        }
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(FnDef {
            is_pub,
            is_pure,
            is_export,
            receiver,
            name,
            type_params,
            params,
            ret,
            needs,
            requires,
            ensures,
            body,
            span: start.join(end),
        })
    }

    fn parse_params(&mut self) -> Option<Vec<Param>> {
        self.expect(TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
            let pstart = self.peek().span;
            let mode = if self.eat(&TokenKind::Mut) {
                ParamMode::Mut
            } else if self.eat(&TokenKind::Move) {
                ParamMode::Move
            } else {
                ParamMode::Borrow
            };
            let (name, _) = self.expect_ident("parameter name")?;
            self.expect(TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            let pend = self.peek().span;
            params.push(Param { mode, name, ty, span: pstart.join(pend) });
            if !self.eat(&TokenKind::Comma) {
                self.skip_newlines();
                break;
            }
            self.skip_newlines();
        }
        self.expect(TokenKind::RParen, "`)`")?;
        Some(params)
    }

    fn parse_const(&mut self, is_pub: bool) -> Option<ConstDef> {
        let start = self.advance().span;
        let (name, _) = self.expect_ident("const name")?;
        self.expect(TokenKind::Colon, "`:`")?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        let end = value.span;
        Some(ConstDef { is_pub, name, ty, value, span: start.join(end) })
    }

    fn parse_test(&mut self) -> Option<TestDef> {
        let start = self.advance().span;
        let name = match self.peek().kind.clone() {
            TokenKind::Str(s) => {
                self.advance();
                s
            }
            _ => {
                let tok = self.peek().clone();
                self.errors.push(Diagnostic::error("E0103", "expected test name string", tok.span));
                return None;
            }
        };
        self.skip_newlines();
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(TestDef { name, body, span: start.join(end) })
    }

    fn parse_type(&mut self) -> Option<TypeExpr> {
        if self.eat(&TokenKind::Fn) {
            self.expect(TokenKind::LParen, "`(`")?;
            let mut param_tys = Vec::new();
            while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                param_tys.push(self.parse_type()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen, "`)`")?;
            let ret = if self.eat(&TokenKind::Arrow) {
                self.parse_type()?
            } else {
                TypeExpr::Void
            };
            return Some(TypeExpr::Fn(param_tys, Box::new(ret)));
        }
        let (name, _) = self.expect_ident("type name")?;
        let ty = match name.as_str() {
            "i64" => TypeExpr::I64,
            "u64" => TypeExpr::U64,
            "i32" => TypeExpr::I32,
            "u32" => TypeExpr::U32,
            "f64" => TypeExpr::F64,
            "f32" => TypeExpr::F32,
            "bool" => TypeExpr::Bool,
            "str" => TypeExpr::Str,
            "void" => TypeExpr::Void,
            "Vec" => {
                self.expect(TokenKind::Lt, "`<`")?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt, "`>`")?;
                TypeExpr::Vec(Box::new(inner))
            }
            "Table" => {
                self.expect(TokenKind::Lt, "`<`")?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt, "`>`")?;
                TypeExpr::Table(Box::new(inner))
            }
            "Map" => {
                self.expect(TokenKind::Lt, "`<`")?;
                let k = self.parse_type()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let v = self.parse_type()?;
                self.expect(TokenKind::Gt, "`>`")?;
                TypeExpr::Map(Box::new(k), Box::new(v))
            }
            "Option" => {
                self.expect(TokenKind::Lt, "`<`")?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt, "`>`")?;
                TypeExpr::Option(Box::new(inner))
            }
            "Result" => {
                self.expect(TokenKind::Lt, "`<`")?;
                let ok = self.parse_type()?;
                self.expect(TokenKind::Comma, "`,`")?;
                let err = self.parse_type()?;
                self.expect(TokenKind::Gt, "`>`")?;
                TypeExpr::Result(Box::new(ok), Box::new(err))
            }
            other => {
                if self.eat(&TokenKind::Lt) {
                    let mut args = Vec::new();
                    while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
                        args.push(self.parse_type()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::Gt, "`>`")?;
                    TypeExpr::Generic(other.to_string(), args)
                } else {
                    TypeExpr::Named(other.to_string())
                }
            }
        };
        Some(ty)
    }

    fn parse_block(&mut self) -> Option<Vec<Stmt>> {
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            if let Some(stmt) = self.parse_stmt() {
                stmts.push(stmt);
            } else {
                // Skip to next line or closing brace for recovery
                while !matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semi | TokenKind::RBrace | TokenKind::Eof) {
                    self.advance();
                }
            }
            self.skip_stmt_sep();
        }
        self.expect(TokenKind::RBrace, "`}`")?;
        Some(stmts)
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        match self.peek().kind.clone() {
            TokenKind::Let => self.parse_let(),
            TokenKind::If => self.parse_if_stmt(),
            TokenKind::While => self.parse_while(),
            TokenKind::For => self.parse_for(),
            TokenKind::Return => self.parse_return(),
            TokenKind::Break => {
                let sp = self.advance().span;
                Some(Stmt::Break { span: sp })
            }
            TokenKind::Continue => {
                let sp = self.advance().span;
                Some(Stmt::Continue { span: sp })
            }
            TokenKind::Assert => self.parse_assert(),
            TokenKind::Provide => self.parse_provide(),
            TokenKind::Sweep => self.parse_sweep_stmt_or_expr(),
            _ => {
                let expr = self.parse_expr()?;
                let op = match self.peek().kind {
                    TokenKind::Eq => Some(AssignOp::Assign),
                    TokenKind::PlusEq => Some(AssignOp::AddAssign),
                    TokenKind::MinusEq => Some(AssignOp::SubAssign),
                    TokenKind::StarEq => Some(AssignOp::MulAssign),
                    TokenKind::SlashEq => Some(AssignOp::DivAssign),
                    _ => None,
                };
                if let Some(assign_op) = op {
                    self.advance();
                    let value = self.parse_expr()?;
                    let sp = expr.span.join(value.span);
                    Some(Stmt::Assign { target: expr, op: assign_op, value, span: sp })
                } else {
                    let sp = expr.span;
                    Some(Stmt::ExprStmt { expr, span: sp })
                }
            }
        }
    }

    fn parse_let(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        let sp = start.join(value.span);
        Some(Stmt::Let { name, ty, value, resolved_ty: TypeExpr::Unknown, span: sp })
    }

    fn parse_if_stmt(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let cond = self.parse_expr_no_struct()?;
        let then_body = self.parse_block()?;
        self.skip_newlines();
        let else_body = if self.eat(&TokenKind::Else) {
            if matches!(self.peek().kind, TokenKind::If) {
                Some(vec![self.parse_if_stmt()?])
            } else {
                Some(self.parse_block()?)
            }
        } else {
            None
        };
        let end = self.peek().span;
        Some(Stmt::If { cond, then_body, else_body, span: start.join(end) })
    }

    fn parse_invariants(&mut self) -> Option<Vec<Expr>> {
        let mut invariants = Vec::new();
        self.skip_newlines();
        while self.eat(&TokenKind::Invariant) {
            self.expect(TokenKind::LBrace, "`{`")?;
            self.skip_newlines();
            let cond = self.parse_expr()?;
            self.skip_newlines();
            self.expect(TokenKind::RBrace, "`}`")?;
            invariants.push(cond);
            self.skip_newlines();
        }
        Some(invariants)
    }

    fn parse_while(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let cond = self.parse_expr_no_struct()?;
        let invariants = self.parse_invariants()?;
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(Stmt::While { cond, invariants, body, span: start.join(end) })
    }

    fn parse_for(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let (var, _) = self.expect_ident("loop variable")?;
        self.expect(TokenKind::In, "`in`")?;
        let start_expr = self.parse_expr_no_struct()?;
        let inclusive = if self.eat(&TokenKind::DotDotEq) {
            true
        } else {
            self.expect(TokenKind::DotDot, "`..` or `..=`")?;
            false
        };
        let end_expr = self.parse_expr_no_struct()?;
        let invariants = self.parse_invariants()?;
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(Stmt::ForRange {
            var,
            start: start_expr,
            end: end_expr,
            inclusive,
            invariants,
            body,
            span: start.join(end),
        })
    }

    fn parse_return(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let value = if matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semi | TokenKind::RBrace | TokenKind::Eof) {
            None
        } else {
            Some(self.parse_expr()?)
        };
        let end = value.as_ref().map(|e| e.span).unwrap_or(start);
        Some(Stmt::Return { value, span: start.join(end) })
    }

    fn parse_assert(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let cond = self.parse_expr()?;
        let message = if self.eat(&TokenKind::Comma) {
            Some(self.parse_expr()?)
        } else {
            None
        };
        let end = message.as_ref().map(|e| e.span).unwrap_or(cond.span);
        Some(Stmt::Assert { cond, message, span: start.join(end) })
    }

    fn parse_provide(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut layers = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let (base, _) = self.expect_ident("layer name")?;
            let full = if self.eat(&TokenKind::Dot) {
                let (sub, _) = self.expect_ident("layer variant name")?;
                format!("{}_{}", base, sub)
            } else {
                base
            };
            layers.push(full);
            self.eat(&TokenKind::Comma);
            self.skip_newlines();
        }
        self.expect(TokenKind::RBrace, "`}`")?;
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(Stmt::Provide { layers, body, span: start.join(end) })
    }

    fn parse_sweep_stmt_or_expr(&mut self) -> Option<Stmt> {
        let start = self.advance().span;
        let parallel = self.eat(&TokenKind::Parallel);
        let (var, _) = self.expect_ident("sweep row variable")?;
        self.expect(TokenKind::In, "`in`")?;
        let table_expr = self.parse_expr_no_struct()?;
        self.skip_newlines();
        let predicate = if self.eat(&TokenKind::Where) {
            Some(self.parse_expr_no_struct()?)
        } else {
            None
        };
        self.skip_newlines();
        if self.eat(&TokenKind::Reduce) {
            let op = self.parse_reduce_op()?;
            self.skip_newlines();
            self.expect(TokenKind::LBrace, "`{`")?;
            self.skip_newlines();
            let body = self.parse_expr()?;
            self.skip_newlines();
            let end = self.expect(TokenKind::RBrace, "`}`")?.span;
            let sp = start.join(end);
            return Some(Stmt::ExprStmt {
                expr: Expr::new(
                    ExprKind::SweepReduce {
                        parallel,
                        var,
                        table_expr: Box::new(table_expr),
                        predicate: predicate.map(Box::new),
                        op,
                        body: Box::new(body),
                        plan: None,
                    },
                    sp,
                ),
                span: sp,
            });
        }
        let invariants = self.parse_invariants()?;
        let body = self.parse_block()?;
        let end = self.peek().span;
        Some(Stmt::Sweep(SweepStmt {
            parallel,
            var,
            table_expr,
            predicate,
            invariants,
            body,
            plan: None,
            span: start.join(end),
        }))
    }

    fn parse_sweep_reduce_expr(&mut self) -> Option<Expr> {
        let start = self.advance().span;
        let parallel = self.eat(&TokenKind::Parallel);
        let (var, _) = self.expect_ident("sweep row variable")?;
        self.expect(TokenKind::In, "`in`")?;
        let table_expr = self.parse_expr_no_struct()?;
        self.skip_newlines();
        let predicate = if self.eat(&TokenKind::Where) {
            Some(Box::new(self.parse_expr_no_struct()?))
        } else {
            None
        };
        self.skip_newlines();
        self.expect(TokenKind::Reduce, "`reduce`")?;
        let op = self.parse_reduce_op()?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        self.skip_newlines();
        let body = self.parse_expr()?;
        self.skip_newlines();
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(Expr::new(
            ExprKind::SweepReduce {
                parallel,
                var,
                table_expr: Box::new(table_expr),
                predicate,
                op,
                body: Box::new(body),
                plan: None,
            },
            start.join(end),
        ))
    }

    fn parse_reduce_op(&mut self) -> Option<ReduceOp> {
        match self.peek().kind {
            TokenKind::Sum => {
                self.advance();
                Some(ReduceOp::Sum)
            }
            TokenKind::Min => {
                self.advance();
                Some(ReduceOp::Min)
            }
            TokenKind::Max => {
                self.advance();
                Some(ReduceOp::Max)
            }
            TokenKind::Count => {
                self.advance();
                Some(ReduceOp::Count)
            }
            _ => {
                let tok = self.peek().clone();
                self.errors.push(Diagnostic::error(
                    "E0104",
                    format!("expected reduction operator (`sum`, `min`, `max`, `count`), found {}", tok.kind.describe()),
                    tok.span,
                ));
                None
            }
        }
    }

    fn parse_expr(&mut self) -> Option<Expr> {
        self.parse_binary(0, true)
    }

    fn parse_expr_no_struct(&mut self) -> Option<Expr> {
        self.parse_binary(0, false)
    }

    fn precedence(kind: &TokenKind) -> Option<(u8, BinOp)> {
        match kind {
            TokenKind::OrOr => Some((1, BinOp::Or)),
            TokenKind::AndAnd => Some((2, BinOp::And)),
            TokenKind::EqEq => Some((3, BinOp::Eq)),
            TokenKind::BangEq => Some((3, BinOp::Ne)),
            TokenKind::Lt => Some((4, BinOp::Lt)),
            TokenKind::LtEq => Some((4, BinOp::Le)),
            TokenKind::Gt => Some((4, BinOp::Gt)),
            TokenKind::GtEq => Some((4, BinOp::Ge)),
            TokenKind::Plus => Some((5, BinOp::Add)),
            TokenKind::Minus => Some((5, BinOp::Sub)),
            TokenKind::Star => Some((6, BinOp::Mul)),
            TokenKind::Slash => Some((6, BinOp::Div)),
            TokenKind::Percent => Some((6, BinOp::Mod)),
            _ => None,
        }
    }

    fn parse_binary(&mut self, min_prec: u8, allow_struct: bool) -> Option<Expr> {
        let mut left = self.parse_unary(allow_struct)?;
        loop {
            if self.eat(&TokenKind::As) {
                let ty = self.parse_type()?;
                let sp = left.span;
                left = Expr::new(ExprKind::Cast { expr: Box::new(left), ty }, sp);
                continue;
            }
            let Some((prec, op)) = Self::precedence(&self.peek().kind) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.advance();
            // Allow multiline binary expressions like `if a &&\n b {`
            self.skip_newlines();
            let right = self.parse_binary(prec + 1, allow_struct)?;
            let sp = left.span.join(right.span);
            left = Expr::new(
                ExprKind::Binary { op, left: Box::new(left), right: Box::new(right) },
                sp,
            );
        }
        Some(left)
    }

    fn parse_unary(&mut self, allow_struct: bool) -> Option<Expr> {
        match self.peek().kind {
            TokenKind::Minus => {
                let start = self.advance().span;
                let expr = self.parse_unary(allow_struct)?;
                let sp = start.join(expr.span);
                Some(Expr::new(ExprKind::Unary { op: UnaryOp::Neg, expr: Box::new(expr) }, sp))
            }
            TokenKind::Bang => {
                let start = self.advance().span;
                let expr = self.parse_unary(allow_struct)?;
                let sp = start.join(expr.span);
                Some(Expr::new(ExprKind::Unary { op: UnaryOp::Not, expr: Box::new(expr) }, sp))
            }
            TokenKind::Move => {
                let start = self.advance().span;
                let (name, end) = self.expect_ident("variable to move")?;
                Some(Expr::new(ExprKind::Move(name), start.join(end)))
            }
            TokenKind::Mut => {
                let start = self.advance().span;
                let inner = self.parse_postfix(allow_struct)?;
                let sp = start.join(inner.span);
                Some(Expr::new(ExprKind::MutArg(Box::new(inner)), sp))
            }
            _ => self.parse_postfix(allow_struct),
        }
    }

    fn parse_postfix(&mut self, allow_struct: bool) -> Option<Expr> {
        let mut expr = self.parse_primary(allow_struct)?;
        loop {
            match self.peek().kind.clone() {
                TokenKind::LParen => {
                    let args = self.parse_call_args()?;
                    let end = self.peek().span;
                    let sp = expr.span.join(end);
                    expr = Expr::new(
                        ExprKind::Call { callee: Box::new(expr), type_args: Vec::new(), args },
                        sp,
                    );
                }
                TokenKind::Dot => {
                    self.advance();
                    let (member, mspan) = self.expect_ident("field or method name")?;
                    if matches!(self.peek().kind, TokenKind::LParen) {
                        let args = self.parse_call_args()?;
                        let sp = expr.span.join(mspan);
                        expr = Expr::new(
                            ExprKind::MethodCall {
                                receiver: Box::new(expr),
                                method: member,
                                type_args: Vec::new(),
                                args,
                            },
                            sp,
                        );
                    } else if matches!(self.peek().kind, TokenKind::Lt)
                        && self.looks_like_turbofish_call()
                    {
                        let type_args = self.parse_type_args()?;
                        let args = self.parse_call_args()?;
                        let sp = expr.span.join(mspan);
                        expr = Expr::new(
                            ExprKind::MethodCall {
                                receiver: Box::new(expr),
                                method: member,
                                type_args,
                                args,
                            },
                            sp,
                        );
                    } else {
                        let sp = expr.span.join(mspan);
                        expr = Expr::new(
                            ExprKind::FieldAccess { object: Box::new(expr), field: member },
                            sp,
                        );
                    }
                }
                TokenKind::LBracket => {
                    self.advance();
                    let idx = self.parse_expr()?;
                    let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                    let sp = expr.span.join(end);
                    expr = Expr::new(
                        ExprKind::Index { object: Box::new(expr), index: Box::new(idx) },
                        sp,
                    );
                }
                TokenKind::Question => {
                    let qsp = self.advance().span;
                    let sp = expr.span.join(qsp);
                    expr = Expr::new(ExprKind::Try(Box::new(expr)), sp);
                }
                TokenKind::Lt if matches!(&expr.kind, ExprKind::Ident(_)) && self.looks_like_turbofish_call() => {
                    let type_args = self.parse_type_args()?;
                    let args = self.parse_call_args()?;
                    let end = self.peek().span;
                    let sp = expr.span.join(end);
                    expr = Expr::new(
                        ExprKind::Call { callee: Box::new(expr), type_args, args },
                        sp,
                    );
                }
                _ => break,
            }
        }
        Some(expr)
    }

    fn looks_like_turbofish_call(&self) -> bool {
        // Scan forward for matching `>` followed by `(`
        let mut depth = 0usize;
        let mut i = 0usize;
        loop {
            let tok = self.peek_at(i);
            match tok.kind {
                TokenKind::Lt => depth += 1,
                TokenKind::Gt => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_at(i + 1).kind, TokenKind::LParen);
                    }
                }
                TokenKind::Ident(_) | TokenKind::Comma => {}
                _ => return false,
            }
            i += 1;
            if i > 48 {
                return false;
            }
        }
    }

    fn looks_like_turbofish_struct(&self) -> bool {
        let mut depth = 0usize;
        let mut i = 0usize;
        loop {
            let tok = self.peek_at(i);
            match tok.kind {
                TokenKind::Lt => depth += 1,
                TokenKind::Gt => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_at(i + 1).kind, TokenKind::LBrace);
                    }
                }
                TokenKind::Ident(_) | TokenKind::Comma => {}
                _ => return false,
            }
            i += 1;
            if i > 48 {
                return false;
            }
        }
    }

    fn parse_closure(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        let mut params = Vec::new();
        if self.eat(&TokenKind::OrOr) {
            // 0-arg closure `|| expr`
        } else {
            self.expect(TokenKind::Pipe, "`|`")?;
            while !matches!(self.peek().kind, TokenKind::Pipe | TokenKind::Eof) {
                let (pname, _) = self.expect_ident("closure parameter")?;
                let pty = if self.eat(&TokenKind::Colon) {
                    self.parse_type()?
                } else {
                    TypeExpr::I64
                };
                params.push((pname, pty));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Pipe, "`|`")?;
        }
        let ret = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::Unknown
        };
        if self.eat(&TokenKind::LBrace) {
            self.skip_stmt_sep();
            let mut stmts = Vec::new();
            while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                stmts.push(self.parse_stmt()?);
                self.skip_stmt_sep();
            }
            let end = self.expect(TokenKind::RBrace, "`}`")?.span;
            let tail = if let Some(Stmt::ExprStmt { expr, .. }) = stmts.last() {
                let t = expr.clone();
                stmts.pop();
                Some(Box::new(t))
            } else {
                None
            };
            Some(Expr::new(
                ExprKind::Closure { params, ret, body: stmts, tail, captures: Vec::new() },
                start.join(end),
            ))
        } else {
            let body_expr = self.parse_expr()?;
            let sp = start.join(body_expr.span);
            Some(Expr::new(
                ExprKind::Closure { params, ret, body: Vec::new(), tail: Some(Box::new(body_expr)), captures: Vec::new() },
                sp,
            ))
        }
    }

    fn parse_type_args(&mut self) -> Option<Vec<TypeExpr>> {
        self.expect(TokenKind::Lt, "`<`")?;
        let mut args = Vec::new();
        while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
            args.push(self.parse_type()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::Gt, "`>`")?;
        Some(args)
    }

    fn parse_call_args(&mut self) -> Option<Vec<Expr>> {
        self.expect(TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                self.skip_newlines();
                break;
            }
            self.skip_newlines();
        }
        self.expect(TokenKind::RParen, "`)`")?;
        Some(args)
    }

    fn parse_primary(&mut self, allow_struct: bool) -> Option<Expr> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(n) => {
                self.advance();
                Some(Expr::new(ExprKind::Int(n), tok.span))
            }
            TokenKind::Float(f) => {
                self.advance();
                Some(Expr::new(ExprKind::Float(f), tok.span))
            }
            TokenKind::True => {
                self.advance();
                Some(Expr::new(ExprKind::Bool(true), tok.span))
            }
            TokenKind::False => {
                self.advance();
                Some(Expr::new(ExprKind::Bool(false), tok.span))
            }
            TokenKind::Char(c) => {
                self.advance();
                Some(Expr::new(ExprKind::Char(c), tok.span))
            }
            TokenKind::Str(s) => {
                self.advance();
                Some(Expr::new(ExprKind::Str(s), tok.span))
            }
            TokenKind::InterpStr(parts) => {
                self.advance();
                let mut expr_parts = Vec::new();
                for p in parts {
                    match p {
                        StrPart::Literal(lit) => expr_parts.push(InterpExprPart::Literal(lit)),
                        StrPart::Expr(src, offset) => {
                            match lex(&src) {
                                Ok(sub_tokens) => {
                                    let mut sub_parser = Parser::new(sub_tokens);
                                    if let Some(sub_expr) = sub_parser.parse_expr() {
                                        expr_parts.push(InterpExprPart::Expr(sub_expr));
                                    }
                                    for mut d in sub_parser.errors {
                                        d.span.start += offset;
                                        d.span.end += offset;
                                        self.errors.push(d);
                                    }
                                }
                                Err(es) => {
                                    for mut d in es {
                                        d.span.start += offset;
                                        d.span.end += offset;
                                        self.errors.push(d);
                                    }
                                }
                            }
                        }
                    }
                }
                Some(Expr::new(ExprKind::InterpStr(expr_parts), tok.span))
            }
            TokenKind::Dot => {
                // Leading-dot enum variant: `.Some(x)`, `.None`
                let start = self.advance().span;
                let (variant, vspan) = self.expect_ident("variant name")?;
                let payload = if self.eat(&TokenKind::LParen) {
                    let e = self.parse_expr()?;
                    self.expect(TokenKind::RParen, "`)`")?;
                    Some(Box::new(e))
                } else {
                    None
                };
                Some(Expr::new(
                    ExprKind::EnumInit { enum_name: None, variant, payload },
                    start.join(vspan),
                ))
            }
            TokenKind::Sweep => self.parse_sweep_reduce_expr(),
            TokenKind::Match => self.parse_match(),
            TokenKind::If => self.parse_if_expr(),
            TokenKind::LParen => {
                self.advance();
                self.skip_newlines();
                let inner = self.parse_expr()?;
                self.skip_newlines();
                self.expect(TokenKind::RParen, "`)`")?;
                Some(inner)
            }
            TokenKind::Pipe | TokenKind::OrOr => self.parse_closure(),
            TokenKind::Ident(name) => {
                self.advance();
                let is_upper = name.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false);
                if allow_struct
                    && is_upper
                    && matches!(self.peek().kind, TokenKind::Lt)
                    && self.looks_like_turbofish_struct()
                {
                    let type_args = self.parse_type_args()?;
                    self.expect(TokenKind::LBrace, "`{`")?;
                    let mut fields = Vec::new();
                    self.skip_stmt_sep();
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident("field name")?;
                        let val = if self.eat(&TokenKind::Colon) {
                            self.parse_expr()?
                        } else {
                            Expr::new(ExprKind::Ident(fname.clone()), self.peek().span)
                        };
                        fields.push((fname, val));
                        self.eat(&TokenKind::Comma);
                        self.skip_stmt_sep();
                    }
                    let end = self.expect(TokenKind::RBrace, "`}`")?.span;
                    Some(Expr::new(
                        ExprKind::StructInit { name, type_args, fields },
                        tok.span.join(end),
                    ))
                } else if allow_struct && matches!(self.peek().kind, TokenKind::LBrace) && is_upper {
                    self.advance(); // {
                    let mut fields = Vec::new();
                    self.skip_stmt_sep();
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident("field name")?;
                        let val = if self.eat(&TokenKind::Colon) {
                            self.parse_expr()?
                        } else {
                            // Shorthand field init `Particle { x, y }`
                            Expr::new(ExprKind::Ident(fname.clone()), self.peek().span)
                        };
                        fields.push((fname, val));
                        self.eat(&TokenKind::Comma);
                        self.skip_stmt_sep();
                    }
                    let end = self.expect(TokenKind::RBrace, "`}`")?.span;
                    Some(Expr::new(
                        ExprKind::StructInit { name, type_args: Vec::new(), fields },
                        tok.span.join(end),
                    ))
                } else {
                    Some(Expr::new(ExprKind::Ident(name), tok.span))
                }
            }
            TokenKind::Sum => {
                self.advance();
                Some(Expr::new(ExprKind::Ident("sum".into()), tok.span))
            }
            TokenKind::Min => {
                self.advance();
                Some(Expr::new(ExprKind::Ident("min".into()), tok.span))
            }
            TokenKind::Max => {
                self.advance();
                Some(Expr::new(ExprKind::Ident("max".into()), tok.span))
            }
            TokenKind::Old => {
                self.advance();
                if self.eat(&TokenKind::LParen) {
                    self.skip_newlines();
                    let inner = self.parse_expr()?;
                    self.skip_newlines();
                    let end = self.expect(TokenKind::RParen, "`)`")?.span;
                    Some(Expr::new(ExprKind::Old(Box::new(inner)), tok.span.join(end)))
                } else {
                    Some(Expr::new(ExprKind::Ident("old".into()), tok.span))
                }
            }
            TokenKind::Forall => {
                self.advance();
                let (var, _) = self.expect_ident("forall variable")?;
                self.expect(TokenKind::In, "`in`")?;
                let table = self.parse_expr_no_struct()?;
                self.expect(TokenKind::Colon, "`:`")?;
                self.skip_newlines();
                let body = self.parse_expr()?;
                let sp = tok.span.join(body.span);
                Some(Expr::new(
                    ExprKind::Forall {
                        var,
                        table: Box::new(table),
                        body: Box::new(body),
                    },
                    sp,
                ))
            }
            TokenKind::Count => {
                self.advance();
                Some(Expr::new(ExprKind::Ident("count".into()), tok.span))
            }
            _ => {
                self.errors.push(Diagnostic::error(
                    "E0105",
                    format!("expected expression, found {}", tok.kind.describe()),
                    tok.span,
                ));
                None
            }
        }
    }

    fn parse_if_expr(&mut self) -> Option<Expr> {
        let start = self.advance().span;
        let cond = self.parse_expr_no_struct()?;
        self.expect(TokenKind::LBrace, "`{`")?;
        let then_expr = self.parse_block_expr()?;
        self.skip_newlines();
        self.expect(TokenKind::Else, "`else` in if expression")?;
        let else_expr = if matches!(self.peek().kind, TokenKind::If) {
            self.parse_if_expr()?
        } else {
            self.expect(TokenKind::LBrace, "`{`")?;
            self.parse_block_expr()?
        };
        let sp = start.join(else_expr.span);
        // Represent as a synthetic match on bool for concise expression handling
        Some(Expr::new(
            ExprKind::Match {
                scrutinee: Box::new(cond),
                arms: vec![
                    MatchArm { pattern: Pattern::Bool(true), body: then_expr, span: sp },
                    MatchArm { pattern: Pattern::Bool(false), body: else_expr, span: sp },
                ],
            },
            sp,
        ))
    }

    fn parse_block_expr(&mut self) -> Option<Expr> {
        self.skip_stmt_sep();
        let mut stmts = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let s = self.parse_stmt()?;
            stmts.push(s);
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        if let Some(Stmt::ExprStmt { expr, .. }) = stmts.last() {
            let tail = expr.clone();
            stmts.pop();
            if stmts.is_empty() {
                return Some(tail);
            }
            return Some(Expr::new(ExprKind::Block(stmts, Some(Box::new(tail))), end));
        }
        Some(Expr::new(ExprKind::Block(stmts, None), end))
    }

    fn parse_match(&mut self) -> Option<Expr> {
        let start = self.advance().span;
        let scrutinee = self.parse_expr_no_struct()?;
        self.skip_newlines();
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        self.skip_stmt_sep();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let astart = self.peek().span;
            let pattern = self.parse_pattern()?;
            self.expect(TokenKind::FatArrow, "`=>`")?;
            let body = if matches!(self.peek().kind, TokenKind::LBrace) {
                self.advance();
                self.parse_block_expr()?
            } else {
                self.parse_expr()?
            };
            let aend = body.span;
            arms.push(MatchArm { pattern, body, span: astart.join(aend) });
            self.eat(&TokenKind::Comma);
            self.skip_stmt_sep();
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Some(Expr::new(
            ExprKind::Match { scrutinee: Box::new(scrutinee), arms },
            start.join(end),
        ))
    }

    fn parse_pattern(&mut self) -> Option<Pattern> {
        match self.peek().kind.clone() {
            TokenKind::Dot => {
                self.advance();
                let (variant, _) = self.expect_ident("variant name")?;
                let binding = if self.eat(&TokenKind::LParen) {
                    let (b, _) = self.expect_ident("pattern binding")?;
                    self.expect(TokenKind::RParen, "`)`")?;
                    Some(b)
                } else {
                    None
                };
                Some(Pattern::Variant { enum_name: None, variant, binding })
            }
            TokenKind::Int(n) => {
                self.advance();
                Some(Pattern::Int(n))
            }
            TokenKind::True => {
                self.advance();
                Some(Pattern::Bool(true))
            }
            TokenKind::False => {
                self.advance();
                Some(Pattern::Bool(false))
            }
            TokenKind::Ident(s) if s == "_" => {
                self.advance();
                Some(Pattern::Wildcard)
            }
            TokenKind::Ident(s) => {
                self.advance();
                if self.eat(&TokenKind::Dot) {
                    let (variant, _) = self.expect_ident("variant name")?;
                    let binding = if self.eat(&TokenKind::LParen) {
                        let (b, _) = self.expect_ident("pattern binding")?;
                        self.expect(TokenKind::RParen, "`)`")?;
                        Some(b)
                    } else {
                        None
                    };
                    Some(Pattern::Variant { enum_name: Some(s), variant, binding })
                } else if self.eat(&TokenKind::LParen) {
                    let (b, _) = self.expect_ident("pattern binding")?;
                    self.expect(TokenKind::RParen, "`)`")?;
                    Some(Pattern::Variant { enum_name: None, variant: s, binding: Some(b) })
                } else {
                    Some(Pattern::Ident(s))
                }
            }
            _ => {
                let tok = self.peek().clone();
                self.errors.push(Diagnostic::error(
                    "E0106",
                    format!("expected pattern, found {}", tok.kind.describe()),
                    tok.span,
                ));
                None
            }
        }
    }
}
