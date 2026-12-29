#![allow(dead_code)]

use crate::span::Span;
use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct Program {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone)]
pub enum Item {
    Import {
        path: String,
        alias: Option<String>,
        span: Span,
    },
    Struct(StructDef),
    Enum(EnumDef),
    Service(ServiceDef),
    Layer(LayerDef),
    Fn(FnDef),
    Const(ConstDef),
    Test(TestDef),
}

#[derive(Debug, Clone)]
pub struct StructDef {
    pub is_pub: bool,
    pub is_soa: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub is_pub: bool,
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub is_pub: bool,
    pub name: String,
    pub variants: Vec<VariantDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct VariantDef {
    pub name: String,
    pub payload: Option<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ServiceDef {
    pub is_pub: bool,
    pub name: String,
    pub methods: Vec<ServiceMethodSig>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ServiceMethodSig {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct LayerDef {
    pub is_pub: bool,
    pub name: String,
    pub service: String,
    pub methods: Vec<FnDef>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FnDef {
    pub is_pub: bool,
    pub is_pure: bool,
    pub is_export: bool,
    /// Optional receiver type for `fn Type.method(...)` syntax.
    pub receiver: Option<String>,
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub needs: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<(String, Expr)>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

impl FnDef {
    pub fn full_name(&self) -> String {
        match &self.receiver {
            Some(r) => format!("{}.{}", r, self.name),
            None => self.name.clone(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamMode {
    Borrow,
    Mut,
    Move,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub mode: ParamMode,
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ConstDef {
    pub is_pub: bool,
    pub name: String,
    pub ty: TypeExpr,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TestDef {
    pub name: String,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TypeExpr {
    I64,
    U64,
    I32,
    U32,
    F64,
    F32,
    Bool,
    Str,
    Void,
    Named(String),
    Generic(String, Vec<TypeExpr>),
    Vec(Box<TypeExpr>),
    Table(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Option(Box<TypeExpr>),
    Result(Box<TypeExpr>, Box<TypeExpr>),
    Fn(Vec<TypeExpr>, Box<TypeExpr>),
    Unknown,
}

impl TypeExpr {
    pub fn is_numeric(&self) -> bool {
        matches!(
            self,
            TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F64 | TypeExpr::F32
        )
    }

    pub fn is_float(&self) -> bool {
        matches!(self, TypeExpr::F64 | TypeExpr::F32)
    }

    pub fn is_int(&self) -> bool {
        matches!(self, TypeExpr::I64 | TypeExpr::U64 | TypeExpr::I32 | TypeExpr::U32)
    }

    pub fn is_owned_resource(&self) -> bool {
        matches!(
            self,
            TypeExpr::Vec(_)
                | TypeExpr::Table(_)
                | TypeExpr::Map(_, _)
                | TypeExpr::Str
                | TypeExpr::Result(_, _)
        )
    }

    pub fn display_name(&self) -> String {
        match self {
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
            TypeExpr::Generic(n, args) => {
                let s: Vec<String> = args.iter().map(|a| a.display_name()).collect();
                format!("{}<{}>", n, s.join(", "))
            }
            TypeExpr::Vec(t) => format!("Vec<{}>", t.display_name()),
            TypeExpr::Table(t) => format!("Table<{}>", t.display_name()),
            TypeExpr::Map(k, v) => format!("Map<{}, {}>", k.display_name(), v.display_name()),
            TypeExpr::Option(t) => format!("Option<{}>", t.display_name()),
            TypeExpr::Result(t, e) => format!("Result<{}, {}>", t.display_name(), e.display_name()),
            TypeExpr::Fn(ps, r) => {
                let s: Vec<String> = ps.iter().map(|p| p.display_name()).collect();
                format!("fn({}) -> {}", s.join(", "), r.display_name())
            }
            TypeExpr::Unknown => "_".into(),
        }
    }

    pub fn byte_size(&self) -> usize {
        match self {
            TypeExpr::I64 | TypeExpr::U64 | TypeExpr::F64 => 8,
            TypeExpr::I32 | TypeExpr::U32 | TypeExpr::F32 => 4,
            TypeExpr::Bool => 1,
            TypeExpr::Str => 16,
            TypeExpr::Void => 0,
            TypeExpr::Vec(_) | TypeExpr::Table(_) | TypeExpr::Map(_, _) => 24,
            TypeExpr::Option(inner) => inner.byte_size() + 8,
            TypeExpr::Result(ok, err) => ok.byte_size().max(err.byte_size()) + 8,
            TypeExpr::Fn(_, _) => 72,
            TypeExpr::Named(_) | TypeExpr::Generic(_, _) | TypeExpr::Unknown => 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReduceOp {
    Sum,
    Min,
    Max,
    Count,
}

impl ReduceOp {
    pub fn name(self) -> &'static str {
        match self {
            ReduceOp::Sum => "sum",
            ReduceOp::Min => "min",
            ReduceOp::Max => "max",
            ReduceOp::Count => "count",
        }
    }
}

/// Compiler-computed execution plan for an SoA `sweep`, `FusedSweep`, or `SweepReduce`.
#[derive(Debug, Clone)]
pub struct SoaPlan {
    pub table_struct: String,
    pub table_var: String,
    pub parallel: bool,
    pub fused_count: usize,
    pub all_cols: Vec<String>,
    pub read_cols: BTreeSet<String>,
    pub write_cols: BTreeSet<String>,
    pub hot_cols: BTreeSet<String>,
    pub cold_cols: BTreeSet<String>,
    pub aos_row_bytes: usize,
    pub hot_bytes_per_row: usize,
    pub bandwidth_saved_pct: f64,
    pub simd_vectorizable: bool,
    pub branchless_mask: bool,
    pub simd_reason: String,
}

#[derive(Debug, Clone)]
pub struct SweepStmt {
    pub parallel: bool,
    pub var: String,
    pub table_expr: Expr,
    pub predicate: Option<Expr>,
    pub invariants: Vec<Expr>,
    pub body: Vec<Stmt>,
    pub plan: Option<SoaPlan>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FusedSweepStmt {
    pub parallel: bool,
    pub var: String,
    pub table_var: String,
    pub table_struct: String,
    pub invariants: Vec<Expr>,
    pub stages: Vec<FusedStage>,
    pub plan: SoaPlan,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FusedStage {
    pub predicate: Option<Expr>,
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
        resolved_ty: TypeExpr,
        span: Span,
    },
    Assign {
        target: Expr,
        op: AssignOp,
        value: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Option<Vec<Stmt>>,
        span: Span,
    },
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        body: Vec<Stmt>,
        span: Span,
    },
    ForRange {
        var: String,
        start: Expr,
        end: Expr,
        inclusive: bool,
        invariants: Vec<Expr>,
        body: Vec<Stmt>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Break {
        span: Span,
    },
    Continue {
        span: Span,
    },
    Assert {
        cond: Expr,
        message: Option<Expr>,
        span: Span,
    },
    Provide {
        layers: Vec<String>,
        body: Vec<Stmt>,
        span: Span,
    },
    Sweep(SweepStmt),
    FusedSweep(FusedSweepStmt),
    ExprStmt {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone)]
pub enum InterpExprPart {
    Literal(String),
    Expr(Expr),
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard,
    Variant {
        enum_name: Option<String>,
        variant: String,
        binding: Option<String>,
    },
    Int(i64),
    Bool(bool),
    Ident(String),
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    pub ty: TypeExpr,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span, ty: TypeExpr::Unknown }
    }
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    InterpStr(Vec<InterpExprPart>),
    Ident(String),
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        type_args: Vec<TypeExpr>,
        args: Vec<Expr>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        type_args: Vec<TypeExpr>,
        args: Vec<Expr>,
    },
    FieldAccess {
        object: Box<Expr>,
        field: String,
    },
    Index {
        object: Box<Expr>,
        index: Box<Expr>,
    },
    StructInit {
        name: String,
        type_args: Vec<TypeExpr>,
        fields: Vec<(String, Expr)>,
    },
    EnumInit {
        enum_name: Option<String>,
        variant: String,
        payload: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    SweepReduce {
        parallel: bool,
        var: String,
        table_expr: Box<Expr>,
        predicate: Option<Box<Expr>>,
        op: ReduceOp,
        body: Box<Expr>,
        plan: Option<SoaPlan>,
    },
    Cast {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Move(String),
    MutArg(Box<Expr>),
    Try(Box<Expr>),
    Old(Box<Expr>),
    Forall {
        var: String,
        table: Box<Expr>,
        body: Box<Expr>,
    },
    Closure {
        params: Vec<(String, TypeExpr)>,
        ret: TypeExpr,
        body: Vec<Stmt>,
        tail: Option<Box<Expr>>,
        captures: Vec<(String, TypeExpr)>,
    },
    Block(Vec<Stmt>, Option<Box<Expr>>),
}
