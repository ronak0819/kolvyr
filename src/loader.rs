use crate::ast::*;
use crate::parser;
use crate::span;
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Loads a `.kvr` entry file and recursively resolves all `import "path.kvr" [as alias]` declarations.
/// Detects missing files (`E0702`) and circular imports (`E0701`).
pub fn load_program(entry_file: &Path) -> Result<(Program, String), String> {
    let canon = fs::canonicalize(entry_file)
        .map_err(|e| format!("error[E0702]: failed to open `{}`: {}", entry_file.display(), e))?;
    let mut loaded: HashSet<PathBuf> = HashSet::new();
    let mut stack: Vec<PathBuf> = Vec::new();
    let mut merged_items: Vec<Item> = Vec::new();

    let entry_src = load_module(&canon, true, &mut loaded, &mut stack, &mut merged_items)?;
    Ok((Program { items: merged_items }, entry_src))
}

fn load_module(
    path: &Path,
    is_entry: bool,
    loaded: &mut HashSet<PathBuf>,
    stack: &mut Vec<PathBuf>,
    merged: &mut Vec<Item>,
) -> Result<String, String> {
    if stack.iter().any(|p| p == path) {
        let cycle: Vec<String> = stack
            .iter()
            .map(|p| p.file_name().unwrap_or_default().to_string_lossy().to_string())
            .collect();
        return Err(format!(
            "error[E0701]: circular import detected: {} -> {}",
            cycle.join(" -> "),
            path.file_name().unwrap_or_default().to_string_lossy()
        ));
    }
    let source = fs::read_to_string(path)
        .map_err(|e| format!("error[E0702]: failed to read module `{}`: {}", path.display(), e))?;
    if loaded.contains(path) {
        return Ok(source);
    }

    let mut prog = parser::parse(&source)
        .map_err(|ds| span::render_diagnostics(&ds, &path.to_string_lossy(), &source))?;

    stack.push(path.to_path_buf());
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let mut aliases: BTreeSet<String> = BTreeSet::new();

    let mut local_items = Vec::new();
    for item in prog.items.drain(..) {
        if let Item::Import { path: rel, alias, .. } = item {
            let mut target = parent.join(&rel);
            if target.extension().is_none() {
                target.set_extension("kvr");
            }
            let target_canon = fs::canonicalize(&target).map_err(|e| {
                format!(
                    "error[E0702]: cannot find imported module `{}` (from `{}`): {}",
                    rel,
                    path.display(),
                    e
                )
            })?;
            load_module(&target_canon, false, loaded, stack, merged)?;
            if let Some(a) = alias {
                aliases.insert(a);
            }
        } else {
            // Only keep `test` blocks from the entry file
            if !is_entry && matches!(item, Item::Test(_)) {
                continue;
            }
            local_items.push(item);
        }
    }

    if !aliases.is_empty() {
        for item in &mut local_items {
            rewrite_aliases_item(item, &aliases);
        }
    }

    merged.extend(local_items);
    stack.pop();
    loaded.insert(path.to_path_buf());
    Ok(source)
}

fn rewrite_aliases_item(item: &mut Item, aliases: &BTreeSet<String>) {
    match item {
        Item::Fn(f) => {
            for req in &mut f.requires {
                rewrite_aliases_expr(req, aliases);
            }
            rewrite_aliases_block(&mut f.body, aliases);
            for (_, ens) in &mut f.ensures {
                rewrite_aliases_expr(ens, aliases);
            }
        }
        Item::Layer(l) => {
            for m in &mut l.methods {
                rewrite_aliases_block(&mut m.body, aliases);
            }
        }
        Item::Test(t) => rewrite_aliases_block(&mut t.body, aliases),
        Item::Const(c) => rewrite_aliases_expr(&mut c.value, aliases),
        _ => {}
    }
}

fn rewrite_aliases_block(stmts: &mut [Stmt], aliases: &BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::ExprStmt { expr: value, .. } => rewrite_aliases_expr(value, aliases),
            Stmt::Assign { target, value, .. } => {
                rewrite_aliases_expr(target, aliases);
                rewrite_aliases_expr(value, aliases);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                rewrite_aliases_expr(cond, aliases);
                rewrite_aliases_block(then_body, aliases);
                if let Some(eb) = else_body {
                    rewrite_aliases_block(eb, aliases);
                }
            }
            Stmt::While { cond, invariants, body, .. } => {
                rewrite_aliases_expr(cond, aliases);
                for inv in invariants {
                    rewrite_aliases_expr(inv, aliases);
                }
                rewrite_aliases_block(body, aliases);
            }
            Stmt::ForRange { start, end, invariants, body, .. } => {
                rewrite_aliases_expr(start, aliases);
                rewrite_aliases_expr(end, aliases);
                for inv in invariants {
                    rewrite_aliases_expr(inv, aliases);
                }
                rewrite_aliases_block(body, aliases);
            }
            Stmt::Return { value: Some(v), .. } => rewrite_aliases_expr(v, aliases),
            Stmt::Assert { cond, message, .. } => {
                rewrite_aliases_expr(cond, aliases);
                if let Some(m) = message {
                    rewrite_aliases_expr(m, aliases);
                }
            }
            Stmt::Provide { body, .. } => rewrite_aliases_block(body, aliases),
            Stmt::Sweep(sw) => {
                rewrite_aliases_expr(&mut sw.table_expr, aliases);
                if let Some(p) = &mut sw.predicate {
                    rewrite_aliases_expr(p, aliases);
                }
                for inv in &mut sw.invariants {
                    rewrite_aliases_expr(inv, aliases);
                }
                rewrite_aliases_block(&mut sw.body, aliases);
            }
            _ => {}
        }
    }
}

fn rewrite_aliases_expr(expr: &mut Expr, aliases: &BTreeSet<String>) {
    // Rewrite `alias.func(args...)` -> `func(args...)`
    let should_rewrite_call = matches!(
        &expr.kind,
        ExprKind::MethodCall { receiver, .. }
            if matches!(&receiver.kind, ExprKind::Ident(n) if aliases.contains(n))
    );
    if should_rewrite_call {
        let old = std::mem::replace(&mut expr.kind, ExprKind::Bool(false));
        if let ExprKind::MethodCall { method, type_args, mut args, .. } = old {
            for a in &mut args {
                rewrite_aliases_expr(a, aliases);
            }
            expr.kind = ExprKind::Call {
                callee: Box::new(Expr::new(ExprKind::Ident(method), expr.span)),
                type_args,
                args,
            };
            return;
        }
    }

    match &mut expr.kind {
        ExprKind::Binary { left, right, .. } => {
            rewrite_aliases_expr(left, aliases);
            rewrite_aliases_expr(right, aliases);
        }
        ExprKind::Unary { expr: e, .. }
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::MutArg(e)
        | ExprKind::Try(e)
        | ExprKind::Old(e) => rewrite_aliases_expr(e, aliases),
        ExprKind::Forall { table, body, .. } => {
            rewrite_aliases_expr(table, aliases);
            rewrite_aliases_expr(body, aliases);
        }
        ExprKind::Call { callee, args, .. } => {
            rewrite_aliases_expr(callee, aliases);
            for a in args {
                rewrite_aliases_expr(a, aliases);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            rewrite_aliases_expr(receiver, aliases);
            for a in args {
                rewrite_aliases_expr(a, aliases);
            }
        }
        ExprKind::FieldAccess { object, .. } => rewrite_aliases_expr(object, aliases),
        ExprKind::Index { object, index } => {
            rewrite_aliases_expr(object, aliases);
            rewrite_aliases_expr(index, aliases);
        }
        ExprKind::StructInit { fields, .. } => {
            for (_, e) in fields {
                rewrite_aliases_expr(e, aliases);
            }
        }
        ExprKind::EnumInit { payload: Some(p), .. } => rewrite_aliases_expr(p, aliases),
        ExprKind::Match { scrutinee, arms } => {
            rewrite_aliases_expr(scrutinee, aliases);
            for a in arms {
                rewrite_aliases_expr(&mut a.body, aliases);
            }
        }
        ExprKind::SweepReduce { table_expr, predicate, body, .. } => {
            rewrite_aliases_expr(table_expr, aliases);
            if let Some(p) = predicate {
                rewrite_aliases_expr(p, aliases);
            }
            rewrite_aliases_expr(body, aliases);
        }
        ExprKind::InterpStr(parts) => {
            for p in parts {
                if let InterpExprPart::Expr(e) = p {
                    rewrite_aliases_expr(e, aliases);
                }
            }
        }
        ExprKind::Closure { body, tail, .. } => {
            rewrite_aliases_block(body, aliases);
            if let Some(t) = tail {
                rewrite_aliases_expr(t, aliases);
            }
        }
        ExprKind::Block(stmts, tail) => {
            rewrite_aliases_block(stmts, aliases);
            if let Some(t) = tail {
                rewrite_aliases_expr(t, aliases);
            }
        }
        _ => {}
    }
}
