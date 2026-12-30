//! One function body to Lean's `do` notation: the Rust control flow (early return, `?`, mutable locals,
//! loops) has a direct counterpart there, so the translation keeps the shape of the source.

use syn::spanned::Spanned;
use crate::table::Crate;
use crate::ty::{ident, Id, Ty, INT, USIZE};
use crate::world::World;
use quote::quote;
use std::collections::BTreeSet;
use syn::{BinOp, Block, Expr, Lit, Pat, Stmt, UnOp};

pub type R<T> = Result<T, String>;

fn a_name(e: &Expr) -> Option<String> {
    match e {
        Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        _ => None,
    }
}

/// The names of `names` changed in `e`, fields and macros left alone.
fn renamed<T: quote::ToTokens + syn::parse::Parse>(e: &T, names: &std::collections::BTreeMap<String, String>) -> Option<T> {
    use proc_macro2::{Group, TokenStream, TokenTree};
    fn go(s: TokenStream, names: &std::collections::BTreeMap<String, String>) -> TokenStream {
        let all: Vec<TokenTree> = s.into_iter().collect();
        let is = |k: Option<&TokenTree>, c: char| matches!(k, Some(TokenTree::Punct(p)) if p.as_char() == c);
        let mut out = Vec::new();
        for (k, t) in all.iter().enumerate() {
            let before = k.checked_sub(1).and_then(|k| all.get(k));
            let after = all.get(k + 1);
            out.push(match t {
                TokenTree::Group(g) => TokenTree::Group(Group::new(g.delimiter(), go(g.stream(), names))),
                TokenTree::Ident(i) if !is(before, '.') && !is(before, ':') && !is(after, ':') && !is(after, '!') => match names.get(&i.to_string()) {
                    Some(n) => TokenTree::Ident(proc_macro2::Ident::new(n, i.span())),
                    None => t.clone(),
                },
                t => t.clone(),
            });
        }
        out.into_iter().collect()
    }
    syn::parse2(go(e.to_token_stream(), names)).ok()
}

/// `xs.filter(|p| body).collect()` where `body` pushes to a vector outside of it: the loop it is.
fn filter_with_state(m: &syn::ExprMethodCall) -> Option<Expr> {
    if m.method != "collect" {
        return None;
    }
    let mut inner = &*m.receiver;
    let mut copied = false;
    if let Expr::MethodCall(c) = inner {
        if c.method == "cloned" || c.method == "copied" {
            copied = true;
            inner = &c.receiver;
        }
    }
    let Expr::MethodCall(f) = inner else { return None };
    let Some(Expr::Closure(c)) = f.args.first().filter(|_| f.method == "filter") else { return None };
    struct Pushes(bool);
    impl<'e> syn::visit::Visit<'e> for Pushes {
        fn visit_expr_method_call(&mut self, m: &'e syn::ExprMethodCall) {
            self.0 |= (m.method == "push" || m.method == "insert") && a_name(&m.receiver).is_some();
            syn::visit::visit_expr_method_call(self, m);
        }
    }
    let mut pushes = Pushes(false);
    syn::visit::Visit::visit_expr(&mut pushes, &c.body);
    if !pushes.0 {
        return None;
    }
    struct Leaves;
    fn leave(v: &Expr) -> Expr {
        syn::parse_quote!({ if #v { kept_c.push(item_c.clone()); } continue; })
    }
    impl syn::visit_mut::VisitMut for Leaves {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if let Expr::Return(r) = e {
                *e = leave(r.expr.as_ref().expect("a filter gives a bool"));
                return;
            }
            syn::visit_mut::visit_expr_mut(self, e);
        }
    }
    let Expr::Block(mut b) = (*c.body).clone() else { return None };
    syn::visit_mut::VisitMut::visit_expr_block_mut(&mut Leaves, &mut b);
    let Some(Stmt::Expr(last, None)) = b.block.stmts.pop() else { return None };
    let (recv, pat, stmts) = (&f.receiver, &c.inputs[0], &b.block.stmts);
    let _ = copied;
    Some(syn::parse_quote!({
        let mut kept_c = Vec::new();
        for item_c in #recv {
            let #pat = &item_c;
            #(#stmts)*
            if #last { kept_c.push(item_c.clone()); }
        }
        kept_c
    }))
}

/// `&mut Vec::new()`: nobody reads what the call leaves there.
fn temporary(place: &Expr) -> bool {
    matches!(place, Expr::Call(_) | Expr::Macro(_))
}

const MUT_INSIDE: &str = "&mut call inside an expression";

/// What the value of a block becomes.
#[derive(Clone)]
pub enum Dest {
    Ret,
    Set(String),
    Drop,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Monad {
    Id,
    Except,
    Option,
}

#[derive(Clone)]
struct Alias {
    /// The place a `&mut` local stands for.
    place: Expr,
}

#[derive(Clone)]
struct Var {
    name: String,
    /// Its Lean name: Lean refuses to shadow a `let mut`.
    lean: String,
    mutable: bool,
    ty: Ty,
    alias: Option<Alias>,
    /// A closure that changes what it captures: its body stands at each call.
    inline: Option<std::rc::Rc<syn::ExprClosure>>,
    /// Belongs to the function around the closure: read only.
    outer: bool,
    /// Bound by a pattern on this place: a change is written back there.
    owner: Option<(Expr, Pat)>,
}

#[derive(Clone)]
pub struct Tr<'a> {
    pub world: &'a World<'a>,
    pub module: Vec<String>,
    pub self_ty: Option<Id>,
    pub ret: Ty,
    pub monad: Monad,
    pub deps: BTreeSet<Id>,
    vars: Vec<Vec<Var>>,
    pub lines: Vec<String>,
    ind: usize,
    /// Statements may be added before the current one.
    lift: bool,
    fresh: usize,
    /// The body needs `do`: a loop, an assignment, an early exit.
    pub effects: bool,
    /// Receivers already translated: a method chain is looked at once per link.
    seen: Vec<(*const Expr, (String, Ty))>,
    /// The `&mut` parameters, given back with the value.
    pub back: Vec<String>,
    /// An error takes them along: `Sig::keeps`.
    pub keeps: bool,
    /// The pattern is an arm: it may fail.
    refutable: bool,
    /// What the `match` at hand looks at.
    matched: Option<Expr>,
    /// The arms at hand are what an earlier test left.
    partial_arms: bool,
    /// Where `break value` puts the value of the loop around it.
    broken: Option<String>,
    /// Closures around the current one, for the layout of their bodies.
    deep: usize,
    /// Inside `return e`: the value must end the function, not only this branch.
    early: bool,
    /// Why the closure of the last generic call has no type.
    refused: Option<String>,
    /// The expressions of the current statement that wrote lines before it, by their place.
    hoisted: Vec<((usize, usize, usize, usize, String), (String, Ty))>,
    pub notes: BTreeSet<String>,
    /// The type parameters of the function.
    pub type_vars: Vec<String>,
    /// Its type parameters that stand for one type of the model.
    pub generics: std::collections::BTreeMap<String, Ty>,
    /// Its `N`, and what it is.
    pub width: Option<(String, String)>,
    /// The function gives a `&mut` place: here, the value at that place.
    pub picks: bool,
    /// Why the last guess of a type gave nothing.
    last_error: std::rc::Rc<std::cell::RefCell<Option<String>>>,
}

fn no<T>(what: impl Into<String>) -> R<T> {
    Err(what.into())
}

pub fn text<T: quote::ToTokens>(t: &T) -> String {
    let s = quote!(#t).to_string();
    s.chars().take(60).collect()
}

/// Without the redundant outer parentheses.
pub fn strip(s: &str) -> &str {
    // A `do` under parentheses ends with them.
    if !s.starts_with('(') || !s.ends_with(')') || s == "()" || s.contains("do\n") {
        return s;
    }
    let code = blanked(s);
    let mut depth = 0i32;
    for (i, c) in code.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i + 1 != code.len() {
                    return s;
                }
            }
            _ => {}
        }
    }
    // `(a, b)`, `(x : T)` and `(fun ...)` keep theirs.
    let mut depth = 0i32;
    for c in code[1..code.len() - 1].chars() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' | ':' if depth == 0 => return s,
            _ => {}
        }
    }
    &s[1..s.len() - 1]
}

/// The text with its string and character literals blanked, byte for byte.
fn blanked(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = b.to_vec();
    let mut i = 0;
    while i < b.len() {
        let end = match b[i] {
            b'"' => {
                let mut j = i + 1;
                while j < b.len() && b[j] != b'"' {
                    j += if b[j] == b'\\' { 2 } else { 1 };
                }
                Some(j)
            }
            b'\'' if i == 0 || !(b[i - 1].is_ascii_alphanumeric() || matches!(b[i - 1], b'_' | b'\'')) => {
                let mut j = i + 1;
                j += if b.get(j) == Some(&b'\\') { 2 } else { 1 };
                while j < b.len() && b[j] != b'\'' && j < i + 10 {
                    j += 1;
                }
                (b.get(j) == Some(&b'\'')).then_some(j)
            }
            _ => None,
        };
        if let Some(j) = end {
            for c in &mut out[i..(j + 1).min(b.len())] {
                *c = b'_';
            }
            i = j;
        }
        i += 1;
    }
    String::from_utf8(out).expect("a text of ASCII where it changed")
}

/// [`strip`], but for a `match`, whose arms would take the ones after it.
fn bare(s: &str) -> &str {
    let t = strip(s);
    if t.starts_with("match ") || t.starts_with("let ") || t.starts_with("if ") {
        s
    } else {
        t
    }
}

fn is_diverging(e: &Expr) -> bool {
    match e {
        Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => true,
        Expr::Block(b) => block_diverges(&b.block),
        Expr::If(i) => block_diverges(&i.then_branch) && i.else_branch.as_ref().is_some_and(|(_, e)| is_diverging(e)),
        Expr::Match(m) => !m.arms.is_empty() && m.arms.iter().all(|a| is_diverging(&a.body)),
        Expr::Macro(m) => m.mac.path.is_ident("unreachable") || m.mac.path.is_ident("panic"),
        _ => false,
    }
}

fn block_diverges(b: &Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Expr(e, _) => is_diverging(e),
        Stmt::Macro(m) => m.mac.path.is_ident("unreachable") || m.mac.path.is_ident("panic"),
        _ => false,
    })
}

/// `f.debug_struct("Name").field("a", &a).finish()` as a `write!`.
fn debug_struct(end: &syn::ExprMethodCall) -> Option<syn::ExprMacro> {
    let mut fields = Vec::new();
    let mut at = &*end.receiver;
    loop {
        let Expr::MethodCall(m) = at else { return None };
        match (m.method.to_string().as_str(), m.args.first()?) {
            ("field", Expr::Lit(syn::ExprLit { lit: Lit::Str(n), .. })) => {
                let Expr::Reference(v) = m.args.get(1)? else { return None };
                fields.push((n.value(), (*v.expr).clone()));
            }
            ("debug_struct", Expr::Lit(syn::ExprLit { lit: Lit::Str(n), .. })) => {
                fields.reverse();
                let mut parts: Vec<String> = fields.iter().map(|(n, _)| format!("{n}: {{:?}}")).collect();
                if end.method == "finish_non_exhaustive" {
                    parts.push("..".into());
                }
                let n = n.value();
                let text = if parts.is_empty() { n } else { format!("{n} {{{{ {} }}}}", parts.join(", ")) };
                let values = fields.iter().map(|(_, v)| v);
                let f = &m.receiver;
                return Some(syn::parse_quote!(write!(#f, #text, #(#values),*)));
            }
            _ => return None,
        }
        at = &m.receiver;
    }
}

impl<'a> Tr<'a> {
    pub fn new(world: &'a World<'a>, module: &[String], self_ty: Option<Id>, ret: Ty, monad: Monad) -> Self {
        Self {
            world,
            module: module.to_vec(),
            self_ty,
            ret,
            monad,
            deps: BTreeSet::new(),
            vars: vec![Vec::new()],
            lines: Vec::new(),
            ind: 1,
            lift: true,
            fresh: 0,
            effects: false,
            early: false,
            refused: None,
            hoisted: Vec::new(),
            refutable: false,
            deep: 0,
            broken: None,
            partial_arms: false,
            matched: None,
            back: Vec::new(),
            keeps: false,
            seen: Vec::new(),
            notes: BTreeSet::new(),
            picks: false,
            type_vars: Vec::new(),
            generics: std::collections::BTreeMap::new(),
            width: None,
            last_error: std::rc::Rc::default(),
        }
    }

    /// The type of the function, without what may fail.
    pub fn returned(&self) -> Ty {
        let mut t = self.ret.clone();
        while let Ty::Res(a, _) | Ty::Opt(a) = t {
            t = *a;
        }
        t
    }

    pub fn can_lift(&self) -> bool {
        self.lift
    }

    pub fn krate(&self) -> &Crate {
        self.world.krate
    }

    /// Adds a local and gives its Lean name.
    pub fn bind(&mut self, name: &str, ty: Ty) -> String {
        let plain = ident(name);
        let hidden = self.vars.iter().flatten().any(|v| v.lean == plain);
        let lean = if hidden {
            self.fresh += 1;
            format!("{}'{}", ident(name), self.fresh)
        } else {
            ident(name)
        };
        self.vars.last_mut().unwrap().push(Var { name: name.into(), lean: lean.clone(), mutable: false, ty, alias: None, inline: None, outer: false, owner: None });
        lean
    }

    pub fn set_mutable(&mut self, lean: &str) {
        if let Some(v) = self.vars.iter_mut().rev().flat_map(|s| s.iter_mut().rev()).find(|v| v.lean == lean) {
            v.mutable = true;
        }
    }

    fn var(&self, name: &str) -> Option<&Var> {
        self.vars.iter().rev().flat_map(|s| s.iter().rev()).find(|v| v.name == name)
    }

    pub fn line(&mut self, s: impl AsRef<str>) {
        self.lines.push(format!("{}{}", "  ".repeat(self.ind), s.as_ref()));
    }

    pub fn temp(&mut self) -> String {
        self.fresh += 1;
        format!("t'{}", self.fresh)
    }

    /// Runs `f` where nothing may be hoisted, and forgets what it wrote if it fails.
    pub fn pure<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.clone();
        self.lift = false;
        let r = f(self);
        if r.is_err() {
            *self = saved;
        } else {
            self.lift = saved.lift;
            self.vars = saved.vars;
        }
        r
    }

    pub fn ty(&mut self, t: &syn::Type) -> R<Ty> {
        self.world.ty_with(&self.module, self.self_ty.as_ref(), t, &self.generics)
    }

    pub fn lean_ty(&mut self, t: &Ty) -> R<String> {
        self.world.lean_ty(&self.module, t, &mut self.deps)
    }

    pub fn refer(&mut self, id: &Id) -> String {
        self.deps.insert(id.clone());
        self.world.name(&self.module, id)
    }

    // ---- literals and paths

    fn lit(&mut self, l: &Lit, want: Option<&Ty>, neg: bool) -> R<(String, Ty)> {
        let sign = if neg { "-" } else { "" };
        match l {
            Lit::Float(f) => {
                if want == Some(&Ty::F32) || f.suffix() == "f32" {
                    let v: f32 = f.base10_parse().map_err(|e| e.to_string())?;
                    return Ok((format!("({sign}{} : α)", exact(f64::from(v))), Ty::F32));
                }
                Ok((format!("({sign}{} : α)", float_text(f.base10_digits())), Ty::F))
            }
            Lit::Int(i) => {
                if i.suffix() == "f64" || matches!(want, Some(Ty::F)) && i.suffix().is_empty() {
                    return Ok((format!("({sign}{}.0 : α)", i.base10_digits()), Ty::F));
                }
                let ty = Ty::int_name(i.suffix()).unwrap_or_else(|| match want {
                    Some(t) if t.is_int() => t.clone(),
                    _ => INT,
                });
                Ok((format!("({sign}{} : Int)", i.base10_digits()), ty))
            }
            Lit::Bool(b) => Ok((b.value.to_string(), Ty::Bool)),
            Lit::Str(s) => Ok((lean_string(&s.value()), Ty::Str)),
            Lit::Char(c) => {
                let c = c.value();
                let s = match c {
                    '\'' => "\\'".to_owned(),
                    '"' => "\"".to_owned(),
                    c => {
                        let q = lean_string(&c.to_string());
                        q[1..q.len() - 1].to_owned()
                    }
                };
                Ok((format!("'{s}'"), Ty::Char))
            }
            Lit::Byte(b) => Ok((format!("({} : Int)", b.value()), Ty::Int(8, false))),
            Lit::ByteStr(b) => {
                let v: Vec<String> = b.value().iter().map(|b| format!("({b} : Int)")).collect();
                Ok((format!("#[{}]", v.join(", ")), Ty::Arr(Box::new(Ty::Int(8, false)))))
            }
            _ => no("literal"),
        }
    }

    pub fn path_segments(p: &syn::Path) -> Vec<String> {
        p.segments.iter().map(|s| s.ident.to_string()).collect()
    }

    fn std_const(segs: &[String]) -> Option<&'static str> {
        let last = segs.last()?.as_str();
        let owner = if segs.len() > 1 { segs[segs.len() - 2].as_str() } else { "" };
        Some(match (owner, last) {
            ("consts", "PI") => "(Num.pi : α)",
            ("consts", "TAU") => "(Rs.tau : α)",
            ("consts", "FRAC_PI_2") => "(Rs.fracPi2 : α)",
            ("consts", "FRAC_PI_3") => "(Rs.fracPi3 : α)",
            ("consts", "FRAC_PI_4") => "(Rs.fracPi4 : α)",
            ("consts", "FRAC_PI_6") => "(Rs.fracPi6 : α)",
            ("consts", "FRAC_PI_8") => "(Rs.fracPi8 : α)",
            ("consts", "FRAC_1_PI") => "(Rs.frac1Pi : α)",
            ("consts", "FRAC_2_PI") => "(Rs.frac2Pi : α)",
            ("consts", "SQRT_2") => "(Rs.sqrt2 : α)",
            ("consts", "FRAC_1_SQRT_2") => "(Rs.frac1Sqrt2 : α)",
            ("consts", "LN_2") => "(Rs.ln2 : α)",
            ("consts", "E") => "(Rs.eulerE : α)",
            ("f64", "INFINITY") => "(Num.infinity : α)",
            ("f64", "NEG_INFINITY") => "(-Num.infinity : α)",
            ("f64" | "f32", "NAN") => "(Num.nan : α)",
            ("f32", "INFINITY") => "(Num.infinity : α)",
            ("f32", "NEG_INFINITY") => "(-Num.infinity : α)",
            ("f64", "EPSILON") => "(Num.epsilon : α)",
            ("f64", "MAX") => "(1.7976931348623157e308 : α)",
            ("f64", "MIN") => "(-1.7976931348623157e308 : α)",
            ("f64", "MIN_POSITIVE") => "(2.2250738585072014e-308 : α)",
            _ => return None,
        })
    }

    fn path(&mut self, p: &syn::ExprPath) -> R<(String, Ty)> {
        let segs = Self::path_segments(&p.path);
        if segs.len() == 1 {
            let name = &segs[0];
            if name == "self" && self.var("self").is_none_or(|v| v.alias.is_none()) {
                let t = self.var("self").map(|v| v.ty.clone()).unwrap_or(Ty::Unknown);
                return Ok(("self".into(), t));
            }
            if let Some(v) = self.var(name).cloned() {
                if let Some(a) = v.alias {
                    return self.ex(&a.place, None);
                }
                return Ok((v.lean, v.ty));
            }
            if let Some((n, v)) = &self.width {
                if n == name {
                    return Ok((v.clone(), USIZE));
                }
            }
            if name == "None" {
                return Ok(("none".into(), Ty::Opt(Box::new(Ty::Unknown))));
            }
        }
        if let [.., o, v] = segs.as_slice() {
            if o == "Ordering" && self.krate().resolve(&self.module, &[o.clone()]).is_none() {
                let v = match v.as_str() {
                    "Less" => "Ordering.lt",
                    "Greater" => "Ordering.gt",
                    "Equal" => "Ordering.eq",
                    _ => return no("atomic"),
                };
                return Ok((v.into(), Ty::Ordering));
            }
        }
        // `PI` alone comes from `use std::f64::consts::PI`.
        let full = match self.krate().modules.get(&self.module).and_then(|m| m.uses.get(&segs[0])) {
            Some(u) if matches!(u[0].as_str(), "std" | "core") => [u.as_slice(), &segs[1..]].concat(),
            _ => segs.clone(),
        };
        if let Some(c) = Self::std_const(&full) {
            return Ok((c.into(), Ty::F));
        }
        if segs.len() == 2 {
            if let Some(Ty::Int(b, s)) = Ty::int_name(&segs[0]) {
                let (lo, hi) = Ty::bounds(b, s);
                match segs[1].as_str() {
                    "MAX" => return Ok((format!("({hi} : Int)"), Ty::Int(b, s))),
                    "MIN" => return Ok((format!("({lo} : Int)"), Ty::Int(b, s))),
                    _ => {}
                }
            }
        }
        if let [owner, name] = segs.as_slice() {
            let two = matches!(name.as_str(), "atan2" | "hypot" | "powf");
            if owner == "f64" && (two || matches!(name.as_str(), "exp" | "ln" | "sin" | "cos" | "atan" | "sinh" | "asinh" | "atanh")) {
                let (text, args) = if two { ("x y", 2) } else { ("x", 1) };
                return Ok((format!("(fun ({text} : α) => Num.{name} {text})"), Ty::Fun(vec![Ty::F; args], Box::new(Ty::F))));
            }
        }
        // A constant, a function, an enum variant or an associated constant.
        if let Some((m, n)) = self.krate().resolve(&self.module, &segs) {
            let id = Id { module: m, name: n };
            if let Some(t) = self.world.const_ty(&id) {
                let t = t?;
                let n = self.refer(&id);
                let lean = self.lean_ty(&t)?;
                return Ok((format!("({n} (α := α) : {lean})"), t));
            }
            if let Some(sig) = self.world.sig(&id) {
                let sig = sig?;
                let n = self.refer(&id);
                return Ok((format!("({n} (α := α))"), Ty::Fun(sig.args, Box::new(sig.ret))));
            }
            if self.world.is_unit_struct(&id) {
                let n = self.refer(&id);
                return Ok((format!("{n}.mk"), Ty::Named(id)));
            }
        }
        if segs.len() >= 2 {
            let (last, owner) = segs.split_last().unwrap();
            let id = self.owner(owner);
            if let Some(id) = id {
                if last == "default" && self.world.method(&id, "default").is_none() {
                    if !self.world.derives_default(&id) {
                        return no(format!("path {}", segs.join("::")));
                    }
                    let t = Ty::Named(id.clone());
                    let lt = self.lean_ty(&t)?;
                    return Ok((self.world.default_value(&id, &lt), Ty::Fun(vec![], Box::new(t))));
                }
                if self.world.is_enum(&id) && self.world.variant(&id, last).is_ok() {
                    self.refer(&id);
                    let n = self.world.name(&self.module, &id);
                    let args = self.world.variant(&id, last)?;
                    return match args {
                        Some(a) if !a.is_empty() => {
                            Ok((format!("{n}.{}", ident(last)), Ty::Fun(a, Box::new(Ty::Named(id)))))
                        }
                        _ => Ok((format!("{n}.{}", ident(last)), Ty::Named(id))),
                    };
                }
                let member = Id { module: id.module.clone(), name: format!("{}::{last}", id.name) };
                if let Some(t) = self.world.const_ty(&member) {
                    let t = t?;
                    let n = self.refer(&member);
                    let lean = self.lean_ty(&t)?;
                    return Ok((format!("({n} (α := α) : {lean})"), t));
                }
                if let Some(sig) = self.world.sig(&member) {
                    let sig = sig?;
                    let n = self.refer(&member);
                    return Ok((format!("({n} (α := α))"), Ty::Fun(sig.args, Box::new(sig.ret))));
                }
            }
        }
        if segs == ["Self"] || self.owner(&segs).is_some_and(|id| self.world.tuple_struct(&id).is_ok_and(|t| t.is_some())) {
            if let Some(id) = self.owner(&segs) {
                if let Some(ts) = self.world.tuple_struct(&id)? {
                    let n = self.refer(&id);
                    return Ok((format!("{n}.mk"), Ty::Fun(ts, Box::new(Ty::Named(id)))));
                }
            }
            if let Some(id) = self.owner(&segs).filter(|id| self.world.is_unit_struct(id)) {
                let n = self.refer(&id);
                return Ok((format!("{n}.mk"), Ty::Named(id)));
            }
        }
        if segs.len() == 2 && segs[1] == "new" {
            let empty = match segs[0].as_str() {
                "String" => Some(("(fun (_ : Unit) => \"\")", Ty::Str)),
                "Vec" => Some(("(fun (_ : Unit) => #[])", Ty::Arr(Box::new(Ty::Unknown)))),
                _ => None,
            };
            if let Some((v, t)) = empty {
                return Ok((v.to_owned(), Ty::Fun(vec![], Box::new(t))));
            }
        }
        no(format!("path {}", segs.join("::")))
    }

    pub fn owner(&self, segs: &[String]) -> Option<Id> {
        if segs.len() == 1 && segs[0] == "Self" {
            return self.self_ty.clone();
        }
        if let ([one], Some(Ty::Named(id))) = (segs, segs.first().and_then(|s| self.generics.get(s))) {
            let _ = one;
            return Some(id.clone());
        }
        let (m, n) = self.krate().resolve(&self.module, segs)?;
        Some(self.world.alias(&Id { module: m, name: n }))
    }

    // ---- expressions

    /// The value of `e`, already parenthesised.
    pub fn ex(&mut self, e: &Expr, want: Option<&Ty>) -> R<(String, Ty)> {
        if let Some((_, r)) = self.seen.iter().rev().find(|(p, _)| std::ptr::eq(*p, e)) {
            return Ok(r.clone());
        }
        if !matches!(e, Expr::Try(_) | Expr::MethodCall(_) | Expr::Call(_) | Expr::Macro(_)) {
            return self.ex_new(e, want);
        }
        // The translation of an expression may start over with a better type. What it hoisted before
        // the statement has run already and must not run twice.
        let (from, to) = (e.span().start(), e.span().end());
        let place = (from.line, from.column, to.line, to.column, text(e));
        if let Some((_, r)) = self.hoisted.iter().rev().find(|(p, _)| *p == place) {
            return Ok(r.clone());
        }
        let before = self.lines.len();
        let r = self.ex_new(e, want)?;
        if self.lines.len() > before && r.1.known() {
            self.hoisted.push((place, r.clone()));
        }
        Ok(r)
    }

    fn ex_new(&mut self, e: &Expr, want: Option<&Ty>) -> R<(String, Ty)> {
        match e {
            Expr::Lit(l) => self.lit(&l.lit, want, false),
            Expr::Paren(p) => self.ex(&p.expr, want),
            Expr::Group(p) => self.ex(&p.expr, want),
            Expr::Path(p) => self.path(p),
            Expr::Reference(r) if r.mutability.is_some() && !self.picks => no("&mut borrow"),
            Expr::Reference(r) => self.ex(&r.expr, want),
            Expr::Unary(u) => match u.op {
                UnOp::Deref(_) => self.ex(&u.expr, want),
                UnOp::Neg(_) => {
                    if let Expr::Lit(l) = &*u.expr {
                        return self.lit(&l.lit, want, true);
                    }
                    let (s, t) = self.ex(&u.expr, want)?;
                    if let Ty::Named(id) = &t {
                        return self.operator(&id.clone(), "neg", &s, "");
                    }
                    Ok((format!("(-{s})"), t))
                }
                UnOp::Not(_) => {
                    let (s, t) = self.ex(&u.expr, want)?;
                    match t {
                        Ty::Bool => Ok((format!("(!{s})"), Ty::Bool)),
                        Ty::Int(b, false) => Ok((format!("(2 ^ {b} - 1 - {s})"), t)),
                        Ty::Int(_, true) => Ok((format!("(-{s} - 1)"), t)),
                        _ => no("bitwise not"),
                    }
                }
                _ => no("unary operator"),
            },
            Expr::Binary(b) => self.binary(b, want),
            Expr::Field(f) => {
                let (s, t) = self.ex(&f.base, None)?;
                match &f.member {
                    syn::Member::Named(n) => {
                        let Ty::Named(id) = &t else { return no(format!("field {n} of an unknown type")) };
                        let ft = self.world.field_ty(id, &n.to_string())?;
                        Ok((format!("{s}.{}", ident(&n.to_string())), ft))
                    }
                    syn::Member::Unnamed(i) => match &t {
                        Ty::Tuple(ts) => {
                            let k = i.index as usize;
                            let mut s = s;
                            for _ in 0..k {
                                s = format!("{s}.2");
                            }
                            if k + 1 < ts.len() {
                                s = format!("{s}.1");
                            }
                            Ok((s, ts.get(k).cloned().unwrap_or(Ty::Unknown)))
                        }
                        Ty::Named(id) => {
                            let ft = self.world.field_ty(id, &format!("f{}", i.index))?;
                            Ok((format!("{s}.f{}", i.index), ft))
                        }
                        _ => no("tuple field of an unknown type"),
                    },
                }
            }
            Expr::Tuple(t) => {
                if t.elems.is_empty() {
                    return Ok(("()".into(), Ty::Unit));
                }
                let wants: Vec<Ty> = match want {
                    Some(Ty::Tuple(w)) if w.len() == t.elems.len() => w.clone(),
                    _ => vec![Ty::Unknown; t.elems.len()],
                };
                let mut out = Vec::new();
                let mut tys = Vec::new();
                for (e, w) in t.elems.iter().zip(&wants) {
                    let (s, ty) = self.ex(e, Some(w))?;
                    out.push(strip(&s).to_owned());
                    tys.push(ty);
                }
                Ok((format!("({})", out.join(", ")), Ty::Tuple(tys)))
            }
            Expr::Array(a) => {
                let w = want.map(Ty::elem);
                self.array(a.elems.iter(), w)
            }
            Expr::Repeat(r) => {
                let w = want.map(Ty::elem);
                let (v, t) = self.ex(&r.expr, w.as_ref())?;
                let (n, _) = self.ex(&r.len, Some(&USIZE))?;
                Ok((format!("(Array.replicate (Int.toNat {n}) {v})"), Ty::Arr(Box::new(t))))
            }
            Expr::Index(i) => {
                let (a, t) = self.ex(&i.expr, None)?;
                if let (Expr::Range(r), Ty::Str) = (&*i.index, &t) {
                    let (lo, hi) = self.str_range(&a, r)?;
                    return Ok((format!("(Rs.sliceStr {a} {lo} {hi})"), Ty::Str));
                }
                if let Expr::Range(r) = &*i.index {
                    let lo = match &r.start {
                        Some(e) => self.ex(e, Some(&USIZE))?.0,
                        None => "(0 : Int)".into(),
                    };
                    let hi = match (&r.end, &r.limits) {
                        (Some(e), syn::RangeLimits::HalfOpen(_)) => self.ex(e, Some(&USIZE))?.0,
                        (Some(e), _) => format!("({} + 1)", self.ex(e, Some(&USIZE))?.0),
                        (None, _) => format!("(Int.ofNat {a}.size)"),
                    };
                    return Ok((format!("(Rs.slice {a} {lo} {hi})"), t));
                }
                if let Ty::Map(kt, vt, _) = &t {
                    let (k, _) = self.ex(&i.index, Some(kt))?;
                    return Ok((format!("((Rs.mapGet {a} {k}).getD default)"), (**vt).clone()));
                }
                if !matches!(t, Ty::Arr(_)) {
                    return no("index of an unknown type");
                }
                let (k, kt) = self.ex(&i.index, Some(&USIZE))?;
                if matches!(kt, Ty::Tuple(_)) {
                    return Ok((format!("(Rs.slice {a} {k}.1 {k}.2)"), t));
                }
                Ok((format!("(Rs.idx {a} {k})"), t.elem()))
            }
            Expr::Cast(c) => {
                let to = self.ty(&c.ty)?;
                let (s, from) = self.ex(&c.expr, None)?;
                self.cast(s, from, to)
            }
            Expr::If(i) => self.value_if(e, i, want),
            Expr::Match(_) | Expr::Block(_) | Expr::Loop(_) => self.value_block(e, want),
            Expr::Call(c) => {
                if let Some(b) = self.inlined(e)? {
                    return self.value_block(&b, want);
                }
                if let Some(r) = self.mut_call(e, false)? {
                    return Ok(r);
                }
                if let Some(r) = self.std_call(c, want)? {
                    return Ok(r);
                }
                self.call(c, want)
            }
            Expr::MethodCall(m) => {
                if matches!(m.method.to_string().as_str(), "finish" | "finish_non_exhaustive") {
                    if let Some(w) = debug_struct(m) {
                        return self.write(&w.mac);
                    }
                }
                if let Some(r) = self.range_contains(m)? {
                    return Ok(r);
                }
                if let Some(b) = filter_with_state(m) {
                    return self.value_block(&b, want);
                }
                let hint = self.receiver_hint(m, want);
                let recv = self.ex(&m.receiver, hint.as_ref())?;
                self.seen.push((&*m.receiver, recv));
                let r = self.method_call(e, m, want);
                self.seen.pop();
                r
            }
            Expr::Try(t) => {
                if let Some(r) = self.mut_call(&t.expr, true)? {
                    return Ok(r);
                }
                let hint = want.map(|w| match self.monad {
                    Monad::Except => Ty::Res(Box::new(w.clone()), Box::new(Ty::Unknown)),
                    _ => Ty::Opt(Box::new(w.clone())),
                });
                let (s, ty) = self.ex(&t.expr, hint.as_ref())?;
                if !self.lift {
                    return no("`?` inside an expression");
                }
                self.effects = true;
                let v = self.temp();
                match (&ty, self.monad) {
                    (Ty::Res(_, from), Monad::Except) => {
                        let Ty::Res(_, to) = self.ret.clone() else { return no("`?` outside a Result") };
                        let s = self.convert_err(s, from, &to)?;
                        let s = self.failing(s);
                        self.line(format!("let {v} ← {}", strip(&s)));
                    }
                    (Ty::Opt(_), Monad::Option) => self.line(format!("let {v} ← {}", strip(&s))),
                    (Ty::Opt(_), Monad::Id) if matches!(self.ret, Ty::Opt(_)) => {
                        self.line(format!("let some {v} := {}", strip(&s)));
                        let out = self.with_back("none");
                        self.line(format!("  | return {out}"));
                    }
                    _ => return no(format!("`?` on {ty:?}").chars().take(60).collect::<String>()),
                }
                Ok((v, ty.elem()))
            }
            Expr::Struct(s) => self.strukt(s),
            Expr::Closure(c) => {
                let given = match want {
                    Some(Ty::Fun(a, _)) => a.clone(),
                    _ => vec![],
                };
                self.closure(c, &given, want)
            }
            Expr::Macro(m) => self.mac(&m.mac),
            Expr::Range(r) if matches!(want, Some(Ty::Tuple(v)) if v.len() == 2) => {
                let (Some(lo), Some(hi)) = (&r.start, &r.end) else { return no("open range") };
                let (lo, _) = self.ex(lo, Some(&USIZE))?;
                let (hi, _) = self.ex(hi, Some(&USIZE))?;
                Ok((format!("({lo}, {hi})"), Ty::Tuple(vec![USIZE, USIZE])))
            }
            Expr::Range(r) => {
                let (lo, t) = match &r.start {
                    Some(e) => self.ex(e, None)?,
                    None => return no("open range"),
                };
                let (hi, t2) = match &r.end {
                    Some(e) => self.ex(e, Some(&t))?,
                    None => return no("open range"),
                };
                if !t.is_int() {
                    return no("range of a non integer");
                }
                let hi = if matches!(r.limits, syn::RangeLimits::Closed(_)) { format!("({hi} + 1)") } else { hi };
                let t = if matches!(&**r.start.as_ref().unwrap(), Expr::Lit(_)) { t2 } else { t };
                Ok((format!("(Rs.rangeI {lo} {hi})"), Ty::Arr(Box::new(t))))
            }
            Expr::Let(_) => no("let chain"),
            other => no(format!("expression `{}`", text(other))),
        }
    }

    /// What `return` gives: the value, then the `&mut` parameters.
    pub fn with_back(&self, v: &str) -> String {
        if self.back.is_empty() {
            return strip(v).to_owned();
        }
        let mut all = if v == "()" { vec![] } else { vec![strip(v).to_owned()] };
        all.extend(self.back.iter().cloned());
        if all.len() == 1 {
            all.remove(0)
        } else {
            format!("({})", all.join(", "))
        }
    }

    /// What `parse()` must give, from what is done with it.
    fn receiver_hint(&mut self, m: &syn::ExprMethodCall, want: Option<&Ty>) -> Option<Ty> {
        if matches!(&*m.receiver, Expr::Lit(_)) {
            return Some(Ty::F);
        }
        let res = |t: Ty| Some(Ty::Res(Box::new(t), Box::new(Ty::Unknown)));
        if let (true, Some(Expr::Path(p))) = (matches!(m.method.to_string().as_str(), "and_then" | "map"), m.args.first()) {
            if matches!(&*m.receiver, Expr::MethodCall(r) if r.method == "ok") {
                let (sig, _) = self.sig_of(&Self::path_segments(&p.path))?;
                return Some(Ty::Opt(Box::new(sig.args.first()?.clone())));
            }
        }
        if !matches!(&*m.receiver, Expr::MethodCall(r) if r.method == "parse" || r.method == "ok" || r.method == "map_err") {
            return None;
        }
        match (m.method.to_string().as_str(), want) {
            ("ok", Some(Ty::Opt(t))) => res((**t).clone()),
            ("map_err" | "or_else", Some(Ty::Res(t, _))) => res((**t).clone()),
            ("ok_or" | "ok_or_else", Some(Ty::Res(t, _))) => Some(Ty::Opt(t.clone())),
            ("unwrap_or", _) => {
                let t = self.guess(&m.args[0])?;
                res(t)
            }
            ("unwrap_or_default" | "unwrap" | "expect", Some(t)) => res(t.clone()),
            _ => None,
        }
    }

    fn method_call(&mut self, e: &Expr, m: &syn::ExprMethodCall, want: Option<&Ty>) -> R<(String, Ty)> {
        if let Some(r) = self.mut_call(e, false)? {
            return Ok(r);
        }
        if let Some(r) = self.std_method(m, want)? {
            return Ok(r);
        }
        self.method(m, want)
    }

    pub fn convert_err(&mut self, s: String, from: &Ty, to: &Ty) -> R<String> {
        if from == to || !from.known() {
            return Ok(s);
        }
        if let Ty::Named(t) = to {
            if let Some(conv) = self.world.conversion(t, from) {
                if self.world.sig(&conv).is_some() {
                    let n = self.refer(&conv);
                    return Ok(format!("(Except.mapError ({n} (α := α)) {s})"));
                }
            }
        }
        no("error conversion")
    }

    fn array<'e>(&mut self, elems: impl Iterator<Item = &'e Expr>, want: Option<Ty>) -> R<(String, Ty)> {
        let mut out = Vec::new();
        let mut ty = want.unwrap_or(Ty::Unknown);
        for e in elems {
            let (s, t) = self.ex(e, Some(&ty.clone()))?;
            ty = ty.or(&t);
            out.push(strip(&s).to_owned());
        }
        let body = if out.len() > 8 {
            out.chunks(6).map(|c| c.join(", ")).collect::<Vec<_>>().join(",\n    ")
        } else {
            out.join(", ")
        };
        Ok((format!("#[{body}]"), Ty::Arr(Box::new(ty))))
    }

    pub fn cast(&mut self, s: String, from: Ty, to: Ty) -> R<(String, Ty)> {
        let out = match (&from, &to) {
            (Ty::Int(..), Ty::F) => format!("(Num.ofInt {s} : α)"),
            (Ty::F | Ty::F32, Ty::F) => s,
            (Ty::F, Ty::Int(b, g)) => {
                let (lo, hi) = Ty::bounds(*b, *g);
                format!("(Rs.satInt {lo} {hi} {s})")
            }
            (Ty::Int(b0, g0), Ty::Int(b, g)) => {
                if (b0 <= b && g0 == g) || (!g0 && *g && b0 < b) {
                    s
                } else if *g {
                    format!("(Rs.wrapI {b} {s})")
                } else {
                    format!("(Rs.wrapU {b} {s})")
                }
            }
            (Ty::Char, Ty::Int(..)) => format!("(Rs.cp {s})"),
            (Ty::F, Ty::F32) => format!("(Num.toF32 {s})"),
            (Ty::Int(..), Ty::F32) => format!("(Num.toF32 (Num.ofInt {s} : α))"),
            (Ty::Int(..), Ty::Char) => format!("(Char.ofNat {s}.toNat)"),
            (Ty::Bool, Ty::Int(..)) => format!("(if {s} then (1 : Int) else 0)"),
            (Ty::Named(id), Ty::Int(..)) if self.world.is_enum(id) => {
                let n = self.refer(id);
                format!("({n}.toIdx {s})")
            }
            _ => return no(format!("cast {from:?} to {to:?}")),
        };
        Ok((out, to))
    }

    fn binary(&mut self, b: &syn::ExprBinary, want: Option<&Ty>) -> R<(String, Ty)> {
        use BinOp::*;
        match b.op {
            Lt(_) | Le(_) | Gt(_) | Ge(_) | Eq(_) | Ne(_) | And(_) | Or(_) => {
                if let And(_) | Or(_) = b.op {
                    let (l, _) = self.ex(&b.left, Some(&Ty::Bool))?;
                    let (r, _) = match self.clone().pure_right(&b.right) {
                        Err(e) if self.lift => {
                            // The right side has an effect: only when the left asks for it.
                            let v = self.temp();
                            self.effects = true;
                            self.line(format!("let mut {v} : Bool := {}", strip(&l)));
                            let not = if matches!(b.op, And(_)) { "" } else { "¬ " };
                            self.line(format!("if {not}{v} then"));
                            self.sub(|t| {
                                let (r, _) = t.ex(&b.right, Some(&Ty::Bool)).map_err(|_| e)?;
                                t.line(format!("{v} := {}", strip(&r)));
                                Ok(())
                            })?;
                            return Ok((v, Ty::Bool));
                        }
                        _ => self.pure_right(&b.right)?,
                    };
                    let op = if matches!(b.op, And(_)) { "&&" } else { "||" };
                    return Ok((format!("({l} {op} {r})"), Ty::Bool));
                }
                Ok((format!("(decide {})", self.compare(b)?), Ty::Bool))
            }
            AddAssign(_) | SubAssign(_) | MulAssign(_) | DivAssign(_) | RemAssign(_) | BitXorAssign(_)
            | BitAndAssign(_) | BitOrAssign(_) | ShlAssign(_) | ShrAssign(_) => no("assignment inside an expression"),
            _ => {
                let (mut l, mut lt) = self.ex(&b.left, want)?;
                let (mut r, mut rt) = self.ex(&b.right, Some(&lt))?;
                if !lt.known() && rt.known() {
                    (l, lt) = self.ex(&b.left, Some(&rt))?;
                }
                if lt.is_int() && matches!(&*b.left, Expr::Lit(_)) && rt.is_int() {
                    lt = rt.clone();
                }
                if !rt.known() {
                    (r, rt) = self.ex(&b.right, Some(&lt))?;
                }
                if lt == Ty::F && rt == Ty::F {
                    let op = match b.op {
                        Add(_) => "+",
                        Sub(_) => "-",
                        Mul(_) => "*",
                        Div(_) => "/",
                        Rem(_) => return Ok((format!("(Num.rem {l} {r})"), Ty::F)),
                        _ => return no("operator on f64"),
                    };
                    return Ok((format!("({l} {op} {r})"), Ty::F));
                }
                if lt.is_int() && rt.is_int() {
                    let s = match b.op {
                        Add(_) => format!("({l} + {r})"),
                        Sub(_) => format!("({l} - {r})"),
                        Mul(_) => format!("({l} * {r})"),
                        Div(_) => format!("(Int.tdiv {l} {r})"),
                        Rem(_) => format!("(Int.tmod {l} {r})"),
                        BitAnd(_) => format!("(Rs.bitAnd {l} {r})"),
                        BitOr(_) => format!("(Rs.bitOr {l} {r})"),
                        BitXor(_) => format!("(Rs.bitXor {l} {r})"),
                        Shl(_) => format!("(Rs.shl {l} {r})"),
                        Shr(_) => format!("(Rs.shr {l} {r})"),
                        _ => return no("integer operator"),
                    };
                    return Ok((s, lt));
                }
                if lt == Ty::Bool && rt == Ty::Bool {
                    let op = match b.op {
                        BitAnd(_) => "&&",
                        BitOr(_) => "||",
                        BitXor(_) => "!=",
                        _ => return no("operator on bool"),
                    };
                    return Ok((format!("({l} {op} {r})"), Ty::Bool));
                }
                if let (Ty::Named(id), true) = (&lt, lt == rt) {
                    let name = match b.op {
                        Add(_) => "add",
                        Sub(_) => "sub",
                        Mul(_) => "mul",
                        Div(_) => "div",
                        _ => return no("operator on a type"),
                    };
                    return self.operator(&id.clone(), name, &l, &format!(" {r}"));
                }
                if let (Ty::Str, Ty::Str, Add(_) | AddAssign(_)) = (&lt, &rt, &b.op) {
                    return Ok((format!("({l} ++ {r})"), Ty::Str));
                }
                no(format!("operator on {lt:?} and {rt:?}").chars().take(70).collect::<String>())
            }
        }
    }

    /// `impl Add for T` and its like.
    fn operator(&mut self, id: &Id, name: &str, l: &str, r: &str) -> R<(String, Ty)> {
        let member = self.world.method(id, name).ok_or(format!("operator {name} on {}", id.name))?;
        let ret = self.world.sig(&member).ok_or("operator")??.ret;
        let n = self.refer(&member);
        Ok((format!("({n} (α := α) {l}{r})"), ret))
    }

    /// The constants of `f::<4>`, written after the arguments.
    fn constants(&mut self, sig: &crate::world::Sig, given: Option<&syn::AngleBracketedGenericArguments>) -> R<String> {
        if sig.consts.is_empty() {
            return Ok(String::new());
        }
        let mut out = String::new();
        for a in &given.ok_or("a constant parameter not given")?.args {
            let e: Expr = match a {
                syn::GenericArgument::Const(e) => e.clone(),
                syn::GenericArgument::Type(syn::Type::Path(p)) => {
                    Expr::Path(syn::ExprPath { attrs: vec![], qself: None, path: p.path.clone() })
                }
                _ => return no("a constant parameter"),
            };
            out.push_str(&format!(" {}", self.ex(&e, Some(&INT))?.0));
        }
        Ok(out)
    }

    /// The right side of `&&` and `||` is not always run: nothing of it may be hoisted.
    fn pure_right(&mut self, e: &Expr) -> R<(String, Ty)> {
        let was = std::mem::replace(&mut self.lift, false);
        let r = self.ex(e, Some(&Ty::Bool));
        self.lift = was;
        r
    }

    fn compare(&mut self, b: &syn::ExprBinary) -> R<String> {
        use BinOp::*;
        let (mut l, mut lt) = self.ex(&b.left, None)?;
        let (r, rt) = self.ex(&b.right, Some(&lt))?;
        if !lt.known() || (lt.is_int() && rt == Ty::F) {
            (l, lt) = self.ex(&b.left, Some(&rt))?;
        }
        let float = lt == Ty::F || rt == Ty::F;
        if let (Ty::Named(id), false) = (&lt, matches!(b.op, Eq(_) | Ne(_))) {
            if self.world.is_enum(id) {
                let n = self.refer(&id.clone());
                (l, lt) = (format!("({n}.toIdx {l})"), INT);
                let r = format!("({n}.toIdx {r})");
                return self.compare_text(b, &l, &r, &lt, false);
            }
        }
        if !float && matches!(lt, Ty::Unknown) {
            return no("comparison of unknown types");
        }
        self.compare_text(b, &l, &r, &lt, float)
    }

    pub fn compare_text(&mut self, b: &syn::ExprBinary, l: &str, r: &str, lt: &Ty, float: bool) -> R<String> {
        use BinOp::*;
        Ok(match b.op {
            Lt(_) => format!("({l} < {r})"),
            Le(_) => format!("({l} ≤ {r})"),
            Gt(_) => format!("({l} > {r})"),
            Ge(_) => format!("({l} ≥ {r})"),
            Eq(_) if float => format!("(Num.eq {l} {r})"),
            Ne(_) if float => format!("(¬ Num.eq {l} {r})"),
            Eq(_) | Ne(_) => {
                if !self.world.has_eq(lt) {
                    let e = self.eq_text(l, r, lt)?;
                    return Ok(if matches!(b.op, Eq(_)) { format!("({e} = true)") } else { format!("({e} = false)") });
                }
                let op = if matches!(b.op, Eq(_)) { "=" } else { "≠" };
                format!("({l} {op} {r})")
            }
            _ => return no("comparison"),
        })
    }

    /// `l == r` as a `Bool`, through the floats inside.
    pub fn eq_text(&mut self, l: &str, r: &str, t: &Ty) -> R<String> {
        if self.world.has_eq(t) {
            return Ok(format!("(decide ({l} = {r}))"));
        }
        Ok(match t {
            Ty::F | Ty::F32 => format!("(decide (Num.eq {l} {r}))"),
            Ty::Opt(v) => {
                let e = self.eq_text("x", "y", v)?;
                format!("(match {l}, {r} with | some x, some y => {e} | none, none => true | _, _ => false)")
            }
            Ty::Arr(v) => {
                let e = self.eq_text("x.1", "x.2", v)?;
                format!("({l}.size == {r}.size && ({l}.zip {r}).all fun x => {e})")
            }
            Ty::Tuple(ts) => {
                let mut out = Vec::new();
                for (k, t) in ts.iter().enumerate() {
                    let mut p = ".2".repeat(k);
                    if k + 1 < ts.len() {
                        p.push_str(".1");
                    }
                    out.push(self.eq_text(&format!("{l}{p}"), &format!("{r}{p}"), t)?);
                }
                format!("({})", out.join(" && "))
            }
            Ty::Named(id) => {
                let own = self.world.method(id, "eq").unwrap_or(Id { module: id.module.clone(), name: format!("{}::beq", id.name) });
                if !self.world.defs.contains_key(&own) {
                    return no("equality of a type without PartialEq");
                }
                let n = self.refer(&own);
                format!("({n} (α := α) {l} {r})")
            }
            _ => return no("equality of an unknown type"),
        })
    }

    /// A condition as a proposition: what `if` reads best.
    fn cond_apart(&mut self, e: &Expr) -> R<String> {
        self.lift = false;
        self.cond(e)
    }

    pub fn cond(&mut self, e: &Expr) -> R<String> {
        match e {
            Expr::Paren(p) => self.cond(&p.expr),
            Expr::Group(p) => self.cond(&p.expr),
            Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => Ok(format!("(¬ {})", self.cond(&u.expr)?)),
            Expr::Binary(b) => match b.op {
                BinOp::And(_) | BinOp::Or(_) => {
                    if self.lift && self.clone().cond_apart(&b.right).is_err() {
                        let (v, _) = self.ex(e, Some(&Ty::Bool))?;
                        return Ok(format!("({v} = true)"));
                    }
                    let l = self.cond(&b.left)?;
                    let was = std::mem::replace(&mut self.lift, false);
                    let r = self.cond(&b.right);
                    self.lift = was;
                    let op = if matches!(b.op, BinOp::And(_)) { "∧" } else { "∨" };
                    Ok(format!("({l} {op} {})", r?))
                }
                BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_) | BinOp::Eq(_) | BinOp::Ne(_) => {
                    self.compare(b)
                }
                _ => Ok(self.ex(e, Some(&Ty::Bool))?.0),
            },
            _ => {
                let (s, t) = self.ex(e, Some(&Ty::Bool))?;
                if t != Ty::Bool {
                    return no("condition of an unknown type");
                }
                Ok(format!("({s} = true)"))
            }
        }
    }

    fn value_if(&mut self, whole: &Expr, i: &syn::ExprIf, want: Option<&Ty>) -> R<(String, Ty)> {
        if !self.lift || calm(whole) {
            let tried = self.pure(|t| {
                if let Expr::Let(l) = &*i.cond {
                    let (s, st) = t.ex(&l.expr, None)?;
                    let Some((_, e)) = &i.else_branch else { return no("if without else") };
                    let any: Pat = syn::parse_quote!(_);
                    let mut arms = vec![Arm { pat: &l.pat, guard: None, body: Body::Block(&i.then_branch) }];
                    if !irrefutable(&l.pat) {
                        arms.push(Arm { pat: &any, guard: None, body: Body::Expr(e) });
                    }
                    let mut ty = want.cloned().unwrap_or(Ty::Unknown);
                    let out = t.pure_arms(strip(&s), &st, &arms, &mut ty)?;
                    return Ok((out, ty));
                }
                let c = t.cond(&i.cond)?;
                let (a, ta) = t.pure_block(&i.then_branch, want)?;
                let Some((_, e)) = &i.else_branch else { return no("if without else") };
                let w = ta.clone().or(want.unwrap_or(&Ty::Unknown));
                let (b, tb) = t.ex(e, Some(&w))?;
                Ok((format!("(if {} then {a} else {b})", strip(&c)), ta.or(&tb)))
            });
            if tried.is_ok() || !self.lift {
                return tried;
            }
        }
        self.value_block(whole, want)
    }

    fn pure_block(&mut self, b: &Block, want: Option<&Ty>) -> R<(String, Ty)> {
        self.vars.push(Vec::new());
        let r = self.pure_block_in(b, want);
        self.vars.pop();
        r
    }

    fn pure_block_in(&mut self, b: &Block, want: Option<&Ty>) -> R<(String, Ty)> {
        let Some((last, init)) = b.stmts.split_last() else { return Ok(("()".into(), Ty::Unit)) };
        let mut lets = Vec::new();
        for s in init {
            match s {
                Stmt::Local(l) => {
                    let Some(init) = &l.init else { return no("deferred let") };
                    if init.diverge.is_some() {
                        return no("let else inside an expression");
                    }
                    let (pat, ann) = self.typed(&l.pat)?;
                    let (v, t) = self.ex(&init.expr, ann.as_ref())?;
                    let t = ann.unwrap_or(t);
                    let (p, muts) = self.pat(&pat, &t)?;
                    if !muts.is_empty() {
                        return no("mutable local inside an expression");
                    }
                    lets.push(format!("let {p} := {}; ", strip(&v)));
                }
                Stmt::Item(syn::Item::Const(c)) => lets.push(self.local_const(c)? + "; "),
                Stmt::Item(syn::Item::Use(_)) => {}
                _ => return no("statement inside an expression"),
            }
        }
        let Stmt::Expr(e, None) = last else { return no("block without a value") };
        let (v, t) = self.ex(e, want)?;
        if lets.is_empty() {
            return Ok((v, t));
        }
        Ok((format!("({}{})", lets.concat(), strip(&v)), t))
    }

    fn typed(&mut self, p: &Pat) -> R<(Pat, Option<Ty>)> {
        Ok(match p {
            Pat::Type(t) => ((*t.pat).clone(), Some(self.ty(&t.ty)?)),
            _ => (p.clone(), None),
        })
    }

    fn local_const(&mut self, c: &syn::ItemConst) -> R<String> {
        let t = self.ty(&c.ty)?;
        let (v, _) = self.ex(&c.expr, Some(&t))?;
        let name = c.ident.to_string();
        let lt = self.lean_ty(&t)?;
        let name = self.bind(&name, t);
        Ok(format!("let {name} : {lt} := {}", strip(&v)))
    }

    /// A `match`, a block, or an `if` whose branches do more than give a value: a variable set in each.
    fn value_block(&mut self, e: &Expr, want: Option<&Ty>) -> R<(String, Ty)> {
        if let Expr::Block(b) = e {
            if !self.lift || calm(e) {
                let tried = self.pure(|t| t.pure_block(&b.block, want));
                if tried.is_ok() || !self.lift {
                    return tried;
                }
            }
        }
        if let Expr::Match(m) = e {
            if !self.lift || calm(e) {
                let tried = self.pure(|t| t.pure_match(m, want));
                if tried.is_ok() || !self.lift {
                    return tried;
                }
            }
        }
        if !self.lift {
            return no("statements inside an expression");
        }
        let mut ty = want.cloned().unwrap_or(Ty::Unknown);
        if !ty.known() {
            ty = match self.guess(e) {
                Some(t) => t,
                None => return no(match self.last_error.take() {
                    Some(why) => format!("block value: {why}"),
                    None => format!("type of a block value: {}", text(e).chars().take(70).collect::<String>()),
                }),
            };
        }
        self.effects = true;
        let v = self.temp();
        let lt = self.lean_ty(&ty)?;
        self.line(format!("let mut {v} : {lt} := default"));
        self.bind(&v, ty.clone());
        self.set_mutable(&v);
        self.stmt(e, &Dest::Set(v.clone()))?;
        Ok((v, ty))
    }

    /// The type of a block, from the first branch that says it.
    fn guess(&mut self, e: &Expr) -> Option<Ty> {
        let saved = self.clone();
        let r = self.guess_in(e);
        *self = saved;
        r.filter(Ty::known)
    }

    fn guess_in(&mut self, e: &Expr) -> Option<Ty> {
        match e {
            Expr::Paren(p) => self.guess_in(&p.expr),
            Expr::Block(b) => self.guess_block(&b.block),
            Expr::If(i) => {
                self.vars.push(Vec::new());
                if let Expr::Let(l) = &*i.cond {
                    if let Ok((_, t)) = self.ex(&l.expr, None) {
                        let _ = self.pat(&l.pat, &t);
                    }
                }
                let a = self.guess_block(&i.then_branch);
                self.vars.pop();
                if a.as_ref().is_some_and(Ty::known) {
                    return a;
                }
                merged(a, i.else_branch.as_ref().and_then(|e| self.guess_in(&e.1)))
            }
            Expr::Match(m) => {
                let (_, st) = self.ex(&m.expr, None).ok()?;
                let mut t = None;
                for a in &m.arms {
                    self.vars.push(Vec::new());
                    let _ = self.pat(&a.pat, &st);
                    let one = self.guess_in(&a.body);
                    self.vars.pop();
                    t = merged(t, one);
                    if t.as_ref().is_some_and(Ty::known) {
                        break;
                    }
                }
                t
            }
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => None,
            Expr::Loop(l) => {
                let v = broken_value(&l.body)?;
                self.search(&l.body.stmts, &|t, e| match e {
                    Expr::Break(b) => b.expr.as_ref().and_then(|v| t.guess(v)),
                    _ => None,
                })
                .or_else(|| self.guess_in(&v))
            }
            _ => match self.ex(e, None) {
                Ok((s, t)) => {
                    if !t.known() {
                        self.last_error.replace(Some(format!("{t:?} {s}").chars().take(90).collect()));
                    }
                    Some(t)
                }
                Err(why) => {
                    self.last_error.replace(Some(why));
                    None
                }
            },
        }
    }

    fn guess_block(&mut self, b: &Block) -> Option<Ty> {
        for s in &b.stmts {
            match s {
                Stmt::Local(l) => {
                    let (p, ann) = self.typed(&l.pat).ok()?;
                    let t = match (&ann, &l.init) {
                        (Some(t), _) => t.clone(),
                        (None, Some(i)) => self.ex(&i.expr, None).ok().map(|x| x.1).or_else(|| self.guess_in(&i.expr)).unwrap_or(Ty::Unknown),
                        _ => Ty::Unknown,
                    };
                    if self.pat(&p, &t).is_err() {
                        let mut names = Vec::new();
                        bound(&p, &mut names);
                        for n in names {
                            self.bind(&n, Ty::Unknown);
                        }
                    }
                }
                Stmt::Item(syn::Item::Const(c)) => {
                    let _ = self.local_const(c);
                }
                Stmt::Expr(e, None) if std::ptr::eq(s, b.stmts.last().expect("a statement")) => return self.guess_in(e),
                _ => {}
            }
        }
        None
    }

    fn pure_match(&mut self, m: &syn::ExprMatch, want: Option<&Ty>) -> R<(String, Ty)> {
        let (s, st) = self.ex(&m.expr, None)?;
        let arms: Vec<Arm> = m.arms.iter().map(|a| Arm { pat: &a.pat, guard: a.guard.as_ref().map(|g| &*g.1), body: Body::Expr(&a.body) }).collect();
        let mut ty = want.cloned().unwrap_or(Ty::Unknown);
        self.partial_arms = false;
        // Looked at again after a test: under a name no arm hides.
        if m.arms.iter().any(|a| a.guard.is_some() || special(&a.pat)) {
            let x = self.temp();
            let out = self.pure_arms(&x, &st, &arms, &mut ty)?;
            return Ok((format!("(let {x} := {}; {})", strip(&s), strip(&out)), ty));
        }
        let out = self.pure_arms(strip(&s), &st, &arms, &mut ty)?;
        Ok((out, ty))
    }

    fn pure_arms(&mut self, s: &str, st: &Ty, arms: &[Arm], ty: &mut Ty) -> R<String> {
        let Some(first) = arms.first() else { return Ok("default".into()) };
        let whole = std::mem::replace(&mut self.partial_arms, true);
        let mut taken = Vec::new();
        let plain = self.desugar(first.pat, &mut taken);
        if irrefutable(&plain) && (first.guard.is_some() || !taken.is_empty()) {
            self.vars.push(Vec::new());
            let (p, muts) = self.pat(&plain, st)?;
            if !muts.is_empty() {
                return no("mutable pattern");
            }
            let body = self.pure_tested(&taken, s, st, arms, ty)?;
            self.vars.pop();
            self.partial_arms = whole;
            return Ok(if p == "_" { body } else { format!("(let {p} := {s}; {})", strip(&body)) });
        }
        let mut out = Vec::new();
        for (k, a) in arms.iter().enumerate() {
            let mut taken = Vec::new();
            let plain = self.desugar(a.pat, &mut taken);
            let tested = a.guard.is_some() || !taken.is_empty();
            if tested && irrefutable(&plain) {
                out.push(format!("| _ => {}", self.pure_arms(s, st, &arms[k..], ty)?));
                break;
            }
            self.vars.push(Vec::new());
            let (p, muts) = self.arm(&plain, st)?;
            if !muts.is_empty() {
                return no("mutable pattern");
            }
            let v = if tested {
                self.pure_tested(&taken, s, st, &arms[k..], ty)?
            } else {
                self.pure_body(&a.body, ty)?
            };
            self.vars.pop();
            out.push(format!("| {p} => {}", bare(&v)));
            if tested {
                out.push(format!("| _ => {}", self.pure_arms(s, st, &arms[k + 1..], ty)?));
                break;
            }
            // After a failed test the arms left need not cover the type.
            if whole && k + 1 == arms.len() && !irrefutable(a.pat) {
                out.push("| _ => default".into());
            }
        }
        self.partial_arms = whole;
        Ok(format!("(match {s} with {})", out.join(" ")))
    }

    fn pure_body(&mut self, b: &Body, ty: &mut Ty) -> R<String> {
        let was = std::mem::replace(&mut self.partial_arms, false);
        let r = self.pure_body_in(b, ty);
        self.partial_arms = was;
        r
    }

    fn pure_body_in(&mut self, b: &Body, ty: &mut Ty) -> R<String> {
        let (v, t) = match b {
            Body::Expr(e) => self.ex(e, Some(&ty.clone()))?,
            Body::Block(b) => self.pure_block(b, Some(&ty.clone()))?,
            Body::Nothing => return no("arm without a value"),
        };
        *ty = ty.clone().or(&t);
        Ok(v)
    }

    fn pure_tested(&mut self, taken: &[(String, Pat)], s: &str, st: &Ty, arms: &[Arm], ty: &mut Ty) -> R<String> {
        let (mut conds, binds) = self.parts(taken)?;
        if let Some(g) = arms[0].guard {
            let g = self.cond(g)?;
            conds.push(if binds.is_empty() { g } else { format!("({binds}{g})") });
        }
        let v = self.pure_body(&arms[0].body, ty)?;
        let v = if binds.is_empty() { v } else { format!("({binds}{})", strip(&v)) };
        if conds.is_empty() {
            return Ok(v);
        }
        let scope = self.vars.pop().expect("the scope of the arm");
        let rest = self.pure_arms(s, st, &arms[1..], ty);
        self.vars.push(scope);
        let rest = rest?;
        Ok(format!("(if {} then {v} else {rest})", conds.join(" ∧ ")))
    }

    /// A pattern as a condition on `s`, with the `let`s it makes. `None`: it always matches.
    fn pat_test(&mut self, p: &Pat, s: &str, t: &Ty) -> R<(Option<String>, String)> {
        Ok(match p {
            Pat::Wild(_) => (None, String::new()),
            Pat::Paren(q) => return self.pat_test(&q.pat, s, t),
            Pat::Ident(i) if i.ident == "None" => (Some(format!("({s}.isNone = true)")), String::new()),
            Pat::Ident(i) if i.subpat.is_none() && !self.is_const_pat(&i.ident.to_string()) => {
                let n = i.ident.to_string();
                let n = self.bind(&n, t.clone());
                (None, format!("let {n} := {}; ", strip(s)))
            }
            Pat::Ident(i) if i.subpat.is_some() => {
                let n = self.bind(&i.ident.to_string(), t.clone());
                let (c, b) = self.pat_test(&i.subpat.as_ref().unwrap().1, s, t)?;
                (c, format!("let {n} := {}; {b}", strip(s)))
            }
            Pat::Path(q) if self.names_const(p) => {
                let (v, _) = self.ex(&Expr::Path(syn::ExprPath { attrs: vec![], qself: None, path: q.path.clone() }), Some(t))?;
                (Some(self.equal(s, &v, t)), String::new())
            }
            Pat::Ident(i) if i.subpat.is_none() => {
                let e: Expr = syn::parse_str(&i.ident.to_string()).map_err(|e| e.to_string())?;
                let (v, _) = self.ex(&e, Some(t))?;
                (Some(self.equal(s, &v, t)), String::new())
            }
            Pat::Lit(l) => {
                let (v, _) = self.ex(&Expr::Lit(l.clone()), Some(t))?;
                (Some(self.equal(s, &v, t)), String::new())
            }
            Pat::Range(r) => {
                let mut parts = Vec::new();
                if let Some(e) = &r.start {
                    parts.push(format!("{} ≤ {s}", self.ex(e, Some(t))?.0));
                }
                if let Some(e) = &r.end {
                    let op = if matches!(r.limits, syn::RangeLimits::HalfOpen(_)) { "<" } else { "≤" };
                    parts.push(format!("{s} {op} {}", self.ex(e, Some(t))?.0));
                }
                (Some(format!("({})", parts.join(" ∧ "))), String::new())
            }
            Pat::Reference(r) => return self.pat_test(&r.pat, s, t),
            Pat::Slice(q) => {
                let rest = q.elems.iter().position(|p| matches!(p, Pat::Rest(_)) || is_rest(p).is_some());
                let n = q.elems.len();
                let mut conds = vec![match rest {
                    Some(_) => format!("({} ≤ {s}.size)", n - 1),
                    None => format!("({s}.size = {n})"),
                }];
                let mut binds = String::new();
                for (k, p) in q.elems.iter().enumerate() {
                    if Some(k) == rest {
                        if let Some(name) = is_rest(p) {
                            let name = self.bind(&name, t.clone());
                            binds.push_str(&format!("let {name} := Rs.slice {s} {k} (Int.ofNat {s}.size - {}); ", n - 1 - k));
                        }
                        continue;
                    }
                    let at = match rest {
                        Some(r) if k > r => format!("(Rs.idx {s} (Int.ofNat {s}.size - {}))", n - k),
                        _ => format!("(Rs.idx {s} {k})"),
                    };
                    let (c, b) = self.pat_test(p, &at, &t.elem())?;
                    if let Some(c) = c {
                        conds.push(c);
                    }
                    binds.push_str(&b);
                }
                (Some(format!("({})", conds.join(" ∧ "))), binds)
            }
            Pat::Tuple(q) => {
                let Ty::Tuple(ts) = t else { return no("tuple pattern") };
                let mut conds = Vec::new();
                let mut binds = String::new();
                for (k, (p, t)) in q.elems.iter().zip(ts).enumerate() {
                    let mut at = format!("{s}{}", ".2".repeat(k));
                    if k + 1 < ts.len() {
                        at.push_str(".1");
                    }
                    let (c, b) = self.pat_test(p, &at, t)?;
                    conds.extend(c);
                    binds.push_str(&b);
                }
                let c = if conds.is_empty() { None } else { Some(format!("({})", conds.join(" ∧ "))) };
                (c, binds)
            }
            Pat::Or(o) => {
                let mut parts = Vec::new();
                for c in &o.cases {
                    match self.pat_test(c, s, t)? {
                        (Some(c), b) if b.is_empty() => parts.push(c),
                        _ => return no("or-pattern with a binding"),
                    }
                }
                (Some(format!("({})", parts.join(" ∨ "))), String::new())
            }
            _ => {
                let before = self.vars.last().map_or(0, Vec::len);
                let (q, _) = self.arm(p, t)?;
                let names: Vec<(String, Ty)> =
                    self.vars.last().map(|v| v[before..].iter().map(|v| (v.lean.clone(), v.ty.clone())).collect()).unwrap_or_default();
                let binds = if names.is_empty() {
                    String::new()
                } else {
                    let all = names.iter().map(|n| n.0.clone()).collect::<Vec<_>>().join(", ");
                    let tys = names.iter().map(|n| self.lean_ty(&n.1)).collect::<R<Vec<_>>>()?.join(" × ");
                    format!("let ({all}) := (match {} with | {q} => ({all}) | _ => default : {tys}); ", strip(s))
                };
                (Some(format!("((match {} with | {q} => true | _ => false) = true)", strip(s))), binds)
            }
        })
    }

    fn equal(&self, s: &str, v: &str, t: &Ty) -> String {
        if *t == Ty::F {
            format!("(Num.eq {s} {v})")
        } else {
            format!("({s} = {v})")
        }
    }

    fn is_const_pat(&self, name: &str) -> bool {
        name.chars().next().is_some_and(char::is_uppercase)
            && self
                .krate()
                .resolve(&self.module, &[name.to_owned()])
                .is_some_and(|(m, n)| self.world.const_ty(&Id { module: m, name: n }).is_some())
    }

    /// A pattern as Lean writes it. The names bound mutable are returned: Lean needs a `let mut` for each.
    pub fn pat(&mut self, p: &Pat, t: &Ty) -> R<(String, Vec<String>)> {
        let ways = alternatives(p);
        if ways.len() > 1 {
            let mut out = Vec::new();
            let fresh = self.fresh;
            for (k, w) in ways.iter().enumerate() {
                // Every way binds the same names.
                self.fresh = fresh;
                let kept = self.vars.clone();
                let (s, m) = self.pat_one(w, t)?;
                if !m.is_empty() {
                    return no("mutable or-pattern");
                }
                out.push(s);
                if k + 1 < ways.len() {
                    self.vars = kept;
                }
            }
            return Ok((out.join(" | "), vec![]));
        }
        self.pat_one(&ways[0], t)
    }

    /// The pattern of an arm.
    fn arm(&mut self, p: &Pat, t: &Ty) -> R<(String, Vec<String>)> {
        let was = std::mem::replace(&mut self.refutable, true);
        let r = self.pat(p, t);
        self.refutable = was;
        r
    }

    fn pat_one(&mut self, p: &Pat, t: &Ty) -> R<(String, Vec<String>)> {
        Ok(match p {
            Pat::Wild(_) | Pat::Rest(_) => ("_".into(), vec![]),
            Pat::Paren(q) => return self.pat(&q.pat, t),
            Pat::Reference(r) => return self.pat(&r.pat, t),
            Pat::Type(q) => {
                let t = self.ty(&q.ty)?;
                return self.pat(&q.pat, &t);
            }
            Pat::Ident(i) => {
                if i.subpat.is_some() {
                    return no("@ pattern");
                }
                let n = i.ident.to_string();
                if n == "None" {
                    return Ok(("none".into(), vec![]));
                }
                if self.is_const_pat(&n) {
                    return no("constant pattern");
                }
                let n = self.bind(&n, t.clone());
                (n.clone(), if i.mutability.is_some() { vec![n] } else { vec![] })
            }
            Pat::Lit(l) => {
                if *t == Ty::F {
                    return no("float pattern");
                }
                let (s, _) = self.ex(&Expr::Lit(l.clone()), Some(t))?;
                (if t.is_int() { strip_ascription(&s) } else { s }, vec![])
            }
            Pat::Tuple(q) if q.elems.iter().any(|p| matches!(p, Pat::Rest(_))) => {
                let Ty::Tuple(ts) = t else { return no("`..` in a pattern of an unknown type") };
                let at = q.elems.iter().position(|p| matches!(p, Pat::Rest(_))).expect("the rest");
                let skipped = ts.len() + 1 - q.elems.len();
                let any: Pat = syn::parse_quote!(_);
                let mut full = q.clone();
                full.elems = q.elems.iter().take(at).cloned()
                    .chain(std::iter::repeat_n(any, skipped))
                    .chain(q.elems.iter().skip(at + 1).cloned())
                    .collect();
                return self.pat_one(&Pat::Tuple(full), t);
            }
            Pat::Tuple(q) => {
                let ts = match t {
                    Ty::Tuple(ts) if ts.len() == q.elems.len() => ts.clone(),
                    _ => vec![Ty::Unknown; q.elems.len()],
                };
                let mut out = Vec::new();
                let mut muts = Vec::new();
                for (p, t) in q.elems.iter().zip(&ts) {
                    let (s, m) = self.pat(p, t)?;
                    out.push(s);
                    muts.extend(m);
                }
                (format!("({})", out.join(", ")), muts)
            }
            Pat::Or(_) => return no("or-pattern"),
            Pat::TupleStruct(q) => {
                let segs = Self::path_segments(&q.path);
                let last = segs.last().unwrap().clone();
                let (ctor, ts) = match (last.as_str(), t) {
                    ("Some", _) => ("some".to_owned(), vec![t.elem()]),
                    ("Ok", _) => (".ok".to_owned(), vec![t.elem()]),
                    ("Err", Ty::Res(_, e)) => (".error".to_owned(), vec![(**e).clone()]),
                    _ => {
                        let Some(id) = self.owner(&segs[..segs.len() - 1]) else {
                            return no("tuple struct pattern");
                        };
                        let ts = self.world.variant(&id, &last)?.unwrap_or_default();
                        let n = self.refer(&id);
                        (format!("{n}.{}", ident(&last)), ts)
                    }
                };
                let mut out = Vec::new();
                let mut muts = Vec::new();
                for (k, p) in q.elems.iter().enumerate() {
                    if matches!(p, Pat::Rest(_)) {
                        let missing = (ts.len() + 1).saturating_sub(q.elems.len());
                        out.extend(std::iter::repeat("_".to_owned()).take(missing));
                        continue;
                    }
                    let (s, m) = self.pat(p, ts.get(k).unwrap_or(&Ty::Unknown))?;
                    out.push(if s.contains(' ') && !s.starts_with('(') { format!("({s})") } else { s });
                    muts.extend(m);
                }
                (format!("{ctor} {}", out.join(" ")), muts)
            }
            Pat::Path(q) if *t == Ty::Ordering => {
                let v = match q.path.segments.last().unwrap().ident.to_string().as_str() {
                    "Less" => ".lt",
                    "Greater" => ".gt",
                    _ => ".eq",
                };
                (v.into(), vec![])
            }
            Pat::Path(q) => {
                let segs = Self::path_segments(&q.path);
                let Some(id) = self.owner(&segs[..segs.len() - 1]) else { return no("path pattern") };
                if !self.world.is_enum(&id) {
                    return no("path pattern");
                }
                let n = self.refer(&id);
                (format!("{n}.{}", ident(segs.last().unwrap())), vec![])
            }
            Pat::Slice(q) if !self.refutable => {
                let v = self.temp();
                let mut muts = Vec::new();
                for (k, p) in q.elems.iter().enumerate() {
                    if matches!(p, Pat::Rest(_)) {
                        return no("slice pattern with ..");
                    }
                    let (s, m) = self.pat(p, &t.elem())?;
                    if s != "_" {
                        muts.push(format!("={s} := Rs.idx {v} {k}"));
                    }
                    muts.extend(m);
                }
                (v, muts)
            }
            Pat::Slice(q) => {
                let mut out = Vec::new();
                let mut muts = Vec::new();
                for p in &q.elems {
                    if matches!(p, Pat::Rest(_)) || matches!(p, Pat::Ident(i) if i.subpat.is_some()) {
                        return no("slice pattern with ..");
                    }
                    let (s, m) = self.pat(p, &t.elem())?;
                    out.push(s);
                    muts.extend(m);
                }
                (format!("#[{}]", out.join(", ")), muts)
            }
            Pat::Struct(q) => {
                let segs = Self::path_segments(&q.path);
                let mut out = Vec::new();
                let mut muts = Vec::new();
                let parent = if segs.len() > 1 { self.owner(&segs[..segs.len() - 1]) } else { None };
                if let Some(id) = parent.filter(|id| self.world.is_enum(id)) {
                    let last = segs.last().unwrap();
                    let n = self.refer(&id);
                    for (field, t) in self.world.variant_fields(&id, last)? {
                        let given = q.fields.iter().find(|f| matches!(&f.member, syn::Member::Named(n) if *n == field));
                        let (s, m) = match given {
                            Some(f) => self.pat(&f.pat, &t)?,
                            None => ("_".into(), vec![]),
                        };
                        out.push(if s.contains(' ') && !s.starts_with('(') { format!("({s})") } else { s });
                        muts.extend(m);
                    }
                    return Ok((format!("{n}.{} {}", ident(last), out.join(" ")), muts));
                }
                let Some(id) = self.owner(&segs) else { return no("struct pattern") };
                for f in &q.fields {
                    let syn::Member::Named(n) = &f.member else { return no("struct pattern") };
                    let ft = self.world.field_ty(&id, &n.to_string())?;
                    let (s, m) = self.pat(&f.pat, &ft)?;
                    out.push(format!("{} := {s}", ident(&n.to_string())));
                    muts.extend(m);
                }
                self.refer(&id);
                if q.rest.is_some() {
                    out.push("..".into());
                }
                (format!("{{ {} }}", out.join(", ")), muts)
            }
            other => return no(format!("pattern `{}`", text(other))),
        })
    }

    fn strukt(&mut self, s: &syn::ExprStruct) -> R<(String, Ty)> {
        let segs = Self::path_segments(&s.path);
        let parent = if segs.len() > 1 { self.owner(&segs[..segs.len() - 1]) } else { None };
        if let Some(id) = parent.filter(|id| self.world.is_enum(id)) {
            let last = segs.last().unwrap();
            let n = self.refer(&id);
            let mut out = format!("({n}.{}", ident(last));
            for (field, t) in self.world.variant_fields(&id, last)? {
                let f = s
                    .fields
                    .iter()
                    .find(|f| matches!(&f.member, syn::Member::Named(n) if *n == field))
                    .ok_or("variant field")?;
                let (v, vt) = self.ex(&f.expr, Some(&t))?;
                out.push(' ');
                out.push_str(&self.boxed(v, &vt, &t)?);
            }
            return Ok((format!("{out})"), Ty::Named(id)));
        }
        let Some(id) = self.owner(&segs) else { return no(format!("struct {}", segs.join("::"))) };
        if self.world.is_enum(&id) || self.world.is_trait(&id) {
            return no("enum struct literal");
        }
        let t = Ty::Named(id.clone());
        let lt = self.lean_ty(&t)?;
        let mut out = Vec::new();
        for f in &s.fields {
            let n = match &f.member {
                syn::Member::Named(n) => n.to_string(),
                syn::Member::Unnamed(i) => format!("f{}", i.index),
            };
            let ft = self.world.field_ty(&id, &n)?;
            let (v, vt) = self.ex(&f.expr, Some(&ft))?;
            let v = self.boxed(v, &vt, &ft)?;
            out.push(format!("{} := {}", ident(&n), strip(&v)));
        }
        let base = match &s.rest {
            Some(e) => format!("{} with ", self.ex(e, Some(&t))?.0),
            None => String::new(),
        };
        Ok((format!("({{ {base}{} }} : {lt})", out.join(", ")), t))
    }

    /// `Box::new(x)` where a `dyn Step` is asked for.
    pub fn boxed(&mut self, s: String, have: &Ty, want: &Ty) -> R<String> {
        // `impl Into<Vec<u8>>`.
        if let (Ty::Str, Ty::Arr(t)) = (have, want) {
            if **t == Ty::Int(8, false) {
                return Ok(format!("(Rs.bytes {s})"));
            }
        }
        // `Box<dyn Error>` is its text.
        if *want == Ty::Str {
            match have {
                Ty::Unit => return Ok("\"\"".into()),
                Ty::Named(i) if i.module == ["outside"] && i.name == "IoError" => {
                    let n = self.refer(&Id { module: vec!["outside".into()], name: "IoError::to_string".into() });
                    return Ok(format!("({n} (α := α) {s})"));
                }
                Ty::Named(_) => return self.display(s, have),
                _ => {}
            }
        }
        // A constructor of `S: Step` where a constructor of a `Step` is asked for.
        if let (Ty::Fun(a, x), Ty::Fun(_, y)) = (have, want) {
            if let (Ty::Res(x, _), Ty::Res(y, _)) = (&**x, &**y) {
                if x != y && matches!(&**y, Ty::Named(w) if self.world.is_trait(w)) {
                    let to = self.boxed("r".into(), x, y)?;
                    let xs: Vec<String> = (0..a.len()).map(|k| format!("x{k}")).collect();
                    let xs = xs.join(" ");
                    return Ok(format!("(fun {xs} => ({s} {xs}).map fun r => {})", strip(&to)));
                }
            }
        }
        if let (Ty::Named(h), Ty::Named(w)) = (have, want) {
            if h != w && self.world.is_trait(w) {
                if w.name == "ProjectedBatch" {
                    self.notes.insert("the vector path is left out".into());
                    return Ok("default".into());
                }
                let id = Id { module: h.module.clone(), name: format!("{}::to{}", h.name, w.name) };
                if self.world.sig(&id).is_some() {
                    let n = self.refer(&id);
                    return Ok(format!("({n} (α := α) {s})"));
                }
                return no("a trait object outside the translation");
            }
        }
        Ok(s)
    }

    pub fn closure(&mut self, c: &syn::ExprClosure, args: &[Ty], want: Option<&Ty>) -> R<(String, Ty)> {
        // `|mut x| body`: `|x| { let mut x = x; body }`.
        let mut c = c.clone();
        let mut own: Vec<Stmt> = Vec::new();
        for p in &mut c.inputs {
            if let Pat::Ident(i) = p {
                if i.mutability.take().is_some() {
                    let n = &i.ident;
                    own.push(syn::parse_quote!(let mut #n = #n;));
                }
            }
        }
        if !own.is_empty() {
            let body = &c.body;
            *c.body = syn::parse_quote!({ #(#own)* #body });
            if let Expr::Block(b) = &mut *c.body {
                if let Some(Stmt::Expr(Expr::Block(i), None)) = b.block.stmts.last().cloned() {
                    b.block.stmts.pop();
                    b.block.stmts.extend(i.block.stmts);
                }
            }
        }
        let c = &c;
        self.pure(|t| {
            t.vars.push(Vec::new());
            let mut ps = Vec::new();
            let mut tys = Vec::new();
            for (k, p) in c.inputs.iter().enumerate() {
                let given = args.get(k).cloned().unwrap_or(Ty::Unknown);
                let (inner, ann) = t.typed(p)?;
                let ty = ann.unwrap_or(given);
                let (s, m) = t.pat(&inner, &ty)?;
                if !m.is_empty() {
                    return no("mutable closure parameter");
                }
                let lt = if ty.known() { Some(t.lean_ty(&ty)?) } else { None };
                ps.push(match lt {
                    Some(lt) => format!("({s} : {lt})"),
                    None => s,
                });
                tys.push(ty);
            }
            let want = match want {
                Some(Ty::Fun(_, r)) if r.known() => Some((**r).clone()),
                want => match (&c.output, want) {
                    (syn::ReturnType::Type(_, r), _) => Some(t.ty(r)?),
                    (_, Some(Ty::Fun(_, r))) => Some((**r).clone()),
                    _ => None,
                },
            };
            let (b, r) = t.closure_body(&c.body, want.as_ref())?;
            t.vars.pop();
            if ps.is_empty() {
                ps.push("(_ : Unit)".into());
            }
            Ok((format!("(fun {} => {})", ps.join(" "), strip(&b)), Ty::Fun(tys, Box::new(r))))
        })
    }

    /// An expression, or statements under a `do` of their own.
    fn closure_body(&mut self, body: &Expr, want: Option<&Ty>) -> R<(String, Ty)> {
        let calm = calm(body);
        if calm {
            let mut t = self.clone();
            let mut got = t.ex(body, want.filter(|w| w.known()));
            if got.is_err() && want.is_some_and(|w| !w.known()) {
                t = self.clone();
                got = t.ex(body, want);
            }
            match got {
                Ok(r) => {
                    *self = t;
                    return Ok(r);
                }
                Err(e) if !matches!(body, Expr::Block(_) | Expr::If(_) | Expr::Match(_)) && e != MUT_INSIDE => return Err(e),
                Err(_) => {}
            }
        }
        let ret = match want {
            Some(w) if w.known() => w.clone(),
            // Part of the type may come from the callee: the error of a `Result`.
            _ => {
                let own = self.guess_exit(body).unwrap_or(Ty::Unknown);
                Some(own.or(want.unwrap_or(&Ty::Unknown))).filter(Ty::known).ok_or("type of a closure")?
            }
        };
        let mut t = self.clone();
        t.lift = true;
        t.back = vec![];
        t.keeps = false;
        t.early = false;
        t.lines.clear();
        t.deep += 1;
        t.ind = self.ind + 4;
        t.monad = match &ret {
            Ty::Res(..) => Monad::Except,
            Ty::Opt(_) if tries(body) => Monad::Option,
            _ => Monad::Id,
        };
        t.ret = ret.clone();
        // Lean keeps an outer `let mut` out of reach here, as Rust does for a closure that only reads.
        for v in t.vars.iter_mut().flatten() {
            v.outer = true;
        }
        t.branch(body, &Dest::Ret)?;
        self.adopt(&t);
        let open = if t.monad == Monad::Id { "Id.run do" } else { "do" };
        Ok((format!("({open}\n{})", t.lines.join("\n")), ret))
    }

    /// The type a closure body gives, from its last value or its first `return`.
    fn guess_exit(&mut self, e: &Expr) -> Option<Ty> {
        let mut t = self.clone();
        t.lift = true;
        if let Some(own) = t.guess_in(e) {
            return Some(own);
        }
        if !tries(e) {
            return None;
        }
        // `?` leaves the closure, not the function around it.
        let (any, unknown) = (Box::new(Ty::Unknown), Box::new(Ty::Unknown));
        [(Monad::Option, Ty::Opt(any.clone())), (Monad::Except, Ty::Res(any, unknown))].into_iter().find_map(|(monad, ret)| {
            let mut t = self.clone();
            t.lift = true;
            t.monad = monad;
            t.ret = ret;
            t.guess_in(e)
        })
    }

    fn mac(&mut self, m: &syn::Macro) -> R<(String, Ty)> {
        if m.path.is_ident("cfg") {
            // The model is the Linux build.
            let t = m.tokens.to_string();
            let yes = t == "unix" || t.contains("\"linux\"");
            return Ok((yes.to_string(), Ty::Bool));
        }
        let name = m.path.segments.last().unwrap().ident.to_string();
        match name.as_str() {
            "matches" => {
                struct Args(Expr, Pat, Option<Expr>);
                impl syn::parse::Parse for Args {
                    fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
                        let e = i.parse()?;
                        i.parse::<syn::Token![,]>()?;
                        let p = Pat::parse_multi_with_leading_vert(i)?;
                        let g = if i.peek(syn::Token![if]) {
                            i.parse::<syn::Token![if]>()?;
                            Some(i.parse()?)
                        } else {
                            None
                        };
                        let _ = i.parse::<Option<syn::Token![,]>>();
                        Ok(Args(e, p, g))
                    }
                }
                let Args(e, p, g) = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
                let (s, t) = self.ex(&e, None)?;
                if g.is_none() && matches!(t, Ty::Int(..) | Ty::F | Ty::Char) {
                    self.vars.push(Vec::new());
                    let r = self.pat_test(&p, &s, &t);
                    self.vars.pop();
                    return Ok((format!("(decide {})", r?.0.unwrap_or("True".into())), Ty::Bool));
                }
                let yes: Expr = syn::parse_quote!(true);
                let not: Expr = syn::parse_quote!(false);
                let any: Pat = syn::parse_quote!(_);
                let arms = [
                    Arm { pat: &p, guard: g.as_ref(), body: Body::Expr(&yes) },
                    Arm { pat: &any, guard: None, body: Body::Expr(&not) },
                ];
                let was = std::mem::replace(&mut self.lift, false);
                let r = self.pure_arms(strip(&s), &t, &arms, &mut Ty::Bool);
                self.lift = was;
                Ok((r?, Ty::Bool))
            }
            "vec" => {
                struct Elems(Vec<Expr>, Option<Expr>);
                impl syn::parse::Parse for Elems {
                    fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
                        let mut v = Vec::new();
                        while !i.is_empty() {
                            v.push(i.parse()?);
                            if i.peek(syn::Token![;]) {
                                i.parse::<syn::Token![;]>()?;
                                return Ok(Elems(v, Some(i.parse()?)));
                            }
                            if !i.is_empty() {
                                i.parse::<syn::Token![,]>()?;
                            }
                        }
                        Ok(Elems(v, None))
                    }
                }
                let Elems(v, n) = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
                if let Some(n) = n {
                    let (v, t) = self.ex(&v[0], None)?;
                    let (n, _) = self.ex(&n, Some(&USIZE))?;
                    return Ok((format!("(Array.replicate (Int.toNat {n}) {v})"), Ty::Arr(Box::new(t))));
                }
                self.array(v.iter(), None)
            }
            "format" => self.format(m),
            "write" => self.write(m),
            "concat" => no("concat!"),
            "env" => {
                let l: syn::LitStr = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
                Ok((format!("((Rs.World.builtWith {}).getD \"\")", lean_string(&l.value())), Ty::Str))
            }
            "include_str" => {
                let l: syn::LitStr = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
                let file = &self.krate().modules[&self.module].file;
                let path = format!("{}/{}", file.rsplit_once('/').map_or("", |(d, _)| d), l.value());
                self.notes.insert("text read from the file".into());
                Ok((format!("(Rs.fromUtf8Lossy ((Rs.World.files \"{path}\").getD #[]))"), Ty::Str))
            }
            "include_bytes" => {
                let l: syn::LitStr = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
                let path = l.value().replace("../", "");
                self.notes.insert("bytes read from the file".into());
                Ok((format!("((Rs.World.files \"{path}\").getD #[])"), Ty::Arr(Box::new(Ty::Int(8, false)))))
            }
            // What a panic gives back is any value: `default`, as for `expect`.
            "unreachable" => Ok(("default".into(), Ty::Unknown)),
            _ => no(format!("macro {name}!")),
        }
    }

    pub fn args(&mut self, args: &syn::punctuated::Punctuated<Expr, syn::Token![,]>, tys: &[Ty]) -> R<String> {
        let mut out = String::new();
        for (k, a) in args.iter().enumerate() {
            let want = tys.get(k).cloned().unwrap_or(Ty::Unknown);
            if matches!(&want, Ty::Named(i) if i.name == "ProjectedBatch") {
                self.notes.insert("the vector path is left out".into());
                out.push_str(" default");
                continue;
            }
            if matches!(&want, Ty::Arr(t) if matches!(&**t, Ty::Named(i) if i.name == "ValueRef")) {
                out.push(' ');
                out.push_str(&self.sql_params(a)?);
                continue;
            }
            let a = match a {
                Expr::Reference(r) if matches!(&*r.expr, Expr::Closure(_)) => &r.expr,
                a => a,
            };
            let (s, t) = match (a, &want) {
                (Expr::Closure(c), Ty::Fun(ts, _)) => self.closure(c, &ts.clone(), Some(&want))?,
                _ => self.ex(a, Some(&want))?,
            };
            let s = self.boxed(s, &t, &want)?;
            out.push(' ');
            out.push_str(&s);
        }
        Ok(out)
    }

    fn call(&mut self, c: &syn::ExprCall, want: Option<&Ty>) -> R<(String, Ty)> {
        if let Expr::Path(p) = &*c.func {
            if let (Some(q), Some(last)) = (&p.qself, p.path.segments.last()) {
                if let (syn::Type::Array(a), "try_from") = (&*q.ty, last.ident.to_string().as_str()) {
                    let t = self.ty(&q.ty)?;
                    let (n, _) = self.ex(&a.len, Some(&USIZE))?;
                    let (s, _) = self.ex(&c.args[0], Some(&t))?;
                    let text = format!("(if Int.ofNat {s}.size = {n} then Except.ok {s} else Except.error ())");
                    return Ok((text, Ty::Res(Box::new(t), Box::new(Ty::Unit))));
                }
            }
        }
        let Expr::Path(p) = &*c.func else {
            let (f, t) = self.ex(&c.func, None)?;
            let Ty::Fun(ts, r) = t else { return no("call of a value") };
            let a = self.args(&c.args, &ts)?;
            return Ok((format!("({f}{a})"), *r));
        };
        let segs = Self::path_segments(&p.path);
        let first = c.args.first();
        let joined = segs.join("::");
        match joined.as_str() {
            "Ok" => {
                let w = want.map_or(Ty::Unknown, Ty::elem);
                let (s, t) = self.ex(first.unwrap(), Some(&w))?;
                let s = self.boxed(s, &t, &w)?;
                let e = match want {
                    Some(Ty::Res(_, e)) => (**e).clone(),
                    _ => Ty::Unknown,
                };
                return Ok((format!("(.ok {s})"), Ty::Res(Box::new(w.or(&t)), Box::new(e))));
            }
            "Err" => {
                let (v, w) = match want {
                    Some(Ty::Res(v, e)) => ((**v).clone(), (**e).clone()),
                    _ => (Ty::Unknown, Ty::Unknown),
                };
                let (s, t) = self.ex(first.unwrap(), Some(&w))?;
                return Ok((format!("(.error {s})"), Ty::Res(Box::new(v), Box::new(t))));
            }
            "Some" => {
                let w = want.map_or(Ty::Unknown, Ty::elem);
                let (s, t) = self.ex(first.unwrap(), Some(&w))?;
                let s = self.boxed(s, &t, &w)?;
                return Ok((format!("(some {s})"), Ty::Opt(Box::new(w.or(&t)))));
            }
            "Box::new" | "Arc::new" | "std::sync::Arc::new" | "Arc::from" | "std::sync::Arc::from" => {
                let (s, t) = self.ex(first.unwrap(), want)?;
                return match want {
                    Some(w) if w.known() => Ok((self.boxed(s, &t, w)?, w.clone())),
                    _ => Ok((s, t)),
                };
            }
            "bytemuck::cast" => {
                let to = match p.path.segments.last().map(|s| &s.arguments) {
                    Some(syn::PathArguments::AngleBracketed(a)) => match a.args.last() {
                        Some(syn::GenericArgument::Type(t)) => Some(self.ty(t)?),
                        _ => None,
                    },
                    _ => want.cloned(),
                };
                let (s, t) = self.ex(first.unwrap(), None)?;
                let register = Id { module: vec!["outside".into()], name: "Register".into() };
                let to = to.filter(Ty::known).ok_or("the target of a cast")?;
                return match (&t, &to) {
                    (a, b) if a == b => Ok((s, t)),
                    (Ty::Arr(_), Ty::Named(i)) if *i == register => {
                        let f = self.refer(&Id { module: register.module.clone(), name: "Register::of".into() });
                        Ok((format!("({f} (α := α) {s})"), to))
                    }
                    (Ty::Named(i), Ty::Arr(_)) if *i == register => {
                        let f = self.refer(&Id { module: register.module.clone(), name: "Register::numbers".into() });
                        Ok((format!("({f} (α := α) {s})"), to))
                    }
                    _ => no("bytemuck::cast"),
                };
            }
            "Arc::make_mut" | "std::sync::Arc::make_mut" => return self.ex(lent(first.unwrap()), want),
            "f64::from" => {
                let (s, t) = self.ex(first.unwrap(), None)?;
                return self.cast(s, t, Ty::F);
            }
            "Vec::new" | "Vec::with_capacity" => {
                return Ok(("#[]".into(), want.cloned().unwrap_or(Ty::Arr(Box::new(Ty::Unknown)))))
            }
            "f64::hypot" | "f64::atan2" | "f64::max" | "f64::min" | "f64::powf" => {
                let (a, _) = self.ex(&c.args[0], Some(&Ty::F))?;
                let (b, _) = self.ex(&c.args[1], Some(&Ty::F))?;
                return Ok((format!("(Num.{} {a} {b})", &joined[5..]), Ty::F));
            }
            "f64::abs" | "f64::sqrt" | "f64::sin" | "f64::cos" | "f64::tan" | "f64::exp" | "f64::ln" => {
                let (a, _) = self.ex(&c.args[0], Some(&Ty::F))?;
                return Ok((format!("(Num.{} {a})", &joined[5..]), Ty::F));
            }
            _ => {}
        }
        if let ([owner, f], Some(v)) = (segs.as_slice(), first) {
            match (self.generics.get(owner), f.as_str()) {
                (Some(Ty::F), "from_f64") => {
                    let (v, _) = self.ex(v, Some(&Ty::F))?;
                    let e = Ty::Named(Id { module: vec!["proj".into()], name: "ProjError".into() });
                    let lt = self.lean_ty(&e)?;
                    return Ok((format!("(Except.ok {v} : Except {lt} α)"), Ty::Res(Box::new(Ty::F), Box::new(e))));
                }
                (Some(Ty::Tuple(ts)), "from_xy") => {
                    let ts = ts.clone();
                    let (x, _) = self.ex(v, Some(&Ty::F))?;
                    let (y, _) = self.ex(&c.args[1], Some(&Ty::F))?;
                    return Ok((format!("({x}, {y})"), Ty::Tuple(ts)));
                }
                _ => {}
            }
        }
        if segs.len() == 2 {
            if let Some(to) = Ty::int_name(&segs[0]) {
                let (s, t) = self.ex(first.ok_or("integer call")?, None)?;
                let Ty::Int(b, g) = to else { unreachable!() };
                match (segs[1].as_str(), &t) {
                    ("from", Ty::Int(..)) => return Ok((s, to)),
                    ("from", Ty::Bool) => return self.cast(s, t, to),
                    ("try_from", Ty::Int(..)) => {
                        let (lo, hi) = Ty::bounds(b, g);
                        return Ok((
                            format!("(if {lo} ≤ {s} ∧ {s} ≤ {hi} then Except.ok {s} else Except.error ())"),
                            Ty::Res(Box::new(to), Box::new(Ty::Unit)),
                        ));
                    }
                    _ => {}
                }
            }
        }
        if let ([.., _, last], Some(a0)) = (segs.as_slice(), first) {
            if last == "from" {
                if let Some(id) = self.owner(&segs[..segs.len() - 1]) {
                    let (s, t) = self.ex(a0, None)?;
                    if t == Ty::Named(id.clone()) {
                        return Ok((s, t));
                    }
                    let conv = self.world.conversion(&id, &t).ok_or(format!("path {joined}"))?;
                    let n = self.refer(&conv);
                    return Ok((format!("({n} (α := α) {s})"), Ty::Named(id)));
                }
            }
        }
        // A tuple struct.
        if let Some(id) = self.owner(&segs) {
            if let Some(ts) = self.world.tuple_struct(&id)? {
                let a = self.args(&c.args, &ts)?;
                let n = self.refer(&id);
                return Ok((format!("({n}.mk{a})"), Ty::Named(id)));
            }
        }
        let (f, t) = self.path(p)?;
        let Ty::Fun(ts, r) = t else { return no(format!("call of {joined}")) };
        if p.path.get_ident().is_some_and(|i| self.var(&i.to_string()).is_some()) && c.args.iter().any(|a| self.written_through(a).is_some()) {
            return no("a callback that writes through its argument, outside `callback(&mut place)?`");
        }
        let own = segs.len() == 1 && self.var(&segs[0]).is_some();
        if !own && (ts.iter().any(Ty::has_var) || r.has_var()) {
            let m = self.settled(&c.args, &ts, &r, want);
            let ts: Vec<Ty> = ts.iter().map(|t| t.subst(&m)).collect();
            let a = self.args(&c.args, &ts)?;
            let r = r.subst(&m);
            if !r.known() {
                return no(self.refused.take().map_or(format!("type argument of {joined}"), |why| format!("closure of {joined}: {why}")));
            }
            let lt = self.lean_ty(&r)?;
            return Ok((format!("({f}{a} : {lt})"), r));
        }
        let a = self.args(&c.args, &ts)?;
        if ts.is_empty() {
            let local = segs.len() == 1 && self.var(&segs[0]).is_some();
            return Ok((if local { format!("({f} ())") } else { f }, *r));
        }
        Ok((format!("({f}{a})"), *r))
    }

    /// The type parameters of a call, from what is asked of it and from its arguments.
    fn settled(
        &mut self,
        args: &syn::punctuated::Punctuated<Expr, syn::Token![,]>,
        ts: &[Ty],
        r: &Ty,
        want: Option<&Ty>,
    ) -> std::collections::BTreeMap<String, Ty> {
        let mut m = std::collections::BTreeMap::new();
        if let Some(w) = want {
            r.unify(w, &mut m);
        }
        let plain = |a: &Expr| matches!(a, Expr::Closure(_)) || matches!(a, Expr::Reference(r) if matches!(&*r.expr, Expr::Closure(_)));
        for (a, t) in args.iter().zip(ts) {
            if !plain(a) {
                if let Some(have) = self.guess(a) {
                    t.unify(&have, &mut m);
                }
            }
        }
        for (a, t) in args.iter().zip(ts) {
            if let (Expr::Closure(q), Ty::Fun(ps, back)) = (lent_ref(a), t) {
                let ps: Vec<Ty> = ps.iter().map(|t| t.subst(&m)).collect();
                let part = Ty::Fun(ps.clone(), Box::new(back.subst(&m)));
                match self.clone().closure(q, &ps, Some(&part)) {
                    Ok((_, Ty::Fun(_, have))) => {
                        back.unify(&have, &mut m);
                    }
                    Ok(_) => {}
                    Err(why) => self.refused = Some(why),
                }
            }
        }
        m
    }

    fn sig_of(&self, segs: &[String]) -> Option<(crate::world::Sig, Id)> {
        if let Some((m, n)) = self.krate().resolve(&self.module, segs) {
            let id = Id { module: m, name: n };
            return self.world.sig(&id)?.ok().map(|s| (s, id));
        }
        let (last, owner) = segs.split_last()?;
        let o = self.owner(owner)?;
        let id = Id { module: o.module.clone(), name: format!("{}::{last}", o.name) };
        self.world.sig(&id)?.ok().map(|s| (s, id))
    }

    fn method(&mut self, m: &syn::ExprMethodCall, want: Option<&Ty>) -> R<(String, Ty)> {
        let name = m.method.to_string();
        if name == "with_batch" {
            self.notes.insert("the vector path is left out".into());
            return self.ex(&m.receiver, want);
        }
        // `1.0_f64.max(x)`, and a bare literal before a float method.
        let hint = matches!(&*m.receiver, Expr::Lit(_)).then_some(Ty::F);
        let (s, t) = self.ex(&m.receiver, hint.as_ref())?;
        let n = m.args.len();
        if matches!(
            name.as_str(),
            "clone" | "to_owned" | "as_ref" | "as_slice" | "copied" | "cloned" | "iter" | "into_iter" | "to_vec" | "as_deref"
                | "as_str" | "as_mut" | "borrow" | "to_string" | "into_boxed_slice" | "by_ref"
        ) && n == 0
            && !matches!(&t, Ty::Named(id) if name != "clone" && self.world.method(id, &name).is_some())
        {
            if name == "to_string" && t != Ty::Str {
                return no("to_string");
            }
            return Ok((s, t));
        }
        if name == "collect" {
            return Ok((s, if matches!(t, Ty::Arr(_)) { t } else { return no("collect") }));
        }
        if name == "into" && n == 0 {
            return match want {
                Some(w) if *w == t => Ok((s, t)),
                Some(Ty::Str) => Ok((s, t)),
                Some(Ty::F) if t.is_int() => self.cast(s, t, Ty::F),
                Some(Ty::Named(id)) => {
                    let conv = self.world.conversion(id, &t).ok_or("into()")?;
                    let n = self.refer(&conv);
                    Ok((format!("({n} (α := α) {s})"), Ty::Named(id.clone())))
                }
                _ => no("into()"),
            };
        }
        if name == "optional" && n == 0 && matches!(&t, Ty::Res(_, e) if matches!(&**e, Ty::Named(i) if i.name == "SqlError")) {
            let Ty::Res(v, e) = t else { unreachable!() };
            let f = self.refer(&Id { module: vec!["outside".into()], name: "optional".into() });
            return Ok((format!("({f} (α := α) {s})"), Ty::Res(Box::new(Ty::Opt(v)), e)));
        }
        if name == "get" && matches!(&t, Ty::Named(i) if i.name == "Row" && i.module == ["outside"]) {
            let given = match &m.turbofish {
                Some(g) => match g.args.last() {
                    Some(syn::GenericArgument::Type(t)) => Some(self.ty(t)?),
                    _ => None,
                },
                None => want.map(Ty::elem),
            };
            let given = given.filter(Ty::known).ok_or("the type of a column")?;
            let (base, opt) = match &given {
                Ty::Opt(t) => ((**t).clone(), "_opt"),
                t => (t.clone(), ""),
            };
            let kind = match &base {
                Ty::Str => "text",
                Ty::Int(..) => "int",
                Ty::F => "real",
                Ty::Arr(_) => "bytes",
                _ => return no("the type of a column"),
            };
            let f = self.refer(&Id { module: vec!["outside".into()], name: format!("Row::get_{kind}{opt}") });
            let (k, _) = self.ex(&m.args[0], Some(&USIZE))?;
            let e = Ty::Named(Id { module: vec!["outside".into()], name: "SqlError".into() });
            return Ok((format!("({f} (α := α) {s} {k})"), Ty::Res(Box::new(given), Box::new(e))));
        }
        if let ("into_f64", 0, Ty::F) = (name.as_str(), n, &t) {
            let e = Ty::Named(Id { module: vec!["proj".into()], name: "ProjError".into() });
            let lt = self.lean_ty(&e)?;
            return Ok((format!("(Except.ok {s} : Except {lt} α)"), Ty::Res(Box::new(Ty::F), Box::new(e))));
        }
        if let ("x" | "y", 0, Ty::Tuple(ts)) = (name.as_str(), n, &t) {
            if ts[..] == [Ty::F, Ty::F] {
                return Ok((format!("{s}.{}", if name == "x" { 1 } else { 2 }), Ty::F));
            }
        }
        match &t {
            Ty::F | Ty::F32 => self.float_method(m, s),
            Ty::Int(b, g) => {
                let (b, g) = (*b, *g);
                self.int_method(m, s, b, g)
            }
            Ty::Opt(_) | Ty::Res(..) => self.option_method(m, s, t, want),
            Ty::Arr(_) => self.array_method(m, s, t),
            Ty::Bool if name == "then_some" => {
                let (a, at) = self.ex(&m.args[0], None)?;
                Ok((format!("(if {s} then some {a} else none)"), Ty::Opt(Box::new(at))))
            }
            Ty::Bool if name == "then" => {
                let Expr::Closure(c) = &m.args[0] else { return no("then") };
                let (a, at) = self.pure(|t| t.ex(&c.body, None))?;
                Ok((format!("(if {s} then some {a} else none)"), Ty::Opt(Box::new(at))))
            }
            Ty::Str => match (name.as_str(), n) {
                ("is_empty", 0) => Ok((format!("({s}.isEmpty)"), Ty::Bool)),
                ("starts_with", 1) => {
                    let (a, _) = self.ex(&m.args[0], None)?;
                    Ok((format!("({s}.startsWith {a})"), Ty::Bool))
                }
                _ => no(format!("string method {name}")),
            },
            Ty::Named(id) => {
                let id = id.clone();
                if self.world.is_trait(&id) {
                    let sig = self.world.callee(&id, &name).ok_or(format!("method {}::{name}", id.name))??;
                    if !sig.muts.is_empty() {
                        return no("call with &mut inside an expression");
                    }
                    let a = self.args(&m.args, &sig.args[1..])?;
                    return Ok((if a.is_empty() { format!("{s}.{}", ident(&name)) } else { format!("({s}.{}{a})", ident(&name)) }, sig.ret));
                }
                let member = self.world.method(&id, &name).ok_or(format!("method {}::{name}", id.name))?;
                let sig = self.world.sig(&member).ok_or(format!("method {}::{name}", id.name))??;
                if !sig.muts.is_empty() {
                    return no("call with &mut inside an expression");
                }
                let nm = self.refer(&member);
                if !sig.vars.is_empty() && self.self_ty.as_ref() != Some(&id) || sig.vars.iter().any(|v| !self.type_vars.contains(v)) {
                    let map = self.settled(&m.args, &sig.args[1..], &sig.ret, want);
                    let ts: Vec<Ty> = sig.args[1..].iter().map(|t| t.subst(&map)).collect();
                    let r = sig.ret.subst(&map);
                    if !r.known() {
                        return no(self.refused.take().map_or(format!("type argument of method {name}"), |why| format!("closure of {name}: {why}")));
                    }
                    let a = self.args(&m.args, &ts)?;
                    let lt = self.lean_ty(&r)?;
                    return Ok((format!("({nm} (α := α) {s}{a} : {lt})"), r));
                }
                let a = self.args(&m.args, &sig.args[1..])?;
                let c = self.constants(&sig, m.turbofish.as_ref())?;
                Ok((format!("({nm} (α := α) {s}{a}{c})"), sig.ret))
            }
            _ => no(format!("method {name} of an unknown type")),
        }
    }

    fn float_method(&mut self, m: &syn::ExprMethodCall, s: String) -> R<(String, Ty)> {
        let name = m.method.to_string();
        let one = match name.as_str() {
            "sqrt" | "cbrt" | "exp" | "ln" | "log10" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "sinh"
            | "cosh" | "tanh" | "asinh" | "acosh" | "atanh" | "abs" | "floor" | "ceil" | "round" | "trunc" | "signum" => {
                Some(name.as_str())
            }
            "exp_m1" => Some("expM1"),
            "ln_1p" => Some("ln1p"),
            _ => None,
        };
        if let Some(f) = one {
            return Ok((format!("(Num.{f} {s})"), Ty::F));
        }
        let flag = match name.as_str() {
            "is_nan" => Some("isNan"),
            "is_finite" => Some("isFinite"),
            "is_infinite" => Some("isInfinite"),
            "is_sign_negative" => Some("isSignNegative"),
            _ => None,
        };
        if let Some(f) = flag {
            return Ok((format!("(Num.{f} {s})"), Ty::Bool));
        }
        match name.as_str() {
            "is_sign_positive" => return Ok((format!("(!(Num.isSignNegative {s}))"), Ty::Bool)),
            "to_bits" => return Ok((format!("(Num.toBits {s})"), Ty::Int(64, false))),
            "recip" => return Ok((format!("((1.0 : α) / {s})"), Ty::F)),
            "fract" => return Ok((format!("({s} - Num.trunc {s})"), Ty::F)),
            "sin_cos" => return Ok((format!("(Num.sin {s}, Num.cos {s})"), Ty::Tuple(vec![Ty::F, Ty::F]))),
            "to_radians" => return Ok((format!("(Rs.toRadians {s})"), Ty::F)),
            "to_degrees" => return Ok((format!("(Rs.toDegrees {s})"), Ty::F)),
            "powi" => {
                let (a, _) = self.ex(&m.args[0], Some(&INT))?;
                return Ok((format!("(Num.powi {s} {a})"), Ty::F));
            }
            _ => {}
        }
        let mut args = Vec::new();
        for a in &m.args {
            let (a, t) = self.ex(a, Some(&Ty::F))?;
            if t != Ty::F {
                return no(format!("argument of {name}"));
            }
            args.push(a);
        }
        let f = match (name.as_str(), args.len()) {
            ("atan2" | "hypot" | "powf" | "max" | "min" | "copysign", 1) => name.clone(),
            ("rem_euclid", 1) => return Ok((format!("(Rs.remEuclid {s} {})", args[0]), Ty::F)),
            ("mul_add", 2) => return Ok((format!("(Num.fma {s} {} {})", args[0], args[1]), Ty::F)),
            ("clamp", 2) => return Ok((format!("(Rs.clampF {s} {} {})", args[0], args[1]), Ty::F)),
            _ => return no(format!("f64::{name}")),
        };
        Ok((format!("(Num.{f} {s} {})", args[0]), Ty::F))
    }

    pub fn int_method(&mut self, m: &syn::ExprMethodCall, s: String, b: u32, g: bool) -> R<(String, Ty)> {
        let name = m.method.to_string();
        let t = Ty::Int(b, g);
        let mut args = Vec::new();
        for a in &m.args {
            args.push(self.ex(a, Some(&t))?.0);
        }
        let (lo, hi) = Ty::bounds(b, g);
        let s = match (name.as_str(), args.as_slice()) {
            ("abs" | "unsigned_abs", []) => format!("(Int.ofNat {s}.natAbs)"),
            ("min", [a]) => format!("(Rs.imin {s} {a})"),
            ("max", [a]) => format!("(Rs.imax {s} {a})"),
            ("pow", [a]) => format!("({s} ^ {a}.toNat)"),
            ("rem_euclid", [a]) => format!("(Int.emod {s} {a})"),
            ("div_euclid", [a]) => format!("(Int.ediv {s} {a})"),
            ("clamp", [a, c]) => format!("(Rs.imax {a} (Rs.imin {s} {c}))"),
            ("saturating_sub", [a]) => format!("(Rs.imax {lo} (Rs.imin {hi} ({s} - {a})))"),
            ("saturating_add", [a]) => format!("(Rs.imax {lo} (Rs.imin {hi} ({s} + {a})))"),
            ("signum", []) => format!("{s}.sign"),
            ("is_multiple_of", [a]) => return Ok((format!("(decide (Int.emod {s} {a} = 0))"), Ty::Bool)),
            ("checked_sub", [a]) | ("checked_add", [a]) | ("checked_mul", [a]) => {
                let op = match name.as_str() {
                    "checked_sub" => "-",
                    "checked_add" => "+",
                    _ => "*",
                };
                return Ok((
                    format!("(Rs.checkedI {lo} {hi} ({s} {op} {a}))"),
                    Ty::Opt(Box::new(t)),
                ));
            }
            _ => return no(format!("integer method {name}")),
        };
        Ok((s, t))
    }

    pub fn option_method(&mut self, m: &syn::ExprMethodCall, s: String, t: Ty, _want: Option<&Ty>) -> R<(String, Ty)> {
        let name = m.method.to_string();
        let v = t.elem();
        let res = matches!(t, Ty::Res(..));
        let err = match &t {
            Ty::Res(_, e) => (**e).clone(),
            _ => Ty::Unknown,
        };
        let opt = if res { format!("{s}.toOption") } else { s.clone() };
        let a0 = m.args.first();
        match name.as_str() {
            "get_or_init" if !res => {
                let (f, r) = self.fun(a0.unwrap(), &[])?;
                let call = format!("({f} ())");
                Ok((format!("({s}.getD {call})"), v.or(&r)))
            }
            "get" if !res && m.args.is_empty() => Ok((s, t)),
            "is_some" => Ok((format!("{s}.isSome"), Ty::Bool)),
            "err" if res => Ok((format!("(Rs.errOf {s})"), Ty::Opt(Box::new(err)))),
            "is_none" => Ok((format!("{s}.isNone"), Ty::Bool)),
            "is_ok" => Ok((format!("{opt}.isSome"), Ty::Bool)),
            "is_err" => Ok((format!("{opt}.isNone"), Ty::Bool)),
            "ok" if res => Ok((opt, Ty::Opt(Box::new(v)))),
            "unwrap_or" => {
                let (a, at) = self.ex(a0.unwrap(), Some(&v))?;
                Ok((format!("({opt}.getD {a})"), v.or(&at)))
            }
            "unwrap_or_default" => Ok((format!("({opt}.getD default)"), v)),
            "unwrap" | "expect" => {
                self.notes.insert("panic".into());
                Ok((format!("({opt}.getD default)"), v))
            }
            "unwrap_or_else" if text(a0.unwrap()).replace(' ', "").contains("into_inner") => Ok((format!("({opt}.getD default)"), v)),
            "unwrap_or_else" => {
                let Expr::Closure(c) = a0.unwrap() else {
                    if let Expr::Path(p) = a0.unwrap() {
                        let call: Expr = syn::parse_quote!(#p());
                        let (f, _) = self.ex(&call, Some(&v))?;
                        return Ok((format!("({opt}.getD {f})"), v));
                    }
                    return no("unwrap_or_else");
                };
                if res && c.inputs.iter().any(|p| !matches!(p, Pat::Wild(_))) {
                    let (f, _) = self.closure(c, &[err], Some(&Ty::Fun(vec![], Box::new(v.clone()))))?;
                    return Ok((format!("(Rs.orElseE {s} {f})"), v));
                }
                let (a, _) = self.pure(|t| t.closure_body(&c.body, Some(&v)))?;
                Ok((format!("({opt}.getD {a})"), v))
            }
            "transpose" => match (&t, &v) {
                (Ty::Opt(_), Ty::Res(a, e)) => {
                    Ok((format!("(Rs.transposeO {s})"), Ty::Res(Box::new(Ty::Opt(a.clone())), e.clone())))
                }
                (Ty::Res(_, e), Ty::Opt(a)) => {
                    Ok((format!("(Rs.transposeR {s})"), Ty::Opt(Box::new(Ty::Res(a.clone(), e.clone())))))
                }
                _ => no("transpose"),
            },
            "map" => {
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                let t = if res { Ty::Res(Box::new(r), Box::new(err)) } else { Ty::Opt(Box::new(r)) };
                Ok((format!("({}.map {f} {s})", if res { "Except" } else { "Option" }), t))
            }
            "map_or" => {
                let (f, r) = self.fun(&m.args[1], &[v])?;
                let (d, _) = self.ex(a0.unwrap(), Some(&r))?;
                Ok((format!("((Option.map {f} {opt}).getD {d})"), r))
            }
            "is_some_and" | "is_ok_and" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v])?;
                Ok((format!("((Option.map {f} {opt}).getD false)"), Ty::Bool))
            }
            // What it looks at is not changed.
            "inspect" => Ok((s, t)),
            "and_then" => {
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                Ok((format!("({s}.bind {f})"), r))
            }
            "or" if res => {
                let (a, at) = self.ex(a0.unwrap(), Some(&t))?;
                Ok((format!("(Rs.orE {s} {a})"), t.or(&at)))
            }
            "or" if !res => {
                let (a, at) = self.ex(a0.unwrap(), Some(&t))?;
                Ok((format!("({s}.or {a})"), t.or(&at)))
            }
            "or_else" if !res => {
                let Expr::Closure(c) = a0.unwrap() else {
                    let (f, at) = self.fun(a0.unwrap(), &[])?;
                    return Ok((format!("({s}.or ({f} ()))"), t.or(&at)));
                };
                let (a, at) = self.pure(|x| x.closure_body(&c.body, Some(&t)))?;
                Ok((format!("({s}.or {a})"), t.or(&at)))
            }
            "filter" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v])?;
                Ok((format!("({s}.filter {f})"), t))
            }
            "ok_or" | "ok_or_else" => {
                let (e, et) = match a0.unwrap() {
                    Expr::Closure(c) => self.pure(|t| t.closure_body(&c.body, None))?,
                    e if name == "ok_or_else" => {
                        let (f, r) = self.fun(e, &[])?;
                        (format!("({f} ())"), r)
                    }
                    e => self.ex(e, None)?,
                };
                Ok((format!("(Rs.okOr {s} {e})"), Ty::Res(Box::new(v), Box::new(et))))
            }
            "map_err" => {
                let a = a0.unwrap();
                if matches!(text(a).as_str(), "Into :: into" | "From :: from") {
                    let Ty::Res(_, to) = self.ret.clone() else { return no("map_err(Into::into)") };
                    let s = self.convert_err(s, &err, &to)?;
                    return Ok((s, Ty::Res(Box::new(v), to)));
                }
                let (f, r) = self.fun(a, &[err])?;
                Ok((format!("(Except.mapError {f} {s})"), Ty::Res(Box::new(v), Box::new(r))))
            }
            _ => no(format!("Option/Result method {name}")),
        }
    }

    /// A function argument: a closure, or the name of a function.
    pub fn fun(&mut self, e: &Expr, args: &[Ty]) -> R<(String, Ty)> {
        self.fun_to(e, args, None)
    }

    /// A predicate.
    pub fn test_fun(&mut self, e: &Expr, args: &[Ty]) -> R<(String, Ty)> {
        self.fun_to(e, args, Some(&Ty::Fun(vec![], Box::new(Ty::Bool))))
    }

    pub fn fun_to(&mut self, e: &Expr, args: &[Ty], want: Option<&Ty>) -> R<(String, Ty)> {
        if let Expr::Closure(c) = e {
            let (s, t) = self.closure(c, args, want)?;
            let Ty::Fun(_, r) = t else { unreachable!() };
            return Ok((s, *r));
        }
        if let Expr::Path(p) = e {
            let segs = Self::path_segments(&p.path);
            if p.qself.is_some() && matches!(segs.last().map(String::as_str), Some("to_vec" | "to_owned" | "clone" | "len")) {
                let len = segs.last().is_some_and(|s| s == "len");
                return Ok(if len { ("(fun x => Int.ofNat x.size)".into(), USIZE) } else { ("(fun x => x)".into(), args[0].clone()) });
            }
            if segs == ["Some"] {
                return Ok(("some".into(), Ty::Opt(Box::new(args[0].clone()))));
            }
            if args.is_empty() && self.var(segs.last().expect("a name")).is_none() {
                if let Some((sig, id)) = self.sig_of(&segs) {
                    if sig.args.is_empty() {
                        let n = self.refer(&id);
                        return Ok((format!("(fun (_ : Unit) => {n} (α := α))"), sig.ret));
                    }
                }
            }
            if let [.., o, n] = segs.as_slice() {
                if n == "from" && matches!(o.as_str(), "OsString" | "PathBuf" | "String" | "Path") && args.first() == Some(&Ty::Str) {
                    return Ok(("(fun x => x)".into(), Ty::Str));
                }
                if n == "from" && o == "char" && args.first().is_some_and(Ty::is_int) {
                    return Ok(("(fun x => Char.ofNat (Int.toNat x))".into(), Ty::Char));
                }
                if n == "from" && Ty::int_name(o).is_some() && args.first().is_some_and(Ty::is_int) {
                    return Ok(("(fun x => x)".into(), Ty::int_name(o).expect("an integer")));
                }
                if n == "new" && matches!(o.as_str(), "Arc" | "Rc" | "Box" | "Mutex" | "RwLock") {
                    return Ok(("(fun x => x)".into(), args[0].clone()));
                }
                if n == "from" && o == "f64" && args.first().is_some_and(|t| t.is_int() || matches!(t, Ty::F32)) {
                    let (s, t) = self.cast("x".into(), args[0].clone(), Ty::F)?;
                    return Ok((format!("(fun x => {s})"), t));
                }
                if n == "from" {
                    if let Some(id) = self.owner(&segs[..segs.len() - 1]) {
                        if args.first() == Some(&Ty::Named(id.clone())) {
                            return Ok(("(fun x => x)".into(), args[0].clone()));
                        }
                        if let Some(conv) = args.first().and_then(|a| self.world.conversion(&id, a)) {
                            let n = self.refer(&conv);
                            return Ok((format!("({n} (α := α))"), Ty::Named(id)));
                        }
                    }
                }
            }
            if segs == ["Ok"] {
                return Ok((".ok".into(), Ty::Res(Box::new(args[0].clone()), Box::new(Ty::Unknown))));
            }
            if self.sig_of(&segs).is_none() {
                if let Some(r) = self.method_value(&segs, args)? {
                    return Ok(r);
                }
            }
            if segs.len() == 2 && segs[0] == "f64" {
                let f = match segs[1].as_str() {
                    "to_radians" => "Rs.toRadians".to_owned(),
                    "to_degrees" => "Rs.toDegrees".to_owned(),
                    "abs" | "sin" | "cos" | "sqrt" | "exp" | "ln" | "atan" | "sinh" | "asinh" | "atanh" | "atan2" | "hypot" | "powf" => format!("Num.{}", segs[1]),
                    _ => return no("function value"),
                };
                return Ok((f, Ty::F));
            }
        }
        let (s, t) = self.ex(e, None)?;
        match t {
            // `impl Display` is a text.
            Ty::Fun(ts, r) if ts.first() == Some(&Ty::Str) && matches!(args, [Ty::Named(_)]) => {
                let shown = self.display("x".into(), &args[0])?;
                Ok((format!("(fun x => {s} {shown})"), *r))
            }
            Ty::Fun(_, r) => Ok((s, *r)),
            _ => no("function value"),
        }
    }

    pub fn array_method(&mut self, m: &syn::ExprMethodCall, s: String, t: Ty) -> R<(String, Ty)> {
        let name = m.method.to_string();
        let v = t.elem();
        let a0 = m.args.first();
        let arr = |t: Ty| Ty::Arr(Box::new(t));
        match name.as_str() {
            "len" | "count" => Ok((format!("(Int.ofNat {s}.size)"), USIZE)),
            "is_empty" => Ok((format!("{s}.isEmpty"), Ty::Bool)),
            "rev" => Ok((format!("{s}.reverse"), t)),
            "enumerate" => Ok((
                format!("({s}.mapIdx fun k x => ((k : Int), x))"),
                arr(Ty::Tuple(vec![USIZE, v])),
            )),
            "zip" => {
                let (b, bt) = self.ex(a0.unwrap(), None)?;
                Ok((format!("({s}.zip {b})"), arr(Ty::Tuple(vec![v, bt.elem()]))))
            }
            "chain" => {
                let (b, bt) = self.ex(a0.unwrap(), Some(&t))?;
                let b = if matches!(bt, Ty::Opt(_)) { format!("{b}.toArray") } else { b };
                Ok((format!("({s} ++ {b})"), t))
            }
            "map" => {
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                Ok((format!("({s}.map {f})"), arr(r)))
            }
            "filter" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v])?;
                Ok((format!("({s}.filter {f})"), t))
            }
            "any" | "all" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v])?;
                Ok((format!("({s}.{name} {f})"), Ty::Bool))
            }
            "find" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v.clone()])?;
                Ok((format!("({s}.find? {f})"), Ty::Opt(Box::new(v))))
            }
            "position" => {
                let (f, _) = self.test_fun(a0.unwrap(), &[v])?;
                Ok((format!("(({s}.findIdx? {f}).map Int.ofNat)"), Ty::Opt(Box::new(USIZE))))
            }
            "contains" => {
                let (a, _) = self.ex(a0.unwrap(), Some(&v))?;
                if !self.world.has_eq(&v) {
                    return no("contains on floats");
                }
                Ok((format!("({s}.contains {a})"), Ty::Bool))
            }
            "fold" => {
                let (i, it) = self.ex(a0.unwrap(), None)?;
                let (f, _) = self.fun(&m.args[1], &[it.clone(), v])?;
                Ok((format!("({s}.foldl {f} {i})"), it))
            }
            "sum" if v == Ty::F => Ok((format!("(Rs.sumF {s})"), Ty::F)),
            "skip" => {
                let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                Ok((format!("(Rs.slice {s} {a} (Int.ofNat {s}.size))"), t))
            }
            "take" => {
                let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                Ok((format!("(Rs.slice {s} 0 {a})"), t))
            }
            "windows" => {
                let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                Ok((format!("(Rs.windowsA {s} {a})"), arr(t)))
            }
            "chunks_exact" => {
                let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                Ok((format!("(Rs.chunksA {s} {a})"), arr(t)))
            }
            "first" => Ok((format!("(Rs.getO {s} 0)"), Ty::Opt(Box::new(v)))),
            "last" => Ok((format!("({s}.back?)"), Ty::Opt(Box::new(v)))),
            "get_mut" if m.args.len() == 1 => {
                let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                Ok((format!("(Rs.getO {s} {a})"), Ty::Opt(Box::new(v))))
            }
            "get" => {
                let (a, at) = self.ex(a0.unwrap(), Some(&USIZE))?;
                if !at.is_int() {
                    return no("get of a range");
                }
                Ok((format!("(Rs.getO {s} {a})"), Ty::Opt(Box::new(v))))
            }
            _ => no(format!("slice method {name}")),
        }
    }

    // ---- statements

    pub fn body(&mut self, b: &Block) -> R<()> {
        self.block(b, &Dest::Ret)
    }

    pub fn lift_off(&mut self) {
        self.lift = false;
    }

    pub fn block(&mut self, b: &Block, dest: &Dest) -> R<()> {
        self.vars.push(Vec::new());
        let before = self.lines.len();
        let held = self.hoisted.clone();
        let r = self.block_in(b, dest);
        self.hoisted = held;
        self.vars.pop();
        r?;
        if self.lines.len() == before {
            self.line("pure ()");
        }
        Ok(())
    }

    fn block_in(&mut self, b: &Block, dest: &Dest) -> R<()> {
        let n = b.stmts.len();
        for (k, s) in b.stmts.iter().enumerate() {
            let last = k + 1 == n;
            self.hoisted.clear();
            match s {
                Stmt::Local(l) => self.local(l, &b.stmts[k + 1..])?,
                Stmt::Item(syn::Item::Const(c)) => {
                    let s = self.local_const(c)?;
                    self.line(s);
                }
                Stmt::Item(syn::Item::Use(_)) => {}
                Stmt::Item(syn::Item::Static(c)) => {
                    let (n, t, e) = (&c.ident, &c.ty, &c.expr);
                    let s = self.local_const(&syn::parse_quote!(const #n: #t = #e;))?;
                    self.line(s);
                }
                Stmt::Item(i) if crate::table::item_name(i).is_none_or(|n| self.krate().resolve(&self.module, &[n]).is_some()) => {}
                Stmt::Item(_) => return no("item inside a function"),
                Stmt::Expr(e, None) if last => self.stmt(e, dest)?,
                Stmt::Expr(e, _) => self.stmt(e, if last && matches!(dest, Dest::Ret) && is_diverging(e) { dest } else { &Dest::Drop })?,
                Stmt::Macro(m) => {
                    let name = m.mac.path.segments.last().unwrap().ident.to_string();
                    match name.as_str() {
                        "debug_assert" | "debug_assert_eq" | "assert" | "assert_eq" => {
                            self.notes.insert("assert".into());
                        }
                        "unreachable" | "panic" => self.panic(),
                        _ if last && m.semi_token.is_none() => {
                            let (v, t) = self.mac(&m.mac)?;
                            self.give(v, &t, dest)?;
                        }
                        _ => return no(format!("macro {name}!")),
                    }
                }
            }
        }
        if n == 0 || !matches!(b.stmts.last(), Some(Stmt::Expr(_, None) | Stmt::Macro(_))) {
            if let (Dest::Ret, Ty::Unit) = (dest, &self.ret) {
                let out = self.with_back("()");
                self.line(format!("return {out}"));
            }
        }
        Ok(())
    }

    fn panic(&mut self) {
        self.effects = true;
        self.notes.insert("panic".into());
        let out = if self.monad == Monad::Except { format!("throw {}", self.failed("default")) } else { "return default".to_owned() };
        self.line(out);
    }

    fn local(&mut self, l: &syn::Local, after: &[Stmt]) -> R<()> {
        let (pat, ann) = self.typed(&l.pat)?;
        let Some(init) = &l.init else {
            if let Pat::Tuple(q) = &pat {
                for p in &q.elems {
                    let Pat::Ident(i) = p else { return no("deferred let") };
                    let one: Stmt = syn::parse_quote!(let #i;);
                    let Stmt::Local(one) = one else { unreachable!() };
                    self.local(&one, after)?;
                }
                return Ok(());
            }
            let Pat::Ident(i) = &pat else { return no("deferred let") };
            let name = i.ident.to_string();
            let t = match ann {
                Some(t) => t,
                None => match self.first_assigned(&name, after).or_else(|| self.inferred(&name, &syn::parse_quote!(_), after)) {
                    Some(t) => t,
                    // Lean checks it.
                    None => Ty::F,
                },
            };
            let lt = self.lean_ty(&t)?;
            self.effects = true;
            let name = self.bind(&name, t);
            self.set_mutable(&name);
            self.line(format!("let mut {name} : {lt} := default"));
            return Ok(());
        };
        if matches!(&pat, Pat::Wild(_)) || matches!(&pat, Pat::Ident(i) if i.ident.to_string().starts_with('_')) {
            if let Ok((v, t)) = self.clone().ex(&init.expr, None) {
                self.unkept(&init.expr, &v, &t);
            }
        }
        // `let A(x) | B(x) = e else { ... }`: Lean's `let` takes one pattern.
        let peeled = match &pat {
            Pat::Paren(q) => &q.pat,
            p => p,
        };
        if let (Some((_, other)), Pat::Or(_)) = (&init.diverge, peeled) {
            let mut names = Vec::new();
            bound(&alternatives(peeled)[0], &mut names);
            let names: Vec<syn::Ident> = names.iter().map(|n| syn::Ident::new(n, proc_macro2::Span::call_site())).collect();
            let e = &init.expr;
            let one: Stmt = syn::parse_quote! {
                let Some((#(#names),*)) = (match #e { #peeled => Some((#(#names),*)), _ => None }) else #other;
            };
            let Stmt::Local(one) = one else { unreachable!() };
            return self.local(&one, after);
        }
        if let (Some((_, other)), Expr::MethodCall(m), Pat::TupleStruct(p)) = (&init.diverge, &*init.expr, &pat) {
            if is_mut_place(m) && p.path.is_ident("Some") {
                self.effects = true;
                let (has, place) = self.mut_place(m)?;
                self.line(format!("if ¬ ({has}) then"));
                self.sub(|t| t.branch(other, &Dest::Drop))?;
                return self.lend(&p.elems[0], &place);
            }
        }
        if let (Pat::Tuple(q), Expr::Tuple(v)) = (&pat, &*init.expr) {
            if q.elems.len() == v.elems.len() && v.elems.iter().any(|e| matches!(e, Expr::Reference(r) if r.mutability.is_some())) {
                for (p, e) in q.elems.iter().zip(&v.elems) {
                    let one: Stmt = syn::parse_quote!(let #p = #e;);
                    let Stmt::Local(one) = one else { unreachable!() };
                    self.local(&one, after)?;
                }
                return Ok(());
            }
        }
        if let (Pat::Tuple(q), Expr::MethodCall(m)) = (&pat, &*init.expr) {
            if m.method == "split_at_mut" && q.elems.len() == 2 {
                let (k, _) = self.ex(&m.args[0], Some(&USIZE))?;
                let ke = self.held(&k, USIZE)?;
                let recv = &m.receiver;
                self.lend(&q.elems[0], &syn::parse_quote!(#recv[..#ke]))?;
                return self.lend(&q.elems[1], &syn::parse_quote!(#recv[#ke..]));
            }
        }
        if let (Pat::Ident(i), Expr::Closure(c)) = (&pat, &*init.expr) {
            let changes = |r: &R<(String, Ty)>| matches!(r, Err(e) if e.contains("captured variable") || e.contains("effect inside"));
            let mut probe = self.clone();
            for v in probe.vars.iter_mut().flatten() {
                v.outer = true;
            }
            if i.mutability.is_some() || changes(&probe.closure(c, &[], None)) {
                let n = i.ident.to_string();
                let lean = self.bind(&n, Ty::Unknown);
                let c = std::rc::Rc::new(c.clone());
                self.vars.iter_mut().rev().flatten().find(|v| v.lean == lean).expect("just bound").inline = Some(c);
                return Ok(());
            }
        }
        if let (Pat::Ident(i), Expr::Call(c)) = (&pat, &*init.expr) {
            if text(&c.func).replace(' ', "").ends_with("Arc::make_mut") {
                return self.alias(&i.ident.to_string(), lent(&c.args[0]));
            }
        }
        if let (Pat::Ident(i), Some(m)) = (&pat, entry_place(&init.expr)) {
            self.effects = true;
            let place = self.entry(&m)?;
            return self.alias(&i.ident.to_string(), &place);
        }
        if let (Pat::Ident(i), Expr::MethodCall(m)) = (&pat, &*init.expr) {
            if m.args.is_empty() {
                if let Some(Ty::Named(id)) = self.guess(&m.receiver) {
                    if self.world.accessor(&id, &m.method.to_string()).is_some() {
                        return self.alias(&i.ident.to_string(), &init.expr);
                    }
                }
            }
            if matches!(m.method.to_string().as_str(), "expect" | "unwrap") {
                if let Expr::MethodCall(q) = &*m.receiver {
                    if is_mut_place(q) {
                        self.effects = true;
                        self.notes.insert("panic".into());
                        let (_, place) = self.mut_place(q)?;
                        return self.alias(&i.ident.to_string(), &place);
                    }
                }
            }
        }
        // `let x: Vec<_> = ...` leaves the element to the value.
        if let Some((_, other)) = &init.diverge {
            let (v, t) = self.ex(&init.expr, ann.as_ref())?;
            if special(&pat) {
                self.effects = true;
                let x = self.temp();
                self.line(format!("let {x} := {}", strip(&v)));
                let (c, binds) = self.pat_test(&pat, &x, &t)?;
                self.line(format!("if ¬ {} then", c.as_deref().unwrap_or("True")));
                self.sub(|t| t.branch(other, &Dest::Drop))?;
                for b in binds.split_terminator("; ") {
                    self.line(b);
                }
                return Ok(());
            }
            let mut inner = self.clone();
            inner.lines.clear();
            inner.ind = self.ind + 2;
            inner.branch(other, &Dest::Drop)?;
            self.adopt(&inner);
            self.effects = true;
            let (p, muts) = self.pat(&pat, &t)?;
            self.line(format!("let {p} := {}", strip(&v)));
            let mut rest = inner.lines.into_iter();
            let first = rest.next().unwrap_or_default();
            self.line(format!("  | {}", first.trim_start()));
            self.lines.extend(rest);
            self.remut(&muts)?;
            self.own(&pat, &init.expr)?;
            return Ok(());
        }
        if let (Expr::Reference(r), Pat::Ident(i)) = (&*init.expr, &pat) {
            if r.mutability.is_some() {
                return self.alias(&i.ident.to_string(), &r.expr);
            }
        }
        if let Pat::Slice(q) = &pat {
            let (v, t) = self.ex(&init.expr, ann.as_ref())?;
            let a = self.temp();
            self.line(format!("let {a} := {}", strip(&v)));
            return self.slots(q, &a, &t.elem());
        }
        let empty = matches!(&pat, Pat::Ident(_)) && ann.is_none();
        let (v, t) = self.ex(&init.expr, ann.as_ref())?;
        let mut t = ann.unwrap_or(Ty::Unknown).or(&t);
        if empty && !t.known() {
            if let Pat::Ident(i) = &pat {
                if let Some(better) = self.inferred(&i.ident.to_string(), &init.expr, after) {
                    t = better;
                }
            }
        }
        if let Pat::Ident(i) = &pat {
            if i.subpat.is_none() {
                let n = i.ident.to_string();
                let m = if i.mutability.is_some() {
                    self.effects = true;
                    "mut "
                } else {
                    ""
                };
                let asc = if t.known() && (v.contains("default") || v == "#[]" || v == "none" || v == "\"\"") {
                    format!(" : {}", self.lean_ty(&t)?)
                } else {
                    String::new()
                };
                let n = self.bind(&n, t);
                if !m.is_empty() {
                    self.set_mutable(&n);
                }
                self.line(format!("let {m}{n}{asc} := {}", strip(&v)));
                return Ok(());
            }
        }
        let (p, muts) = self.pat(&pat, &t)?;
        if p != "_" {
            self.line(format!("let {p} := {}", strip(&v)));
        }
        self.remut(&muts)
    }

    /// `[a, b, c]` of an array whose length the type gives.
    pub fn slots(&mut self, q: &syn::PatSlice, a: &str, t: &Ty) -> R<()> {
        for (k, p) in q.elems.iter().enumerate() {
            let (p, m) = self.pat(p, t)?;
            if p != "_" {
                self.line(format!("let {p} := Rs.idx {a} {k}"));
            }
            self.remut(&m)?;
        }
        Ok(())
    }

    /// `let x = &mut place`: `x` is `place` from now on, its indices read once.
    pub fn alias(&mut self, name: &str, place: &Expr) -> R<()> {
        let place = self.freeze(place)?;
        let (_, ty) = self.ex(&place, None)?;
        self.vars.last_mut().unwrap().push(Var {
            name: name.to_owned(),
            lean: ident(name),
            mutable: false,
            ty,
            alias: Some(Alias { place }),
            inline: None,
            outer: false,
            owner: None,
        });
        Ok(())
    }

    fn freeze(&mut self, place: &Expr) -> R<Expr> {
        Ok(match place {
            Expr::Paren(p) => self.freeze(&p.expr)?,
            Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => self.freeze(&u.expr)?,
            Expr::Path(p) => {
                let n = p.path.get_ident().ok_or("&mut of a path")?.to_string();
                let var = self.var(&n).cloned().ok_or("&mut of an unknown name")?;
                match var.alias {
                    Some(a) => a.place,
                    None => {
                        // Under a name the new local cannot hide.
                        self.fresh += 1;
                        let name = format!("held__{}", self.fresh);
                        self.vars.last_mut().unwrap().push(Var { name: name.clone(), ..var });
                        syn::parse_str(&name).map_err(|e| e.to_string())?
                    }
                }
            }
            Expr::Field(f) => {
                let mut f = f.clone();
                f.base = Box::new(self.freeze(&f.base)?);
                Expr::Field(f)
            }
            Expr::Index(i) if !matches!(&*i.index, Expr::Range(_) | Expr::Lit(_)) => {
                let mut i = i.clone();
                i.expr = Box::new(self.freeze(&i.expr)?);
                let (k, t) = self.ex(&i.index, Some(&USIZE))?;
                i.index = Box::new(self.held(&k, t)?);
                Expr::Index(i)
            }
            Expr::Index(i) => {
                let mut i = i.clone();
                i.expr = Box::new(self.freeze(&i.expr)?);
                Expr::Index(i)
            }
            Expr::MethodCall(m) if m.args.is_empty() => {
                let mut m = m.clone();
                m.receiver = Box::new(self.freeze(&m.receiver)?);
                Expr::MethodCall(m)
            }
            _ => return no("&mut of a value"),
        })
    }

    /// A Lean value under a name Rust expressions can use.
    pub fn held(&mut self, lean: &str, ty: Ty) -> R<Expr> {
        self.fresh += 1;
        let name = format!("held__{}", self.fresh);
        let l = self.temp();
        self.line(format!("let {l} := {}", strip(lean)));
        self.vars.last_mut().unwrap().push(Var { name: name.clone(), lean: l, mutable: false, ty, alias: None, inline: None, outer: false, owner: None });
        syn::parse_str(&name).map_err(|e| e.to_string())
    }

    fn remut(&mut self, muts: &[String]) -> R<()> {
        for m in muts {
            if let Some(l) = m.strip_prefix('=') {
                self.line(format!("let {l}"));
                continue;
            }
            self.effects = true;
            self.set_mutable(m);
            self.line(format!("let mut {m} := {m}"));
        }
        Ok(())
    }

    fn adopt(&mut self, other: &Self) {
        self.deps.extend(other.deps.iter().cloned());
        self.notes.extend(other.notes.iter().cloned());
        self.fresh = other.fresh;
        self.effects |= other.effects;
    }

    fn first_assigned(&self, name: &str, after: &[Stmt]) -> Option<Ty> {
        self.search(after, &|t, e| match e {
            Expr::Assign(a) if matches!(&*a.left, Expr::Path(p) if p.path.is_ident(name)) => t.guess(&a.right),
            Expr::Assign(a) => {
                let Expr::Tuple(l) = &*a.left else { return None };
                let k = l.elems.iter().position(|e| matches!(e, Expr::Path(p) if p.path.is_ident(name)))?;
                match t.guess(&a.right)? {
                    Ty::Tuple(v) => v.get(k).cloned(),
                    _ => None,
                }
            }
            _ => None,
        })
    }

    /// The type of an empty collection, from what the function does with it.
    fn inferred(&self, name: &str, init: &Expr, after: &[Stmt]) -> Option<Ty> {
        if let Some(t) = self.pushed(name, after) {
            return Some(t);
        }
        let sorted = text(init).contains("BTree");
        let is = |e: &Expr| matches!(lent(e), Expr::Path(p) if p.path.is_ident(name));
        let found = self.search(after, &|t, e| {
            let mut out = None;
            struct Calls<'e>(Vec<&'e Expr>);
            impl<'e> syn::visit::Visit<'e> for Calls<'e> {
                fn visit_expr(&mut self, e: &'e Expr) {
                    if matches!(e, Expr::MethodCall(_) | Expr::Call(_)) {
                        self.0.push(e);
                    }
                    if !matches!(e, Expr::Block(_) | Expr::If(_) | Expr::ForLoop(_) | Expr::While(_) | Expr::Loop(_) | Expr::Match(_)) {
                        syn::visit::visit_expr(self, e);
                    }
                }
                fn visit_block(&mut self, _: &'e Block) {}
            }
            let mut calls = Calls(Vec::new());
            syn::visit::Visit::visit_expr(&mut calls, e);
            for c in calls.0 {
                let got = match c {
                    Expr::MethodCall(m) if is(&m.receiver) => match (m.method.to_string().as_str(), m.args.len()) {
                        ("insert", 1) => t.guess(&m.args[0]).map(|k| Ty::Set(Box::new(k), sorted)),
                        ("insert", 2) => match (t.guess(&m.args[0]), t.guess(&m.args[1])) {
                            (Some(k), Some(v)) => Some(Ty::Map(Box::new(k), Box::new(v), sorted)),
                            _ => None,
                        },
                        ("extend", 1) => t.guess(&m.args[0]).map(|v| {
                            let v = if let Ty::Opt(x) = v { Ty::Arr(x) } else { v };
                            if text(init).contains("Set") { Ty::Set(Box::new(v.elem()), sorted) } else { v }
                        }),
                        _ => None,
                    },
                    Expr::MethodCall(m) if entry_place(c).is_some() => {
                        let Expr::MethodCall(q) = &*m.receiver else { continue };
                        if !is(&q.receiver) {
                            continue;
                        }
                        let v = m.args.first().and_then(|a| match a {
                            Expr::Closure(c) => t.guess(&c.body),
                            a => t.guess(a),
                        });
                        match (t.guess(&q.args[0]), v) {
                            (Some(k), Some(v)) => Some(Ty::Map(Box::new(k), Box::new(v), sorted)),
                            _ => None,
                        }
                    }
                    Expr::MethodCall(m) => {
                        let Some(k) = m.args.iter().position(&is) else { continue };
                        let Some(Ty::Named(id)) = t.guess(&m.receiver) else { continue };
                        t.world.callee(&id, &m.method.to_string()).and_then(Result::ok).and_then(|s| s.args.get(k + 1).cloned())
                    }
                    Expr::Call(c) => {
                        let Some(k) = c.args.iter().position(&is) else { continue };
                        let Expr::Path(p) = &*c.func else { continue };
                        t.sig_of(&Self::path_segments(&p.path)).and_then(|(s, _)| s.args.get(k).cloned())
                    }
                    _ => None,
                };
                if got.as_ref().is_some_and(Ty::known) {
                    out = got;
                    break;
                }
            }
            out
        });
        if found.is_some() {
            return found;
        }
        // The local the function ends with.
        if matches!(init, Expr::Path(p) if p.path.is_ident("None")) {
            return self.first_assigned(name, after);
        }
        let ends = |e: &Expr, t: &Ty| -> Option<Ty> {
            match e {
                e if is(e) => Some(t.clone()),
                Expr::Call(c) if matches!(text(&c.func).as_str(), "Ok" | "Some") && is(&c.args[0]) => Some(t.elem()),
                Expr::MethodCall(m) if is(&m.receiver) && matches!(m.method.to_string().as_str(), "into_iter" | "clone") => None,
                _ => None,
            }
        };
        match after.last() {
            Some(Stmt::Expr(e, None)) => ends(e, &self.ret).filter(Ty::known),
            _ => None,
        }
    }

    fn pushed(&self, name: &str, after: &[Stmt]) -> Option<Ty> {
        self.search(after, &|t, e| match e {
            Expr::MethodCall(m) if matches!(m.method.to_string().as_str(), "push" | "push_back") && matches!(&*m.receiver, Expr::Path(p) if p.path.is_ident(name)) => {
                t.guess(&m.args[0]).map(|t| Ty::Arr(Box::new(t)))
            }
            _ => None,
        })
    }

    /// Walks the statements with their scopes, best effort, until `f` answers.
    fn search(&self, stmts: &[Stmt], f: &dyn Fn(&mut Tr<'a>, &Expr) -> Option<Ty>) -> Option<Ty> {
        fn walk<'a>(t: &mut Tr<'a>, stmts: &[Stmt], f: &dyn Fn(&mut Tr<'a>, &Expr) -> Option<Ty>) -> Option<Ty> {
            for s in stmts {
                match s {
                    Stmt::Local(l) => {
                        if let Some(r) = l.init.as_ref().and_then(|i| visit(t, &i.expr, f)) {
                            return Some(r);
                        }
                        if let (Some(i), Ok((p, ann))) = (&l.init, t.typed(&l.pat)) {
                            let ty = ann.or_else(|| t.guess(&i.expr)).unwrap_or(Ty::Unknown);
                            let _ = t.pat(&p, &ty);
                        }
                    }
                    Stmt::Expr(e, _) => {
                        if let Some(r) = visit(t, e, f) {
                            return Some(r);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        fn visit<'a>(t: &mut Tr<'a>, e: &Expr, f: &dyn Fn(&mut Tr<'a>, &Expr) -> Option<Ty>) -> Option<Ty> {
            if let Some(r) = f(t, e) {
                return Some(r);
            }
            match e {
                Expr::Block(b) => walk(t, &b.block.stmts, f),
                Expr::If(i) => {
                    if let Expr::Let(l) = &*i.cond {
                        if let Some(ty) = t.guess(&l.expr) {
                            let _ = t.pat(&l.pat, &ty);
                        }
                    }
                    walk(t, &i.then_branch.stmts, f).or_else(|| visit(t, &i.else_branch.as_ref()?.1, f))
                }
                Expr::ForLoop(l) => {
                    if let Some(ty) = t.guess(&l.expr) {
                        let _ = t.pat(&l.pat, &ty.elem());
                    }
                    walk(t, &l.body.stmts, f)
                }
                Expr::While(l) => walk(t, &l.body.stmts, f),
                Expr::Loop(l) => walk(t, &l.body.stmts, f),
                Expr::Match(m) => {
                    let ty = t.guess(&m.expr).unwrap_or(Ty::Unknown);
                    m.arms.iter().find_map(|a| {
                        t.vars.push(Vec::new());
                        let _ = t.pat(&a.pat, &ty);
                        let r = visit(t, &a.body, f);
                        t.vars.pop();
                        r
                    })
                }
                _ => None,
            }
        }
        let mut t = self.clone();
        walk(&mut t, stmts, f)
    }

    /// Hands a value to the destination of its block.
    pub fn give(&mut self, v: String, t: &Ty, dest: &Dest) -> R<()> {
        match dest {
            Dest::Ret => {
                let v = if self.monad == Monad::Id {
                    let ret = self.ret.clone();
                    self.boxed(v, t, &ret)?
                } else {
                    v
                };
                match (self.monad, t) {
                    (Monad::Except, Ty::Res(_, from)) => {
                        let Ty::Res(_, to) = self.ret.clone() else { unreachable!() };
                        let v = self.convert_err(v, &from.clone(), &to)?;
                        self.leave(&v);
                    }
                    (Monad::Option, _) => self.leave(&v),
                    (Monad::Except, _) => return no("tail of an unknown type"),
                    (Monad::Id, _) => {
                        let out = self.with_back(&v);
                        self.line(format!("return {out}"));
                    }
                }
            }
            Dest::Set(x) => self.line(format!("{x} := {}", strip(&v))),
            Dest::Drop => {}
        }
        Ok(())
    }

    /// An error, then the `&mut` parameters when the function keeps them.
    fn failed(&self, v: &str) -> String {
        if self.keeps {
            format!("({}, {})", strip(v), self.back.join(", "))
        } else {
            v.to_owned()
        }
    }

    /// A `Result` whose error is one of the function.
    fn failing(&self, v: String) -> String {
        if self.keeps {
            format!("(Except.mapError (fun e => {}) {v})", self.failed("e"))
        } else {
            v
        }
    }

    fn leave(&mut self, v: &str) {
        let v = &self.failing(v.to_owned());
        if !self.back.is_empty() {
            if matches!(&self.ret, Ty::Res(t, _) if **t == Ty::Unit) {
                self.line(strip(v).to_owned());
                let out = self.with_back("()");
                self.line(format!("return {out}"));
            } else {
                let t = self.temp();
                self.line(format!("let {t} ← {}", strip(v)));
                let out = self.with_back(&t);
                self.line(format!("return {out}"));
            }
            return;
        }
        if self.early {
            self.line(format!("return (← {})", strip(v)));
        } else {
            self.line(strip(v));
        }
    }

    fn ret_expr(&mut self, e: &Expr) -> R<()> {
        if let Some(b) = self.with_writer(e) {
            return self.stmt(&b, &Dest::Ret);
        }
        let ret = self.ret.clone();
        if self.monad == Monad::Except {
            let (Ty::Res(okt, errt), Expr::Call(c)) = (&ret, e) else {
                let (v, t) = self.ex(e, Some(&ret))?;
                return self.give(v, &t, &Dest::Ret);
            };
            match text(&*c.func).as_str() {
                "Ok" => {
                    let (v, t) = self.ex(&c.args[0], Some(okt))?;
                    let v = self.boxed(v, &t, okt)?;
                    let out = self.with_back(&v);
                    self.line(format!("return {out}"));
                    return Ok(());
                }
                "Err" => {
                    let (v, t) = self.ex(&c.args[0], Some(errt))?;
                    if let (Ty::Named(f), Ty::Named(to)) = (&t, &**errt) {
                        if f != to {
                            return no("error of another type");
                        }
                    }
                    let v = self.failed(&v);
                    self.line(format!("throw {v}"));
                    return Ok(());
                }
                _ => {}
            }
        }
        let (v, t) = self.ex(e, Some(&ret))?;
        self.give(v, &t, &Dest::Ret)
    }

    pub fn sub(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        self.ind += 1;
        let r = f(self);
        self.ind -= 1;
        r
    }

    pub fn stmt(&mut self, e: &Expr, dest: &Dest) -> R<()> {
        let held = self.hoisted.clone();
        let r = self.stmt_in(e, dest);
        self.hoisted = held;
        r
    }

    fn stmt_in(&mut self, e: &Expr, dest: &Dest) -> R<()> {
        if !self.lift {
            return no("statement inside an expression");
        }
        if matches!(dest, Dest::Ret) && self.ret == Ty::Unit && !matches!(e, Expr::Return(_)) {
            self.stmt(e, &Dest::Drop)?;
            let out = self.with_back("()");
            self.line(format!("return {out}"));
            return Ok(());
        }
        if let Some(m) = entry_place(e) {
            return self.entry(&m).map(|_| ());
        }
        if let Some(b) = self.inlined(e)? {
            return self.stmt(&b, dest);
        }
        if matches!(e, Expr::Try(_)) || matches!(dest, Dest::Ret) {
            if let Some(b) = self.with_writer(e) {
                return self.stmt(&b, dest);
            }
        }
        if let Some(q) = self.without_entry(e)? {
            return self.stmt(&q, dest);
        }
        match e {
            Expr::Paren(p) => self.stmt(&p.expr, dest),
            Expr::Block(b) => {
                // Lean's `do` has no block statement; `if True` opens a scope without a meaning.
                self.line("if True then");
                self.sub(|t| t.block(&b.block, dest))?;
                if matches!(dest, Dest::Ret) {
                    self.line("else");
                    self.sub(|t| {
                        t.panic();
                        Ok(())
                    })?;
                }
                self.effects = true;
                Ok(())
            }
            Expr::If(i) => self.if_stmt(i, dest),
            Expr::Match(m) => self.match_stmt(m, dest),
            Expr::Return(r) => {
                self.effects = true;
                let was = std::mem::replace(&mut self.early, true);
                let r = match &r.expr {
                    Some(e) if matches!(&**e, Expr::If(_) | Expr::Match(_)) => self.stmt(e, &Dest::Ret),
                    Some(e) => self.ret_expr(e),
                    None => {
                        let out = self.with_back("()");
                        self.line(format!("return {out}"));
                        Ok(())
                    }
                };
                self.early = was;
                r
            }
            Expr::Break(b) => {
                if b.label.is_some() {
                    return no("break with a label");
                }
                if let Some(v) = &b.expr {
                    let x = self.broken.clone().ok_or("break with a value")?;
                    self.stmt(v, &Dest::Set(x))?;
                }
                self.effects = true;
                self.line("break");
                Ok(())
            }
            Expr::Continue(c) => {
                if c.label.is_some() {
                    return no("continue with a label");
                }
                self.effects = true;
                self.line("continue");
                Ok(())
            }
            Expr::Assign(a) => {
                self.effects = true;
                if let Expr::Tuple(t) = &*a.left {
                    if t.elems.iter().any(|e| !matches!(e, Expr::Path(_))) {
                        let mut tys = Vec::new();
                        for e in &t.elems {
                            tys.push(if matches!(e, Expr::Infer(_)) { Ty::Unknown } else { self.ex(e, None)?.1 });
                        }
                        let (v, _) = self.ex(&a.right, Some(&Ty::Tuple(tys)))?;
                        let tmps: Vec<String> = t.elems.iter().map(|_| self.temp()).collect();
                        self.line(format!("let ({}) := {}", tmps.join(", "), strip(&v)));
                        for (e, v) in t.elems.iter().zip(&tmps) {
                            if !matches!(e, Expr::Infer(_)) {
                                self.assign(e, v.clone())?;
                            }
                        }
                        return Ok(());
                    }
                }
                let (_, t) = self.ex(&a.left, None)?;
                let (v, _) = self.ex(&a.right, Some(&t))?;
                if let Expr::Tuple(_) = &*a.left {
                    let (l, _) = self.ex(&a.left, None)?;
                    self.line(format!("{l} := {}", strip(&v)));
                    return Ok(());
                }
                self.assign(&a.left, v)
            }
            Expr::Binary(b) => {
                use BinOp::*;
                let op: BinOp = match b.op {
                    AddAssign(_) => syn::parse_quote!(+),
                    SubAssign(_) => syn::parse_quote!(-),
                    MulAssign(_) => syn::parse_quote!(*),
                    DivAssign(_) => syn::parse_quote!(/),
                    RemAssign(_) => syn::parse_quote!(%),
                    BitAndAssign(_) => syn::parse_quote!(&),
                    BitOrAssign(_) => syn::parse_quote!(|),
                    BitXorAssign(_) => syn::parse_quote!(^),
                    ShlAssign(_) => syn::parse_quote!(<<),
                    ShrAssign(_) => syn::parse_quote!(>>),
                    _ => return self.value_stmt(e, dest),
                };
                self.effects = true;
                let (l, r) = (&b.left, &b.right);
                let whole: Expr = syn::parse_quote!(#l #op (#r));
                let (v, _) = self.ex(&whole, None)?;
                self.assign(&b.left, v)
            }
            Expr::ForLoop(f) => self.for_stmt(f),
            Expr::While(w) => {
                self.effects = true;
                if w.label.is_some() {
                    return no("labelled loop");
                }
                self.notes.insert("fuel".into());
                self.line("for _ in [0:Rs.loopFuel] do");
                self.sub(|t| {
                    if let Expr::Let(l) = &*w.cond {
                        let (v, ty) = t.ex(&l.expr, None)?;
                        let (p, muts) = t.arm(&l.pat, &ty)?;
                        t.line(format!("let {p} := {}", strip(&v)));
                        t.line("  | break");
                        t.remut(&muts)?;
                    } else {
                        let c = t.cond(&w.cond)?;
                        t.line(format!("if ¬ {c} then break"));
                    }
                    t.block(&w.body, &Dest::Drop)
                })
            }
            Expr::Loop(l) => {
                self.effects = true;
                if l.label.is_some() {
                    return no("labelled loop");
                }
                self.notes.insert("fuel".into());
                if let (Dest::Ret, Some(_)) = (dest, broken_value(&l.body)) {
                    let (v, t) = self.value_block(e, None)?;
                    return self.give(v, &t, dest);
                }
                let was = match dest {
                    Dest::Set(x) => std::mem::replace(&mut self.broken, Some(x.clone())),
                    _ => self.broken.take(),
                };
                self.line("for _ in [0:Rs.loopFuel] do");
                let r = self.sub(|t| t.block(&l.body, &Dest::Drop));
                self.broken = was;
                r?;
                if matches!(dest, Dest::Ret) {
                    self.panic();
                }
                Ok(())
            }
            Expr::MethodCall(m) if crate::methods::MUTATIONS.contains(&m.method.to_string().as_str()) => {
                let recv = self.ex(&m.receiver, None)?;
                self.seen.push((&*m.receiver, recv));
                let done = self.std_mutation(m);
                self.seen.pop();
                if done? {
                    return Ok(());
                }
                self.value_stmt(e, dest)
            }
            _ => self.value_stmt(e, dest),
        }
    }

    /// `f(&mut a, b)`: the Lean function gives `a` back, it is assigned here. The value of the call is
    /// returned. `None` when no parameter is `&mut`.
    /// The parameters of a query: `[a, b]`, `(a, b)`, `params![a, b]`, a slice of texts.
    fn sql_params(&mut self, e: &Expr) -> R<String> {
        let list: Vec<Expr> = match e {
            Expr::Reference(r) => return self.sql_params(&r.expr),
            Expr::Array(a) => a.elems.iter().cloned().collect(),
            Expr::Tuple(t) => t.elems.iter().cloned().collect(),
            Expr::Macro(m) if m.mac.path.segments.last().unwrap().ident == "params" => {
                let p = syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated;
                syn::parse::Parser::parse2(p, m.mac.tokens.clone()).map_err(|e| e.to_string())?.into_iter().collect()
            }
            Expr::Call(c) if text(&c.func).ends_with("params_from_iter") => return self.sql_params(&c.args[0]),
            e => {
                let (s, t) = self.ex(e, None)?;
                let t = t.elem();
                if matches!(&t, Ty::Named(i) if i.name == "ValueRef") {
                    return Ok(s);
                }
                let v = self.sql_value("x", &t)?;
                return Ok(format!("({s}.map fun x => {v})"));
            }
        };
        let mut out = Vec::new();
        for e in &list {
            let (s, t) = self.ex(e, None)?;
            out.push(self.sql_value(&s, &t)?);
        }
        Ok(format!("#[{}]", out.join(", ")))
    }

    fn sql_value(&mut self, s: &str, t: &Ty) -> R<String> {
        let n = self.refer(&Id { module: vec!["outside".into()], name: "ValueRef".into() });
        Ok(match t {
            Ty::Str => format!("({n}.Text (Rs.bytes {s}))"),
            Ty::Int(..) => format!("({n}.Integer {s})"),
            Ty::Bool => format!("({n}.Integer (if {s} then 1 else 0))"),
            Ty::F => format!("({n}.Real {s})"),
            Ty::Arr(_) => format!("({n}.Blob {s})"),
            Ty::Opt(t) => {
                let v = self.sql_value("v", t)?;
                format!("(match {s} with | some v => {v} | none => {n}.Null)")
            }
            _ => return no("the type of a query parameter"),
        })
    }

    /// The place an argument lets the callee write: `&mut place`, or a parameter that is itself a `&mut`.
    fn written_through(&self, a: &Expr) -> Option<Expr> {
        match a {
            Expr::Reference(r) if r.mutability.is_some() => Some((*r.expr).clone()),
            Expr::Path(p) => {
                let v = self.var(&p.path.get_ident()?.to_string())?;
                self.back.contains(&v.lean).then(|| a.clone())
            }
            _ => None,
        }
    }

    fn mut_call(&mut self, e: &Expr, tried: bool) -> R<Option<(String, Ty)>> {
        let (sig, id, args): (_, _, Vec<Expr>) = match e {
            Expr::Call(c) => {
                let Expr::Path(p) = &*c.func else { return Ok(None) };
                // A callback that writes through its argument gives it back.
                if let (Some(n), Some(first)) = (p.path.get_ident(), c.args.first()) {
                    let known = self.var(&n.to_string()).map(|v| (v.lean.clone(), v.ty.clone()));
                    if let (Some((f, Ty::Fun(ts, ret))), Some(place), true, 1) = (known, self.written_through(first), tried, c.args.len()) {
                        if matches!(&*ret, Ty::Res(t, _) if **t == ts[0]) {
                            let (s, _) = self.ex(&place, Some(&ts[0]))?;
                            self.effects = true;
                            let v = self.temp();
                            self.line(format!("let {v} ← {f} {s}"));
                            self.assign(&place, v)?;
                            return Ok(Some(("()".into(), Ty::Unit)));
                        }
                    }
                }
                let Some((sig, id)) = self.sig_of(&Self::path_segments(&p.path)) else { return Ok(None) };
                (sig, Some(id), c.args.iter().cloned().collect())
            }
            Expr::MethodCall(m) => {
                let Ok((_, Ty::Named(id))) = self.ex(&m.receiver, None) else { return Ok(None) };
                let name = m.method.to_string();
                let Some(sig) = self.world.callee(&id, &name) else { return Ok(None) };
                (sig?, self.world.method(&id, &name).filter(|_| !self.world.is_trait(&id)), std::iter::once((*m.receiver).clone()).chain(m.args.iter().cloned()).collect())
            }
            _ => return Ok(None),
        };
        if sig.muts.is_empty() {
            return Ok(None);
        }
        if !self.lift {
            return no(MUT_INSIDE);
        }
        self.effects = true;
        let mut out = String::new();
        let mut places = Vec::new();
        for (k, (a, t)) in args.iter().zip(&sig.args).enumerate() {
            let a = match a {
                Expr::Reference(r) => &*r.expr,
                Expr::Call(c) if text(&c.func).replace(' ', "").ends_with("Arc::make_mut") => lent(&c.args[0]),
                a => a,
            };
            let (s, st) = match (a, t) {
                (Expr::Closure(c), Ty::Fun(ts, _)) => self.closure(c, &ts.clone(), None)?,
                _ => self.ex(a, Some(t))?,
            };
            out.push(' ');
            out.push_str(&self.boxed(s, &st, t)?);
            if sig.muts.contains(&k) {
                places.push(a.clone());
            }
        }
        let call = match (&id, e) {
            (Some(id), _) => format!("{} (α := α){out}", self.refer(id)),
            (None, Expr::MethodCall(m)) => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let rest = out.trim_start().strip_prefix(&s).ok_or("receiver of a trait method")?;
                format!("{s}.{}{rest}", ident(&m.method.to_string()))
            }
            _ => unreachable!(),
        };
        let mut names = Vec::new();
        let (value, fallible) = match &sig.raw_ret {
            Ty::Res(t, _) => ((**t).clone(), true),
            t => (t.clone(), false),
        };
        let v = self.temp();
        if value != Ty::Unit {
            names.push(v.clone());
        }
        let news: Vec<String> = places.iter().map(|_| self.temp()).collect();
        names.extend(news.iter().cloned());
        let pat = if names.len() == 1 { names[0].clone() } else { format!("({})", names.join(", ")) };
        let v = if value == Ty::Unit { "()".to_owned() } else { v };
        if !fallible {
            self.line(format!("let {pat} := {call}"));
            for (p, n) in places.iter().zip(&news).filter(|(p, _)| !temporary(p)) {
                self.assign(p, n.clone())?;
            }
            if tried {
                if !matches!((&value, &self.ret), (Ty::Opt(_), Ty::Opt(_))) {
                    return no("`?` on a value");
                }
                let some = self.temp();
                self.line(format!("let some {some} := {v}"));
                let out = if self.monad == Monad::Option { "none".to_owned() } else { format!("return {}", self.with_back("none")) };
                self.line(format!("  | {out}"));
                return Ok(Some((some, value.elem())));
            }
            return Ok(Some((v, value)));
        }
        let Ty::Res(_, from) = &sig.raw_ret else { unreachable!() };
        if tried {
            let Ty::Res(_, to) = self.ret.clone() else { return no("`?` outside a Result") };
            let call = if sig.keeps {
                let e = if from.as_ref() == to.as_ref() { "e".to_owned() } else {
                    let Ty::Named(t) = to.as_ref() else { return no("error conversion") };
                    let conv = self.world.conversion(t, from).ok_or("error conversion")?;
                    format!("({} (α := α) e)", self.refer(&conv))
                };
                let e = if self.keeps {
                    let place = |b: &String| {
                        let k = places.iter().position(|p| matches!(p, Expr::Path(p) if p.path.get_ident().is_some_and(|i| self.var(&i.to_string()).is_some_and(|v| v.lean == *b))));
                        k.map_or(b.clone(), |k| news[k].clone())
                    };
                    format!("({e}, {})", self.back.iter().map(place).collect::<Vec<_>>().join(", "))
                } else {
                    e
                };
                format!("(Except.mapError (fun (e, {}) => {e}) ({call}))", news.join(", "))
            } else {
                let call = self.convert_err(format!("({call})"), from, &to)?;
                self.failing(call)
            };
            self.line(format!("let {pat} ← {}", strip(&call)));
            for (p, n) in places.iter().zip(&news).filter(|(p, _)| !temporary(p)) {
                self.assign(p, n.clone())?;
            }
            return Ok(Some((v, value)));
        }
        let r = self.temp();
        self.line(format!("let {r} := {call}"));
        self.line(format!("match {r} with"));
        self.line(format!("| .ok {pat} =>"));
        self.sub(|t| {
            let before = t.lines.len();
            for (p, n) in places.iter().zip(&news).filter(|(p, _)| !temporary(p)) {
                t.assign(p, n.clone())?;
            }
            if t.lines.len() == before {
                t.line("pure ()");
            }
            Ok(())
        })?;
        if sig.keeps {
            self.line(format!("| .error (_, {}) =>", news.join(", ")));
            self.sub(|t| {
                let before = t.lines.len();
                for (p, n) in places.iter().zip(&news).filter(|(p, _)| !temporary(p)) {
                    t.assign(p, n.clone())?;
                }
                if t.lines.len() == before {
                    t.line("pure ()");
                }
                Ok(())
            })?;
        } else {
            self.line("| .error _ => pure ()");
        }
        let r = if sig.keeps { format!("(Except.mapError (fun e => e.1) {r})") } else { r };
        let get = if value == Ty::Unit { "fun _ => ()".to_owned() } else { "fun x => x.1".to_owned() };
        Ok(Some((format!("(Except.map ({get}) {r})"), sig.raw_ret.clone())))
    }

    /// A call made for what it leaves behind a lock, in the thread or in a file: the model gives that back as a value,
    /// which the caller has no place for.
    fn unkept(&mut self, e: &Expr, v: &str, t: &Ty) {
        let head = v.trim_start_matches('(').split([' ', ')']).next().unwrap_or_default();
        if let (Expr::Call(_) | Expr::MethodCall(_), Some(name), true) = (e, head.strip_prefix("Gen."), *t != Ty::Unit) {
            self.notes.insert(format!("what {name} leaves is not kept"));
        }
    }

    fn value_stmt(&mut self, e: &Expr, dest: &Dest) -> R<()> {
        match dest {
            Dest::Ret => self.ret_expr(e),
            Dest::Set(x) => {
                let t = self.var(x).map(|v| v.ty.clone());
                let (v, vt) = self.ex(e, t.as_ref())?;
                let v = match &t {
                    Some(t) => self.boxed(v, &vt, t)?,
                    None => v,
                };
                self.give(v, &vt, dest)
            }
            Dest::Drop => {
                if let Expr::Macro(m) = e {
                    if m.mac.path.is_ident("unreachable") || m.mac.path.is_ident("panic") {
                        self.panic();
                        return Ok(());
                    }
                }
                // A `?` in it still counts.
                let (v, t) = self.ex(e, None)?;
                self.unkept(e, &v, &t);
                Ok(())
            }
        }
    }

    pub fn assign(&mut self, place: &Expr, v: String) -> R<()> {
        if let Some(m) = entry_place(place) {
            let place = self.entry(&m)?;
            return self.assign(&place, v);
        }
        match place {
            Expr::Try(t) => {
                // `*a.get_mut(k)? = v`: out of the function when there is no such place.
                let q = match &*t.expr {
                    Expr::MethodCall(m) if m.method == "ok_or" || m.method == "ok_or_else" => &*m.receiver,
                    e => e,
                };
                let Expr::MethodCall(q) = q else { return no(format!("assignment to `{}`", text(place))) };
                if !is_mut_place(q) {
                    return no(format!("assignment to `{}`", text(place)));
                }
                let read: Expr = syn::parse_quote!(#place);
                let keep = self.temp();
                self.line(format!("let {keep} := {}", strip(&v)));
                self.ex(&read, None)?;
                let (_, at) = self.mut_place(q)?;
                self.assign(&at, keep)
            }
            Expr::MethodCall(m) if matches!(m.method.to_string().as_str(), "expect" | "unwrap") => {
                let Expr::MethodCall(q) = &*m.receiver else { return no(format!("assignment to `{}`", text(place))) };
                if !is_mut_place(q) {
                    return no(format!("assignment to `{}`", text(place)));
                }
                self.notes.insert("panic".into());
                let (_, at) = self.mut_place(q)?;
                self.assign(&at, v)
            }
            Expr::Call(c) if text(&c.func).replace(' ', "").ends_with("Arc::make_mut") => self.assign(&c.args[0], v),
            // A temporary, or what a lock guards: nobody reads it after.
            Expr::Call(_) | Expr::Macro(_) | Expr::Array(_) => {
                self.notes.insert("state behind a lock not kept".into());
                Ok(())
            }
            Expr::MethodCall(m) if m.args.is_empty() => {
                let (_, t) = self.ex(&m.receiver, None)?;
                let Ty::Named(id) = &t else { return no(format!("assignment to `{}`", text(place))) };
                let Some(body) = self.world.accessor(id, &m.method.to_string()) else {
                    if self.world.gives_guard(id, &m.method.to_string()) {
                        self.notes.insert("state behind a lock not kept".into());
                        return Ok(());
                    }
                    return no(format!("assignment to `{}`", text(place)));
                };
                let new = self.temp();
                let vt = self.ex(place, None)?.1;
                self.line(format!("let {new} := {}", strip(&v)));
                self.vars.push(Vec::new());
                let held = self.held(&new, vt)?;
                self.alias("self", &m.receiver)?;
                let e = stored(&body, &held);
                self.effects = true;
                let r = self.stmt(&e, &Dest::Drop);
                self.vars.pop();
                r
            }
            Expr::Paren(p) => self.assign(&p.expr, v),
            Expr::Reference(r) => self.assign(&r.expr, v),
            Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => self.assign(&u.expr, v),
            Expr::Path(p) => {
                let n = p.path.get_ident().ok_or("assignment to a path")?.to_string();
                let var = self.var(&n).cloned().ok_or("assignment to an unknown name")?;
                if let Some(a) = var.alias {
                    return self.assign(&a.place, v);
                }
                if var.outer {
                    return no("closure that changes a captured variable");
                }
                self.line(format!("{} := {}", var.lean, strip(&v)));
                if let Some((place, pat)) = var.owner {
                    let back = pattern_value(&pat).ok_or("&mut pattern")?;
                    let (v, _) = self.ex(&back, None)?;
                    self.assign(&place, v)?;
                }
                Ok(())
            }
            Expr::Index(i) => {
                let (a, at) = self.ex(&i.expr, None)?;
                if let (Expr::Range(r), Ty::Str) = (&*i.index, &at) {
                    let (lo, hi) = self.str_range(&a, r)?;
                    return self.assign(&i.expr, format!("(Rs.sliceStr {a} 0 {lo} ++ {v} ++ Rs.sliceStr {a} {hi} (Rs.slen {a}))"));
                }
                if let Expr::Range(r) = &*i.index {
                    let lo = match &r.start {
                        Some(e) => self.ex(e, Some(&USIZE))?.0,
                        None => "0".into(),
                    };
                    return self.assign(&i.expr, format!("(Rs.blit {a} {lo} {v})"));
                }
                if let Ty::Map(kt, _, o) = &at {
                    let (k, _) = self.ex(&i.index, Some(kt))?;
                    let f = self.key_order(kt, *o)?;
                    return self.assign(&i.expr, format!("(Rs.mapPut {f} {a} {k} {v})"));
                }
                let (k, _) = self.ex(&i.index, Some(&USIZE))?;
                self.assign(&i.expr, format!("(Rs.setIdx {a} {k} {v})"))
            }
            Expr::Field(f) => {
                let (b, t) = self.ex(&f.base, None)?;
                match &f.member {
                    syn::Member::Named(n) => {
                        let lt = self.lean_ty(&t)?;
                        self.assign(&f.base, format!("({{ {b} with {} := {} }} : {lt})", ident(&n.to_string()), strip(&v)))
                    }
                    syn::Member::Unnamed(i) => match &t {
                        Ty::Tuple(ts) => {
                            let k = i.index as usize;
                            let mut parts = Vec::new();
                            for j in 0..ts.len() {
                                let mut s = b.clone();
                                for _ in 0..j {
                                    s = format!("{s}.2");
                                }
                                parts.push(if j == k {
                                    v.clone()
                                } else if j + 1 < ts.len() {
                                    format!("{s}.1")
                                } else {
                                    s
                                });
                            }
                            self.assign(&f.base, format!("({})", parts.join(", ")))
                        }
                        Ty::Named(_) => {
                            let lt = self.lean_ty(&t)?;
                            self.assign(&f.base, format!("({{ {b} with f{} := {} }} : {lt})", i.index, strip(&v)))
                        }
                        _ => no("assignment to a tuple field"),
                    },
                }
            }
            other => no(format!("assignment to `{}`", text(other))),
        }
    }

    fn if_stmt(&mut self, i: &syn::ExprIf, dest: &Dest) -> R<()> {
        self.effects = true;
        if let Expr::Let(l) = &*i.cond {
            if let Some(()) = self.if_let_mut(i, l, dest)? {
                return Ok(());
            }
            let (v, t) = self.ex(lent(&l.expr), None)?;
            let other = match &i.else_branch {
                Some((_, e)) => Body::Expr(e),
                None => Body::Nothing,
            };
            let any: Pat = syn::parse_quote!(_);
            let v = if special(&l.pat) {
                let x = self.temp();
                self.line(format!("let {x} := {}", strip(&v)));
                x
            } else {
                strip(&v).to_owned()
            };
            let mut arms = vec![Arm { pat: &l.pat, guard: None, body: Body::Block(&i.then_branch) }];
            if !irrefutable(&l.pat) {
                arms.push(Arm { pat: &any, guard: None, body: other });
            }
            let was = std::mem::replace(&mut self.partial_arms, false);
            let place = std::mem::replace(&mut self.matched, Some((*l.expr).clone()));
            let r = self.arms_stmt(&v, &t, &arms, dest);
            self.matched = place;
            self.partial_arms = was;
            return r;
        }
        if matches!(&*i.cond, Expr::Binary(b) if has_let(b)) {
            return no("let chain");
        }
        let c = self.cond(&i.cond)?;
        self.line(format!("if {} then", strip(&c)));
        self.sub(|t| t.block(&i.then_branch, dest))?;
        if let Some((_, e)) = &i.else_branch {
            self.line("else");
            self.sub(|t| t.branch(e, dest))?;
        }
        Ok(())
    }

    /// `if let Some(x) = a.last_mut()`, `a.first_mut()`, `a.get_mut(i)`: `x` is a place in `a`.
    fn if_let_mut(&mut self, i: &syn::ExprIf, l: &syn::ExprLet, dest: &Dest) -> R<Option<()>> {
        let (Expr::MethodCall(m), Pat::TupleStruct(p)) = (&*l.expr, &*l.pat) else { return Ok(None) };
        let name = m.method.to_string();
        if !is_mut_place(m) || !p.path.is_ident("Some") {
            return Ok(None);
        }
        let q = &p.elems[0];
        self.vars.push(Vec::new());
        let (has, place) = self.mut_place(m)?;
        self.line(format!("if {has} then"));
        self.sub(|t| {
            t.lend(q, &place)?;
            t.block(&i.then_branch, dest)
        })?;
        self.vars.pop();
        if let Some((_, e)) = &i.else_branch {
            self.line("else");
            self.sub(|t| t.branch(e, dest))?;
        }
        Ok(Some(()))
    }

    /// `f(a, |w| body)?`, or `f(a, |w| body)` as the last value, for an `f` that takes an `FnOnce(&mut W)` and
    /// calls it once, `write(&mut w)?;`: the body of `f`, with the closure written in its place. A `?` in either
    /// then leaves the caller, as it does in Rust.
    fn with_writer(&self, e: &Expr) -> Option<Expr> {
        let (e, tried) = match e {
            Expr::Try(t) => (&*t.expr, true),
            e => (e, false),
        };
        let Expr::Call(c) = e else { return None };
        let Expr::Path(p) = &*c.func else { return None };
        let segs = Self::path_segments(&p.path);
        let (module, name) = self.krate().resolve(&self.module, &segs)?;
        if module != self.module {
            return None;
        }
        let Some(crate::world::Def::Fn(sig, body, None)) = self.world.defs.get(&Id { module, name }) else { return None };
        let writes = |t: &syn::Type| text(t).replace(' ', "").starts_with("implFnOnce(&mut");
        let mut names = std::collections::BTreeMap::new();
        let mut hole = None;
        let mut out: Block = syn::parse_quote!({});
        for (input, a) in sig.inputs.iter().zip(&c.args) {
            let syn::FnArg::Typed(t) = input else { return None };
            let Pat::Ident(n) = &*t.pat else { return None };
            let n = n.ident.to_string();
            match (a, a_name(a)) {
                (Expr::Closure(f), _) if writes(&t.ty) => hole = Some((n, f)),
                (_, Some(a)) => {
                    names.insert(n, a);
                }
                _ => {
                    let held = quote::format_ident!("{n}_c");
                    names.insert(n, held.to_string());
                    out.stmts.push(syn::parse_quote!(let #held = #a;));
                }
            }
        }
        let (hole, f) = hole?;
        for s in &body.stmts {
            if let Stmt::Local(l) = s {
                if let Pat::Ident(n) = &l.pat {
                    names.insert(n.ident.to_string(), format!("{}_c", n.ident));
                }
            }
        }
        let last = body.stmts.len().checked_sub(1)?;
        for (k, s) in body.stmts.iter().enumerate() {
            let call = match s {
                Stmt::Expr(Expr::Try(t), Some(_)) => match &*t.expr {
                    Expr::Call(q) if a_name(&q.func).as_deref() == Some(hole.as_str()) => Some(q),
                    _ => None,
                },
                _ => None,
            };
            if let Some(q) = call {
                let w = a_name(lent(&q.args[0]))?;
                let Pat::Ident(own) = &f.inputs[0] else { return None };
                let one = std::collections::BTreeMap::from([(own.ident.to_string(), names.get(&w).cloned().unwrap_or(w))]);
                let mut inner: Block = match &*f.body {
                    Expr::Block(b) => renamed(&b.block, &one)?,
                    e => {
                        let e: Expr = renamed(e, &one)?;
                        syn::parse_quote!({ #e })
                    }
                };
                let Some(Stmt::Expr(end, None)) = inner.stmts.pop() else { return None };
                inner.stmts.push(syn::parse_quote!(#end?;));
                out.stmts.append(&mut inner.stmts);
                continue;
            }
            let s: Block = renamed(&syn::parse_quote!({ #s }), &names)?;
            let mut s = s.stmts;
            if let (true, true, Some(Stmt::Expr(Expr::Call(v), None))) = (tried, k == last, s.first_mut()) {
                if a_name(&v.func).as_deref() != Some("Ok") {
                    return None;
                }
                let v = v.args[0].clone();
                s = vec![Stmt::Expr(v, None)];
            }
            out.stmts.append(&mut s);
        }
        Some(Expr::Block(syn::ExprBlock { attrs: vec![], label: None, block: out }))
    }

    /// `f(a)` with `let mut f = |x| ...`: `{ let x = a; ... }`.
    fn inlined(&self, e: &Expr) -> R<Option<Expr>> {
        let Expr::Call(c) = e else { return Ok(None) };
        let Expr::Path(p) = &*c.func else { return Ok(None) };
        let Some(f) = p.path.get_ident().and_then(|i| self.var(&i.to_string())).and_then(|v| v.inline.clone()) else {
            return Ok(None);
        };
        struct Returns(bool);
        impl<'e> syn::visit::Visit<'e> for Returns {
            fn visit_expr_return(&mut self, _: &'e syn::ExprReturn) {
                self.0 = true;
            }
            fn visit_expr_try(&mut self, _: &'e syn::ExprTry) {
                self.0 = true;
            }
            fn visit_expr_closure(&mut self, _: &'e syn::ExprClosure) {}
        }
        let mut r = Returns(false);
        syn::visit::Visit::visit_expr(&mut r, &f.body);
        if r.0 {
            return no("early exit of a closure that changes a captured variable");
        }
        let mut b: Block = syn::parse_quote!({});
        for (p, a) in f.inputs.iter().zip(&c.args) {
            b.stmts.push(syn::parse_quote!(let #p = #a;));
        }
        let body = &f.body;
        b.stmts.push(Stmt::Expr(syn::parse_quote!(#body), None));
        Ok(Some(Expr::Block(syn::ExprBlock { attrs: vec![], label: None, block: b })))
    }

    /// `*m.entry(k).or_insert(0) += 1`, `m.entry(k).or_default().push(x)`: the same on the place `m[k]`.
    fn without_entry(&mut self, e: &Expr) -> R<Option<Expr>> {
        let inner = |e: &Expr| match e {
            Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => entry_place(&u.expr),
            e => entry_place(e),
        };
        match e {
            Expr::Assign(a) => {
                let Some(m) = inner(&a.left) else { return Ok(None) };
                let mut a = a.clone();
                a.left = Box::new(self.entry(&m)?);
                Ok(Some(Expr::Assign(a)))
            }
            Expr::Binary(a) if is_assign(&a.op) => {
                let Some(m) = inner(&a.left) else { return Ok(None) };
                let mut a = a.clone();
                a.left = Box::new(self.entry(&m)?);
                Ok(Some(Expr::Binary(a)))
            }
            Expr::MethodCall(c) => {
                let Some(m) = entry_place(&c.receiver) else { return Ok(None) };
                let mut c = c.clone();
                c.receiver = Box::new(self.entry(&m)?);
                Ok(Some(Expr::MethodCall(c)))
            }
            _ => Ok(None),
        }
    }

    /// `m.entry(k).or_insert(v)`: puts the value if there is none, and gives the place `m[k]`.
    pub fn entry(&mut self, m: &syn::ExprMethodCall) -> R<Expr> {
        let Expr::MethodCall(q) = &*m.receiver else { unreachable!() };
        if !self.lift {
            return no("entry inside an expression");
        }
        self.effects = true;
        let (_, t) = self.ex(&q.receiver, None)?;
        let Ty::Map(kt, vt, _) = &t else { return no("entry of an unknown type") };
        let (k, _) = self.ex(&q.args[0], Some(kt))?;
        let ke = self.held(&k, (**kt).clone())?;
        let (kl, _) = self.ex(&ke, None)?;
        let (a, _) = self.ex(&q.receiver, None)?;
        let recv = &q.receiver;
        let place: Expr = syn::parse_quote!(#recv[#ke]);
        self.line(format!("if ¬ Rs.mapHas {a} {kl} then"));
        self.sub(|me| {
            let v = match (m.method.to_string().as_str(), m.args.first()) {
                ("or_insert", Some(e)) => me.ex(e, Some(vt))?.0,
                ("or_insert_with", Some(Expr::Closure(c))) => me.ex(&c.body, Some(vt))?.0,
                ("or_insert_with", Some(Expr::Path(_))) | ("or_default", _) => "default".into(),
                _ => return no("or_insert_with"),
            };
            me.assign(&place, v)
        })?;
        Ok(place)
    }

    /// `a.last_mut()`: whether there is one, and the place.
    fn mut_place(&mut self, m: &syn::ExprMethodCall) -> R<(String, Expr)> {
        let name = m.method.to_string();
        let (a, t) = self.ex(&m.receiver, None)?;
        let recv = &m.receiver;
        if let Ty::Map(kt, _, _) = &t {
            let (k, _) = self.ex(&m.args[0], Some(kt))?;
            let ke = self.held(&k, (**kt).clone())?;
            let (kl, _) = self.ex(&ke, None)?;
            return Ok((format!("Rs.mapHas {a} {kl}"), syn::parse_quote!(#recv[#ke])));
        }
        if let (Ty::Str, Some(Expr::Range(r))) = (&t, m.args.first()) {
            let (lo, hi) = self.str_range(&a, r)?;
            return Ok((format!("(Rs.getStr {a} {lo} {hi}).isSome"), syn::parse_quote!(#recv[#r])));
        }
        if let ("find", Expr::MethodCall(q)) = (name.as_str(), &*m.receiver) {
            if q.method == "iter_mut" {
                let recv = &q.receiver;
                let (a, t) = self.ex(recv, None)?;
                let (f, _) = self.test_fun(&m.args[0], &[t.elem()])?;
                let ke = self.held(&format!("(Int.ofNat (({a}.findIdx? {f}).getD {a}.size))"), USIZE)?;
                let (kl, _) = self.ex(&ke, None)?;
                return Ok((format!("{kl} < Int.ofNat {a}.size"), syn::parse_quote!(#recv[#ke])));
            }
        }
        if !matches!(t, Ty::Arr(_)) {
            return no("get_mut of an unknown type");
        }
        let k = match name.as_str() {
            "first_mut" => "(0 : Int)".to_owned(),
            "last_mut" => format!("(Int.ofNat {a}.size - 1)"),
            _ => self.ex(&m.args[0], Some(&USIZE))?.0,
        };
        let ke = self.held(&k, USIZE)?;
        let (kl, _) = self.ex(&ke, None)?;
        Ok((format!("0 ≤ {kl} ∧ {kl} < Int.ofNat {a}.size"), syn::parse_quote!(#recv[#ke])))
    }

    /// The names of a pattern are places inside `place`.
    fn lend(&mut self, p: &Pat, place: &Expr) -> R<()> {
        match p {
            Pat::Ident(x) => self.alias(&x.ident.to_string(), place),
            Pat::Reference(r) => self.lend(&r.pat, place),
            _ => self.destructure(place, p),
        }
    }

    /// The other side of an `if`, or the body of an arm, without the extra scope of a block statement.
    fn branch(&mut self, e: &Expr, dest: &Dest) -> R<()> {
        if let Expr::Block(b) = e {
            return self.block(&b.block, dest);
        }
        let before = self.lines.len();
        self.vars.push(Vec::new());
        let r = self.stmt(e, dest);
        self.vars.pop();
        r?;
        if self.lines.len() == before {
            self.line("pure ()");
        }
        Ok(())
    }

    fn match_stmt(&mut self, m: &syn::ExprMatch, dest: &Dest) -> R<()> {
        self.effects = true;
        if let (Expr::MethodCall(q), [some, none]) = (&*m.expr, m.arms.as_slice()) {
            let first = matches!(&some.pat, Pat::TupleStruct(p) if p.path.is_ident("Some"));
            if first && none.guard.is_none() && is_mut_place(q) {
                let (p, a, b, e) = (&some.pat, &some.body, &none.body, &m.expr);
                let i: syn::ExprIf = match &some.guard {
                    Some((_, g)) => syn::parse_quote!(if let #p = #e { if #g { #a } else { #b } } else { #b }),
                    None => syn::parse_quote!(if let #p = #e { #a } else { #b }),
                };
                return self.if_stmt(&i, dest);
            }
        }
        let (s, st) = self.ex(lent(&m.expr), None)?;
        let s = if m.arms.iter().any(|a| a.guard.is_some() || special(&a.pat)) {
            let v = self.temp();
            self.line(format!("let {v} := {}", strip(&s)));
            v
        } else {
            strip(&s).to_owned()
        };
        let arms: Vec<Arm> = m.arms.iter().map(|a| Arm { pat: &a.pat, guard: a.guard.as_ref().map(|g| &*g.1), body: Body::Expr(&a.body) }).collect();
        let was = std::mem::replace(&mut self.partial_arms, false);
        let place = std::mem::replace(&mut self.matched, Some((*m.expr).clone()));
        let r = self.arms_stmt(&s, &st, &arms, dest);
        self.matched = place;
        self.partial_arms = was;
        r
    }

    /// `match &mut x { V(y) => y.f = 1 }`: `y` is a local that writes `x := V y` whenever it changes.
    /// Gives the lines that make the locals, for [`Self::prune`].
    fn own(&mut self, pat: &Pat, place: &Expr) -> R<Vec<(usize, String)>> {
        let (place, lent) = match place {
            Expr::Reference(r) => ((*r.expr).clone(), r.mutability.is_some()),
            Expr::MethodCall(m) if m.method == "as_mut" && m.args.is_empty() => ((*m.receiver).clone(), true),
            e => (e.clone(), false),
        };
        let mut names = Vec::new();
        bound(pat, &mut names);
        let scope = self.vars.pop().expect("the scope of the pattern");
        let base = root(&place).and_then(|n| self.var(&n).cloned());
        let place = match &base {
            Some(b) if names.contains(&b.name) => {
                let hidden = format!("{}__outer", b.name);
                self.vars.last_mut().expect("a scope").push(Var { name: hidden.clone(), ..b.clone() });
                rename_root(&place, &hidden)
            }
            _ => place,
        };
        let frozen = self.freeze(&place);
        self.vars.push(scope);
        let Some(base) = base else { return Ok(vec![]) };
        let mutable = lent || self.back.contains(&base.lean) || base.alias.is_some() || base.owner.is_some();
        if !mutable || base.outer || pattern_value(pat).is_none() {
            return Ok(vec![]);
        }
        let Ok(place) = frozen else { return Ok(vec![]) };
        let mut out = Vec::new();
        for n in names {
            let v = self.var(&n).map(|v| v.lean.clone()).ok_or("&mut pattern")?;
            out.push((self.lines.len(), v.clone()));
            self.line(format!("let mut {v} := {v}"));
            let pat = pat.clone();
            let var = self.vars.iter_mut().rev().flat_map(|s| s.iter_mut().rev()).find(|x| x.name == n).expect("just bound");
            var.owner = Some((place.clone(), pat));
        }
        Ok(out)
    }

    /// Takes back the locals of [`Self::own`] nothing changed.
    fn prune(&mut self, owned: Vec<(usize, String)>) {
        for (k, v) in owned.into_iter().rev() {
            let set = format!("{v} := ");
            if self.lines[k + 1..].iter().any(|l| l.trim_start().starts_with(&set)) {
                self.effects = true;
            } else {
                self.lines.remove(k);
            }
        }
    }

    fn arm_body(&mut self, b: &Body, dest: &Dest) -> R<()> {
        let was = std::mem::replace(&mut self.partial_arms, false);
        let place = self.matched.take();
        let r = self.arm_body_in(b, dest);
        self.matched = place;
        self.partial_arms = was;
        r
    }

    fn arm_body_in(&mut self, b: &Body, dest: &Dest) -> R<()> {
        match b {
            Body::Expr(e) => self.branch(e, dest),
            Body::Block(b) => self.block(b, dest),
            Body::Nothing => {
                self.line("pure ()");
                Ok(())
            }
        }
    }

    /// The parts of a pattern Lean cannot say, taken out under a name of their own.
    fn desugar(&mut self, p: &Pat, out: &mut Vec<(String, Pat)>) -> Pat {
        match p {
            _ if is_special_leaf(p) || self.names_const(p) => {
                self.fresh += 1;
                let n = format!("part__{}", self.fresh);
                out.push((n.clone(), p.clone()));
                syn::parse::Parser::parse_str(Pat::parse_single, &n).expect("an identifier")
            }
            Pat::Paren(q) => self.desugar(&q.pat, out),
            Pat::Reference(q) => self.desugar(&q.pat, out),
            Pat::Tuple(q) => {
                let mut q = q.clone();
                q.elems = q.elems.iter().map(|p| self.desugar(p, out)).collect();
                Pat::Tuple(q)
            }
            Pat::TupleStruct(q) => {
                let mut q = q.clone();
                q.elems = q.elems.iter().map(|p| self.desugar(p, out)).collect();
                Pat::TupleStruct(q)
            }
            Pat::Struct(q) => {
                let mut q = q.clone();
                for f in &mut q.fields {
                    f.pat = Box::new(self.desugar(&f.pat, out));
                }
                Pat::Struct(q)
            }
            Pat::Or(q) if special(p) => {
                self.fresh += 1;
                let n = format!("part__{}", self.fresh);
                let _ = q;
                out.push((n.clone(), p.clone()));
                syn::parse::Parser::parse_str(Pat::parse_single, &n).expect("an identifier")
            }
            p => p.clone(),
        }
    }

    fn names_const(&self, p: &Pat) -> bool {
        match p {
            Pat::Ident(i) => i.ident != "None" && self.is_const_pat(&i.ident.to_string()),
            Pat::Path(q) => {
                let segs = Self::path_segments(&q.path);
                match self.owner(&segs[..segs.len() - 1]) {
                    Some(o) if self.world.is_enum(&o) && self.world.variant(&o, segs.last().unwrap()).is_ok() => false,
                    Some(o) => self
                        .world
                        .const_ty(&Id { module: o.module, name: format!("{}::{}", o.name, segs.last().unwrap()) })
                        .is_some(),
                    None => self
                        .krate()
                        .resolve(&self.module, &segs)
                        .is_some_and(|(m, n)| self.world.const_ty(&Id { module: m, name: n }).is_some()),
                }
            }
            _ => false,
        }
    }

    /// What must hold for the parts taken out, and what they bind.
    fn parts(&mut self, parts: &[(String, Pat)]) -> R<(Vec<String>, String)> {
        let mut conds = Vec::new();
        let mut binds = String::new();
        for (n, p) in parts {
            let v = self.var(n).cloned().ok_or("pattern part")?;
            let (c, b) = self.pat_test(p, &v.lean, &v.ty)?;
            conds.extend(c);
            binds.push_str(&b);
        }
        Ok((conds, binds))
    }

    /// Lean has no guards, ranges, constants or `..` in its patterns: such an arm tests them after the
    /// match, and goes on with the arms after it when they fail.
    fn arms_stmt(&mut self, s: &str, st: &Ty, arms: &[Arm], dest: &Dest) -> R<()> {
        let Some(first) = arms.first() else {
            self.panic();
            return Ok(());
        };
        let whole = self.partial_arms;
        let mut taken = Vec::new();
        let plain = self.desugar(first.pat, &mut taken);
        if irrefutable(&plain) && (first.guard.is_some() || !taken.is_empty()) {
            self.vars.push(Vec::new());
            let (p, muts) = self.pat(&plain, st)?;
            if p != "_" {
                self.line(format!("let {p} := {s}"));
            }
            self.remut(&muts)?;
            self.tested(&taken, s, st, arms, dest)?;
            self.vars.pop();
            return Ok(());
        }
        self.line(format!("match {s} with"));
        for (k, a) in arms.iter().enumerate() {
            let mut taken = Vec::new();
            let plain = self.desugar(a.pat, &mut taken);
            let tested = a.guard.is_some() || !taken.is_empty();
            if tested && irrefutable(&plain) {
                self.line("| _ =>");
                return self.sub(|t| t.arms_stmt(s, st, &arms[k..], dest));
            }
            self.vars.push(Vec::new());
            let (p, muts) = self.arm(&plain, st)?;
            self.line(format!("| {p} =>"));
            self.sub(|t| {
                t.remut(&muts)?;
                let owned = match t.matched.clone() {
                    Some(p) => t.own(&plain, &p)?,
                    None => vec![],
                };
                if tested {
                    t.tested(&taken, s, st, &arms[k..], dest)?;
                } else {
                    t.arm_body(&a.body, dest)?;
                }
                t.prune(owned);
                Ok(())
            })?;
            self.vars.pop();
            if tested {
                self.line("| _ =>");
                // `left` takes a scope away.
                self.vars.push(Vec::new());
                let r = self.sub(|t| t.left(s, st, &arms[k + 1..], dest));
                self.vars.pop();
                return r;
            }
            if whole && k + 1 == arms.len() && !irrefutable(a.pat) {
                self.line("| _ =>");
                self.sub(|t| {
                    t.panic();
                    Ok(())
                })?;
            }
        }
        Ok(())
    }

    fn tested(&mut self, taken: &[(String, Pat)], s: &str, st: &Ty, arms: &[Arm], dest: &Dest) -> R<()> {
        let (mut conds, binds) = self.parts(taken)?;
        if let Some(g) = arms[0].guard {
            let was = std::mem::replace(&mut self.lift, false);
            let g = self.cond(g);
            self.lift = was;
            conds.push(if binds.is_empty() { g? } else { format!("({binds}{})", g?) });
        }
        if conds.is_empty() {
            conds.push("True".into());
        }
        self.line(format!("if {} then", conds.join(" ∧ ")));
        self.sub(|t| {
            for b in binds.split_terminator("; ") {
                t.line(b);
            }
            t.arm_body(&arms[0].body, dest)
        })?;
        self.line("else");
        self.sub(|t| t.left(s, st, &arms[1..], dest))
    }

    /// The arms a failed test leaves.
    fn left(&mut self, s: &str, st: &Ty, arms: &[Arm], dest: &Dest) -> R<()> {
        let was = std::mem::replace(&mut self.partial_arms, true);
        let scope = self.vars.pop().expect("the scope of the arm");
        let r = self.arms_stmt(s, st, arms, dest);
        self.vars.push(scope);
        self.partial_arms = was;
        r
    }

    /// The items of an iterator at round `k`, bound to `p`: places for what is mutable, values for the rest.
    fn item_at(&mut self, e: &Expr, p: &Pat, k: &Expr, kl: &str) -> R<()> {
        match e {
            Expr::Paren(q) => return self.item_at(&q.expr, p, k, kl),
            Expr::Reference(r) if r.mutability.is_some() => {
                let Pat::Ident(i) = p else {
                    let a = &r.expr;
                    return self.destructure(&syn::parse_quote!(#a[#k]), p);
                };
                let a = &r.expr;
                return self.alias(&i.ident.to_string(), &syn::parse_quote!(#a[#k]));
            }
            Expr::MethodCall(m) if m.method == "iter_mut" => {
                let a = &m.receiver;
                return self.item_at(&syn::parse_quote!(&mut #a), p, k, kl);
            }
            Expr::MethodCall(m) if m.method == "chunks_mut" => {
                let Pat::Ident(i) = p else { return no("chunks_mut pattern") };
                let a = &m.receiver;
                let (al, _) = self.ex(a, None)?;
                let (cl, _) = self.ex(&m.args[0], Some(&USIZE))?;
                let lo = self.held(&format!("({kl} * {cl})"), USIZE)?;
                let hi = self.held(&format!("(Rs.imin (({kl} + 1) * {cl}) (Int.ofNat {al}.size))"), USIZE)?;
                return self.alias(&i.ident.to_string(), &syn::parse_quote!(#a[#lo..#hi]));
            }
            Expr::MethodCall(m) if m.method == "enumerate" && has_iter_mut(&m.receiver) => {
                let Pat::Tuple(t) = p else { return no("enumerate pattern") };
                let (s, _) = self.pat(&t.elems[0], &USIZE)?;
                if s != "_" {
                    self.line(format!("let {s} := {kl}"));
                }
                return self.item_at(&m.receiver, &t.elems[1], k, kl);
            }
            Expr::MethodCall(m) if m.method == "zip" && has_iter_mut(e) => {
                let Pat::Tuple(t) = p else { return no("zip pattern") };
                self.item_at(&m.receiver, &t.elems[0], k, kl)?;
                return self.item_at(&m.args[0], &t.elems[1], k, kl);
            }
            _ if has_iter_mut(e) => return no("iter_mut adapter"),
            _ if self.is_mut_param(e) => return self.item_at(&syn::parse_quote!(&mut #e), p, k, kl),
            _ => {}
        }
        let (a, t) = self.ex(e, None)?;
        if !matches!(t, Ty::Arr(_)) {
            return no("zip over an unknown type");
        }
        let (s, muts) = self.pat(p, &t.elem())?;
        if s != "_" {
            self.line(format!("let {s} := Rs.idx {a} {kl}"));
        }
        self.remut(&muts)
    }

    fn destructure(&mut self, place: &Expr, p: &Pat) -> R<()> {
        let Pat::Tuple(t) = p else { return no("iter_mut pattern") };
        for (i, q) in t.elems.iter().enumerate() {
            let i = syn::Index::from(i);
            match q {
                Pat::Wild(_) => {}
                Pat::Ident(x) => self.alias(&x.ident.to_string(), &syn::parse_quote!(#place.#i))?,
                _ => return no("iter_mut pattern"),
            }
        }
        Ok(())
    }

    fn is_mut_param(&self, e: &Expr) -> bool {
        let Expr::Path(p) = e else { return false };
        let Some(v) = p.path.get_ident().and_then(|i| self.var(&i.to_string())) else { return false };
        self.back.contains(&v.lean) && matches!(v.ty, Ty::Arr(_))
    }

    fn rounds(&mut self, e: &Expr) -> R<String> {
        Ok(match e {
            Expr::Paren(q) => self.rounds(&q.expr)?,
            Expr::Reference(r) => format!("(Int.ofNat {}.size)", self.ex(&r.expr, None)?.0),
            Expr::MethodCall(m) if m.method == "iter_mut" => format!("(Int.ofNat {}.size)", self.ex(&m.receiver, None)?.0),
            Expr::MethodCall(m) if m.method == "chunks_mut" => {
                let (a, _) = self.ex(&m.receiver, None)?;
                let (c, _) = self.ex(&m.args[0], Some(&USIZE))?;
                format!("((Int.ofNat {a}.size + {c} - 1) / {c})")
            }
            Expr::MethodCall(m) if m.method == "enumerate" => self.rounds(&m.receiver)?,
            Expr::MethodCall(m) if m.method == "zip" => {
                format!("(Rs.imin {} {})", self.rounds(&m.receiver)?, self.rounds(&m.args[0])?)
            }
            _ if has_iter_mut(e) => return no("iter_mut adapter"),
            _ => format!("(Int.ofNat {}.size)", self.ex(e, None)?.0),
        })
    }

    fn for_mut(&mut self, f: &syn::ExprForLoop) -> R<()> {
        let n = self.rounds(&f.expr)?;
        self.vars.push(Vec::new());
        self.fresh += 1;
        let name = format!("round__{}", self.fresh);
        let k = self.temp();
        self.vars.last_mut().unwrap().push(Var { name: name.clone(), lean: k.clone(), mutable: false, ty: USIZE, alias: None, inline: None, outer: false, owner: None });
        let ke: Expr = syn::parse_str(&name).map_err(|e| e.to_string())?;
        self.line(format!("for {k} in Rs.rangeI 0 {n} do"));
        let r = self.sub(|t| {
            t.item_at(&f.expr, &f.pat, &ke, &k)?;
            t.block(&f.body, &Dest::Drop)
        });
        self.vars.pop();
        r
    }

    fn for_stmt(&mut self, f: &syn::ExprForLoop) -> R<()> {
        self.effects = true;
        if f.label.is_some() {
            return no("labelled loop");
        }
        if let (Expr::MethodCall(m), Pat::Ident(x)) = (&*f.expr, &*f.pat) {
            if let (true, true, Some(Expr::Closure(c))) = (m.method == "filter", has_iter_mut(&m.receiver), m.args.first()) {
                let (p, test, x) = (&c.inputs[0], &c.body, &x.ident);
                let mut g = f.clone();
                g.expr = m.receiver.clone();
                g.body.stmts.insert(0, syn::parse_quote!(if !{ let #p = &#x; #test } { continue; }));
                return self.for_mut(&g);
            }
        }
        if has_iter_mut(&f.expr) || self.is_mut_param(&f.expr) {
            return self.for_mut(f);
        }
        let (v, t) = self.ex(&f.expr, None)?;
        let t = match t {
            Ty::Map(k, v, _) => Ty::Arr(Box::new(Ty::Tuple(vec![*k, *v]))),
            Ty::Set(k, _) => Ty::Arr(k),
            t => t,
        };
        if !matches!(t, Ty::Arr(_)) {
            return no("for over an unknown type");
        }
        self.vars.push(Vec::new());
        let (p, muts) = self.pat(&f.pat, &t.elem())?;
        self.line(format!("for {p} in {} do", strip(&v)));
        let r = self.sub(|t| {
            t.remut(&muts)?;
            t.block(&f.body, &Dest::Drop)
        });
        self.vars.pop();
        r
    }

}

fn strip_ascription(s: &str) -> String {
    s.trim_start_matches('(').split(" :").next().unwrap_or(s).to_owned()
}

fn has_let(b: &syn::ExprBinary) -> bool {
    [&b.left, &b.right].iter().any(|e| match &***e {
        Expr::Let(_) => true,
        Expr::Binary(b) => has_let(b),
        _ => false,
    })
}

/// The value of the first `break value` of a loop body.
fn broken_value(b: &Block) -> Option<Expr> {
    struct V(Option<Expr>);
    impl<'a> syn::visit::Visit<'a> for V {
        fn visit_expr_break(&mut self, b: &'a syn::ExprBreak) {
            if self.0.is_none() {
                self.0 = b.expr.as_deref().cloned();
            }
        }
        fn visit_expr_loop(&mut self, _: &'a syn::ExprLoop) {}
        fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    }
    let mut v = V(None);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// `?` outside the closures of an expression.
fn tries(e: &Expr) -> bool {
    struct V(bool);
    impl<'a> syn::visit::Visit<'a> for V {
        fn visit_expr_try(&mut self, _: &'a syn::ExprTry) {
            self.0 = true;
        }
        fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    }
    let mut v = V(false);
    syn::visit::Visit::visit_expr(&mut v, e);
    v.0
}

/// Lean's `|` stands between whole patterns only: `Some(A | B)` is `Some(A) | Some(B)`.
fn alternatives(p: &Pat) -> Vec<Pat> {
    fn product(ps: &syn::punctuated::Punctuated<Pat, syn::Token![,]>) -> Vec<Vec<Pat>> {
        let mut out = vec![vec![]];
        for p in ps {
            let ways = alternatives(p);
            out = out
                .into_iter()
                .flat_map(|head: Vec<Pat>| {
                    ways.iter().map(move |w| {
                        let mut h = head.clone();
                        h.push(w.clone());
                        h
                    }).collect::<Vec<_>>()
                })
                .collect();
        }
        out
    }
    match p {
        Pat::Or(o) => o.cases.iter().flat_map(alternatives).collect(),
        Pat::Paren(q) => alternatives(&q.pat),
        Pat::Reference(r) => alternatives(&r.pat),
        Pat::Tuple(t) => product(&t.elems)
            .into_iter()
            .map(|v| {
                let mut t = t.clone();
                t.elems = v.into_iter().collect();
                Pat::Tuple(t)
            })
            .collect(),
        Pat::TupleStruct(t) => product(&t.elems)
            .into_iter()
            .map(|v| {
                let mut t = t.clone();
                t.elems = v.into_iter().collect();
                Pat::TupleStruct(t)
            })
            .collect(),
        _ => vec![p.clone()],
    }
}

/// `rest @ ..`.
/// `a.last_mut()`, `a.get_mut(k)`, `a.iter_mut().find(f)`: an `Option` of a place in `a`.
fn is_mut_place(m: &syn::ExprMethodCall) -> bool {
    match m.method.to_string().as_str() {
        "last_mut" | "first_mut" => true,
        "get_mut" => !m.args.is_empty(),
        "find" => matches!(&*m.receiver, Expr::MethodCall(q) if q.method == "iter_mut"),
        _ => false,
    }
}

fn lent_ref(e: &Expr) -> &Expr {
    match e {
        Expr::Reference(r) => &r.expr,
        e => e,
    }
}

/// What `&mut x` lends.
fn lent(e: &Expr) -> &Expr {
    match e {
        Expr::Reference(r) if r.mutability.is_some() => &r.expr,
        e => e,
    }
}

/// The body of an accessor, `&mut place` read as `place = v`.
fn stored(e: &Expr, v: &Expr) -> Expr {
    match e {
        Expr::Match(m) => {
            let mut m = m.clone();
            for a in &mut m.arms {
                a.body = Box::new(stored(&a.body, v));
            }
            Expr::Match(m)
        }
        Expr::Block(b) => match b.block.stmts.as_slice() {
            [Stmt::Expr(e, None)] => stored(e, v),
            _ => e.clone(),
        },
        Expr::Reference(r) => {
            let p = &r.expr;
            syn::parse_quote!(#p = #v)
        }
        p => syn::parse_quote!(#p = #v),
    }
}

fn merged(a: Option<Ty>, b: Option<Ty>) -> Option<Ty> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.or(&b)),
        (a, b) => a.or(b),
    }
}

/// `m.entry(k).or_insert(v)` and its variants, the `&mut` they give.
pub fn entry_place(e: &Expr) -> Option<syn::ExprMethodCall> {
    match e {
        Expr::Paren(p) => entry_place(&p.expr),
        Expr::MethodCall(m)
            if matches!(m.method.to_string().as_str(), "or_insert" | "or_insert_with" | "or_default")
                && matches!(&*m.receiver, Expr::MethodCall(q) if q.method == "entry") =>
        {
            Some(m.clone())
        }
        _ => None,
    }
}

fn is_rest(p: &Pat) -> Option<String> {
    match p {
        Pat::Ident(i) if matches!(&i.subpat, Some((_, s)) if matches!(&**s, Pat::Rest(_))) => Some(i.ident.to_string()),
        _ => None,
    }
}

/// Nothing in it needs a statement: no assignment, exit, loop, `?` or mutable local.
fn calm(e: &Expr) -> bool {
    struct V(bool);
    impl<'a> syn::visit::Visit<'a> for V {
        fn visit_expr(&mut self, e: &'a Expr) {
            match e {
                Expr::Assign(_) | Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) | Expr::ForLoop(_) | Expr::While(_)
                | Expr::Loop(_) | Expr::Try(_) => self.0 = false,
                Expr::Binary(b) if is_assign(&b.op) => self.0 = false,
                _ => {}
            }
            if self.0 {
                syn::visit::visit_expr(self, e);
            }
        }
        fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
            self.0 &= p.mutability.is_none();
        }
    }
    let mut v = V(true);
    syn::visit::Visit::visit_expr(&mut v, e);
    v.0
}

fn is_assign(op: &BinOp) -> bool {
    use BinOp::*;
    matches!(
        op,
        AddAssign(_) | SubAssign(_) | MulAssign(_) | DivAssign(_) | RemAssign(_) | BitXorAssign(_) | BitAndAssign(_)
            | BitOrAssign(_) | ShlAssign(_) | ShrAssign(_)
    )
}

/// Holds something Lean's patterns cannot say.
fn special(p: &Pat) -> bool {
    match p {
        _ if is_special_leaf(p) => true,
        Pat::Ident(i) => {
            let n = i.ident.to_string();
            n.len() > 1 && n.chars().all(|c| c.is_uppercase() || c == '_' || c.is_numeric())
        }
        Pat::Or(o) => o.cases.iter().any(special),
        Pat::Reference(r) => special(&r.pat),
        Pat::Paren(r) => special(&r.pat),
        Pat::Tuple(q) => q.elems.iter().any(special),
        Pat::TupleStruct(q) => q.elems.iter().any(special),
        Pat::Struct(q) => q.fields.iter().any(|f| special(&f.pat)),
        _ => false,
    }
}

/// The names a pattern binds.
fn bound(p: &Pat, out: &mut Vec<String>) {
    match p {
        Pat::Ident(i) if i.ident != "None" => out.push(i.ident.to_string()),
        Pat::Paren(q) => bound(&q.pat, out),
        Pat::Reference(q) => bound(&q.pat, out),
        Pat::Tuple(q) => q.elems.iter().for_each(|p| bound(p, out)),
        Pat::TupleStruct(q) => q.elems.iter().for_each(|p| bound(p, out)),
        Pat::Struct(q) => q.fields.iter().for_each(|f| bound(&f.pat, out)),
        _ => {}
    }
}

/// The value a pattern without holes matches.
fn pattern_value(p: &Pat) -> Option<Expr> {
    Some(match p {
        Pat::Ident(i) => {
            let i = &i.ident;
            syn::parse_quote!(#i)
        }
        Pat::Paren(q) => pattern_value(&q.pat)?,
        Pat::Tuple(q) => {
            let v = q.elems.iter().map(pattern_value).collect::<Option<Vec<_>>>()?;
            syn::parse_quote!((#(#v),*))
        }
        Pat::TupleStruct(q) => {
            let v = q.elems.iter().map(pattern_value).collect::<Option<Vec<_>>>()?;
            let p = &q.path;
            syn::parse_quote!(#p(#(#v),*))
        }
        Pat::Path(q) => Expr::Path(syn::ExprPath { attrs: vec![], qself: None, path: q.path.clone() }),
        _ => return None,
    })
}

fn root(e: &Expr) -> Option<String> {
    match e {
        Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        Expr::Field(f) => root(&f.base),
        Expr::Index(i) => root(&i.expr),
        Expr::Paren(p) => root(&p.expr),
        Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => root(&u.expr),
        Expr::Reference(r) => root(&r.expr),
        _ => None,
    }
}

struct Arm<'e> {
    pat: &'e Pat,
    guard: Option<&'e Expr>,
    body: Body<'e>,
}

enum Body<'e> {
    Expr(&'e Expr),
    Block(&'e Block),
    Nothing,
}

fn rename_root(e: &Expr, to: &str) -> Expr {
    let mut e = e.clone();
    let mut at = &mut e;
    loop {
        at = match at {
            Expr::Field(f) => &mut f.base,
            Expr::Index(i) => &mut i.expr,
            Expr::Paren(p) => &mut p.expr,
            Expr::Reference(r) => &mut r.expr,
            Expr::Unary(u) => &mut u.expr,
            Expr::MethodCall(m) => &mut m.receiver,
            Expr::Path(p) => {
                p.path = syn::Path::from(syn::Ident::new(to, proc_macro2::Span::call_site()));
                return e;
            }
            _ => return e,
        };
    }
}

fn irrefutable(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) => true,
        Pat::Ident(i) => i.ident != "None" && i.subpat.is_none(),
        Pat::Paren(q) => irrefutable(&q.pat),
        Pat::Reference(q) => irrefutable(&q.pat),
        Pat::Tuple(q) => q.elems.iter().all(irrefutable),
        _ => false,
    }
}

fn is_special_leaf(p: &Pat) -> bool {
    match p {
        Pat::Range(_) | Pat::Slice(_) => true,
        Pat::Lit(l) => matches!(l.lit, Lit::Float(_)),
        Pat::Ident(i) => i.subpat.is_some(),
        _ => false,
    }
}

/// `x.iter_mut()`, `&mut x`, and the adapters over them.
fn has_iter_mut(e: &Expr) -> bool {
    match e {
        Expr::Reference(r) => r.mutability.is_some(),
        Expr::MethodCall(m) => {
            m.method == "iter_mut" || m.method == "chunks_mut" || has_iter_mut(&m.receiver) || m.args.iter().any(|a| matches!(m.method.to_string().as_str(), "zip") && has_iter_mut(a))
        }
        _ => false,
    }
}

pub fn lean_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c.is_control() => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Lean wants a digit after the point, and no `_`.
fn float_text(s: &str) -> String {
    let s = s.replace('_', "").to_lowercase();
    let (m, e) = s.split_once('e').map_or((s.as_str(), None), |(m, e)| (m, Some(e)));
    let m = if let Some(m) = m.strip_suffix('.') {
        format!("{m}.0")
    } else if m.contains('.') {
        m.to_owned()
    } else {
        format!("{m}.0")
    };
    match e {
        Some(e) => format!("{m}e{}", e.trim_start_matches('+')),
        None => m,
    }
}

/// A double written in full: an `f32` constant keeps the value the program reads.
fn exact(v: f64) -> String {
    let s = format!("{v:.80}");
    let s = s.trim_end_matches('0');
    if s.ends_with('.') {
        format!("{s}0")
    } else {
        s.to_owned()
    }
}
