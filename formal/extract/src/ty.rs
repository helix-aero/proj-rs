//! The types the translation knows.

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Id {
    pub module: Vec<String>,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    F,
    /// `f32`: only read, then widened to `f64`.
    F32,
    /// Bits and sign of the Rust type; Lean's `Int`.
    Int(u32, bool),
    Bool,
    Str,
    Char,
    Unit,
    Tuple(Vec<Ty>),
    Arr(Box<Ty>),
    Opt(Box<Ty>),
    Res(Box<Ty>, Box<Ty>),
    Fun(Vec<Ty>, Box<Ty>),
    Named(Id),
    /// A type parameter.
    Var(String),
    /// `std::cmp::Ordering`.
    Ordering,
    /// Key, value, sorted by key.
    Map(Box<Ty>, Box<Ty>, bool),
    Set(Box<Ty>, bool),
    /// Not inferred: fine as long as nothing depends on it.
    Unknown,
}

pub const INT: Ty = Ty::Int(32, true);
pub const USIZE: Ty = Ty::Int(64, false);

impl Ty {
    pub fn is_int(&self) -> bool {
        matches!(self, Ty::Int(..))
    }
    pub fn known(&self) -> bool {
        match self {
            Ty::Unknown => false,
            Ty::Tuple(v) => v.iter().all(Ty::known),
            Ty::Arr(t) | Ty::Opt(t) => t.known(),
            Ty::Res(a, b) => a.known() && b.known(),
            Ty::Fun(a, r) => a.iter().all(Ty::known) && r.known(),
            Ty::Map(k, v, _) => k.known() && v.known(),
            Ty::Set(k, _) => k.known(),
            _ => true,
        }
    }
    pub fn elem(&self) -> Ty {
        match self {
            Ty::Arr(t) | Ty::Opt(t) => (**t).clone(),
            Ty::Res(t, _) => (**t).clone(),
            _ => Ty::Unknown,
        }
    }
    /// Replaces the type parameters found by [`Ty::unify`].
    pub fn subst(&self, m: &std::collections::BTreeMap<String, Ty>) -> Ty {
        let b = |t: &Ty| Box::new(t.subst(m));
        match self {
            Ty::Var(n) => m.get(n).cloned().unwrap_or(Ty::Unknown),
            Ty::Tuple(v) => Ty::Tuple(v.iter().map(|t| t.subst(m)).collect()),
            Ty::Arr(t) => Ty::Arr(b(t)),
            Ty::Opt(t) => Ty::Opt(b(t)),
            Ty::Res(x, y) => Ty::Res(b(x), b(y)),
            Ty::Fun(a, r) => Ty::Fun(a.iter().map(|t| t.subst(m)).collect(), b(r)),
            Ty::Map(k, v, o) => Ty::Map(b(k), b(v), *o),
            Ty::Set(k, o) => Ty::Set(b(k), *o),
            t => t.clone(),
        }
    }

    /// Finds the type parameters of `self` in `other`.
    pub fn unify(&self, other: &Ty, m: &mut std::collections::BTreeMap<String, Ty>) {
        match (self, other) {
            (Ty::Var(n), t) if t.known() => {
                m.entry(n.clone()).or_insert_with(|| t.clone());
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => a.iter().zip(b).for_each(|(a, b)| a.unify(b, m)),
            (Ty::Arr(a), Ty::Arr(b)) | (Ty::Opt(a), Ty::Opt(b)) | (Ty::Set(a, _), Ty::Set(b, _)) => a.unify(b, m),
            (Ty::Res(a, c), Ty::Res(b, d)) | (Ty::Map(a, c, _), Ty::Map(b, d, _)) => {
                a.unify(b, m);
                c.unify(d, m);
            }
            (Ty::Fun(a, c), Ty::Fun(b, d)) => {
                a.iter().zip(b).for_each(|(a, b)| a.unify(b, m));
                c.unify(d, m);
            }
            _ => {}
        }
    }

    pub fn has_var(&self) -> bool {
        match self {
            Ty::Var(_) => true,
            Ty::Tuple(v) => v.iter().any(Ty::has_var),
            Ty::Arr(t) | Ty::Opt(t) | Ty::Set(t, _) => t.has_var(),
            Ty::Res(a, b) | Ty::Map(a, b, _) => a.has_var() || b.has_var(),
            Ty::Fun(a, r) => a.iter().any(Ty::has_var) || r.has_var(),
            _ => false,
        }
    }

    /// The better known of the two.
    pub fn or(self, other: &Ty) -> Ty {
        let one = |a: Box<Ty>, b: &Ty| Box::new((*a).or(b));
        match (self, other) {
            (a, _) if a.known() => a,
            (Ty::Unknown, b) => b.clone(),
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                Ty::Tuple(a.into_iter().zip(b).map(|(a, b)| a.or(b)).collect())
            }
            (Ty::Arr(a), Ty::Arr(b)) => Ty::Arr(one(a, b)),
            (Ty::Opt(a), Ty::Opt(b)) => Ty::Opt(one(a, b)),
            (Ty::Res(a, c), Ty::Res(b, d)) => Ty::Res(one(a, b), one(c, d)),
            (a, b) if b.known() => {
                let _ = a;
                b.clone()
            }
            (a, _) => a,
        }
    }
    pub fn int_name(name: &str) -> Option<Ty> {
        Some(match name {
            "i8" => Ty::Int(8, true),
            "i16" => Ty::Int(16, true),
            "i32" => Ty::Int(32, true),
            "i64" | "isize" => Ty::Int(64, true),
            "u8" => Ty::Int(8, false),
            "u16" => Ty::Int(16, false),
            "u32" => Ty::Int(32, false),
            "u64" | "usize" => Ty::Int(64, false),
            _ => return None,
        })
    }
    pub fn bounds(bits: u32, signed: bool) -> (String, String) {
        if signed {
            (format!("(-(2 ^ {}))", bits - 1), format!("(2 ^ {} - 1)", bits - 1))
        } else {
            ("0".into(), format!("(2 ^ {bits} - 1)"))
        }
    }
}

const KEYWORDS: &[&str] = &[
    "matches", "until", "unless", "finally", "try", "catch", "throw", "nonrec", "attribute", "public", "module", "nomatch", "nofun", "suffices", "assume", "obtain", "decreasing_by", "termination_by", "end", "from", "at", "in", "fun", "let", "by", "open", "local", "section", "variable", "instance", "where", "then",
    "do", "mut", "have", "show", "def", "theorem", "example", "axiom", "class", "structure", "inductive", "namespace",
    "import", "export", "universe", "deriving", "extends", "prefix", "infix", "notation", "macro", "syntax", "with",
    "match", "if", "else", "for", "return", "partial", "unsafe", "private", "protected", "calc", "exists", "forall",
    "Type", "Prop", "Sort", "meta", "init", "initialize", "abbrev", "opaque", "set_option", "scoped", "using", "rec",
    "default", "pure", "bind", "throw", "try", "catch", "unless", "break", "continue", "nomatch", "nofun", "given", "assume", "exact", "generalizing", "hiding", "renaming", "infixl", "infixr", "postfix", "elab", "attribute", "public", "module", "include", "omit", "finally", "decreasing_by", "termination_by", "some", "none", "max", "min", "true", "false", "suffices", "id",
];

/// A Rust identifier as a Lean one.
pub fn ident(name: &str) -> String {
    let name = name.strip_prefix("r#").unwrap_or(name);
    if name == "_" {
        "_".into()
    } else if KEYWORDS.contains(&name) {
        format!("{name}'")
    } else if name.starts_with('_') {
        format!("u{name}")
    } else {
        name.to_owned()
    }
}

pub fn lean_mod(module: &[String]) -> String {
    let mut out = String::from("Gen");
    if module.is_empty() {
        out.push_str(".root");
    }
    for part in module {
        out.push('.');
        out.push_str(&ident(part));
    }
    out
}
