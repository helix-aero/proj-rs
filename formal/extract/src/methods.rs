//! The standard library: strings, characters, orderings, maps, iterators, formatting.

use crate::expr::{text, lean_string, strip, Tr, R};
use crate::ty::{Ty, USIZE};
use syn::{Expr, ExprCall, ExprMethodCall};

fn no<T>(what: impl Into<String>) -> R<T> {
    Err(what.into())
}

fn arr(t: Ty) -> Ty {
    Ty::Arr(Box::new(t))
}
fn opt(t: Ty) -> Ty {
    Ty::Opt(Box::new(t))
}

/// Methods that change their receiver.
pub const MUTATIONS: &[&str] = &[
    "clone_into", "make_ascii_lowercase", "make_ascii_uppercase", "insert_str",
    "push", "reverse", "fill", "extend", "swap", "clear", "push_str", "sort", "sort_unstable", "sort_by", "sort_unstable_by",
    "sort_by_key", "sort_unstable_by_key", "dedup", "dedup_by_key", "truncate", "resize", "retain", "insert",
    "extend_from_slice", "push_back", "push_front", "append", "copy_from_slice", "clone_from_slice", "clone_from", "get_or_insert",
];

impl Tr<'_> {
    /// A string pattern: text, character, set of characters or closure.
    fn pattern(&mut self, e: &Expr) -> R<String> {
        let mut inner = e;
        while let Expr::Reference(r) = inner {
            inner = &r.expr;
        }
        if matches!(inner, Expr::Closure(_)) || matches!(inner, Expr::Path(p) if p.path.segments.len() == 2) {
            let (f, r) = self.fun(inner, &[Ty::Char])?;
            if r == Ty::Bool {
                return Ok(format!("(Rs.pFn {f})"));
            }
        }
        let (s, t) = self.ex(inner, None)?;
        Ok(match t {
            Ty::Str => format!("(Rs.pStr {s})"),
            Ty::Char => format!("(Rs.pChar {s})"),
            Ty::Arr(c) if *c == Ty::Char => format!("(Rs.pAny {s})"),
            Ty::Fun(..) => format!("(Rs.pFn {s})"),
            _ => return no("string pattern"),
        })
    }

    /// `a.cmp(&b)` of two values.
    pub fn cmp_fn(&mut self, t: &Ty) -> R<String> {
        Ok(match t {
            Ty::Int(..) => "Rs.cmpI".into(),
            Ty::Str => "Rs.cmpS".into(),
            Ty::Char => "Rs.cmpC".into(),
            Ty::Bool => "Rs.cmpB".into(),
            Ty::Opt(t) => format!("(Rs.cmpOpt {})", self.cmp_fn(t)?),
            Ty::Arr(t) => format!("(Rs.cmpArr {})", self.cmp_fn(t)?),
            Ty::Tuple(ts) => {
                let lt = self.lean_ty(t)?;
                let mut parts = Vec::new();
                for (k, t) in ts.iter().enumerate() {
                    let mut p = ".2".repeat(k);
                    if k + 1 < ts.len() {
                        p.push_str(".1");
                    }
                    parts.push(format!("({} a{p} b{p})", self.cmp_fn(t)?));
                }
                let body = parts.into_iter().rev().reduce(|acc, p| format!("(Ordering.then {p} {acc})")).unwrap();
                format!("(fun (a b : {lt}) => {})", strip(&body))
            }
            Ty::Named(id) if self.world.is_enum(id) && !self.world.has_alpha(id) => {
                if let Some(m) = self.world.trait_method(id, "Ord", "cmp").or_else(|| self.world.method(id, "cmp")) {
                    let n = self.refer(&m);
                    return Ok(format!("({n} (α := α))"));
                }
                let n = self.refer(id);
                format!("(fun a b => Rs.cmpI ({n}.toIdx a) ({n}.toIdx b))")
            }
            Ty::Named(id) => {
                let Some(m) = self.world.trait_method(id, "Ord", "cmp").or_else(|| self.world.method(id, "cmp")) else {
                    return no(format!("order of {}", id.name));
                };
                let n = self.refer(&m);
                format!("({n} (α := α))")
            }
            _ => return no("order of an unknown type"),
        })
    }

    pub fn key_order(&mut self, t: &Ty, ordered: bool) -> R<String> {
        Ok(if ordered { format!("(some {})", self.cmp_fn(t)?) } else { "none".into() })
    }

    /// Free functions of the standard library.
    pub fn std_call(&mut self, c: &ExprCall, want: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let Expr::Path(p) = &*c.func else { return Ok(None) };
        let segs = Self::path_segments(&p.path);
        let from = usize::from(segs[0] == "std" && segs.len() > 2) * (segs.len() - 2);
        let segs = segs[from..].to_vec();
        let joined = segs.join("::");
        let a0 = c.args.first();
        Ok(Some(match joined.as_str() {
            "Arc::default" | "Rc::default" | "Mutex::default" if want.is_some_and(Ty::known) => {
                let e: Expr = syn::parse_quote!(Default::default());
                self.ex(&e, want)?
            }
            "usize::from_str_radix" | "u32::from_str_radix" | "u8::from_str_radix" | "u64::from_str_radix" | "i64::from_str_radix" => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                let (r, _) = self.ex(&c.args[1], Some(&Ty::Int(32, false)))?;
                let t = Ty::int_name(&segs[0]).expect("an integer");
                let Ty::Int(b, g) = &t else { unreachable!() };
                let (lo, hi) = Ty::bounds(*b, *g);
                (format!("(Rs.parseRadix {lo} {hi} {s} {r})"), Ty::Res(Box::new(t), Box::new(Ty::Unit)))
            }
            "f32::from_bits" => (format!("(Num.ofBits32 {} : α)", self.ex(a0.unwrap(), None)?.0), Ty::F),
            "f64::from_bits" => (format!("(Num.ofBits {} : α)", self.ex(a0.unwrap(), None)?.0), Ty::F),
            "Arc::clone" | "Rc::clone" | "Arc::unwrap_or_clone" | "Rc::new" | "Mutex::new" | "RwLock::new" | "RefCell::new" | "Cell::new"
            | "PathBuf::from" | "Path::new" | "OsString::from" | "Box::from" => self.ex(a0.unwrap(), want)?,
            "OnceLock::new" | "OnceCell::new" => ("none".into(), want.cloned().unwrap_or(Ty::Unknown)),
            "slice::from_ref" => {
                let (s, t) = self.ex(a0.unwrap(), None)?;
                (format!("#[{}]", strip(&s)), arr(t))
            }
            "PathBuf::new" | "OsString::new" => ("\"\"".into(), Ty::Str),
            "String::new" | "String::with_capacity" => ("\"\"".into(), Ty::Str),
            "String::from" | "str::to_owned" | "ToOwned::to_owned" | "Cow::Borrowed" | "Cow::Owned" | "String::from_iter" => {
                let (s, t) = self.ex(a0.unwrap(), Some(&Ty::Str))?;
                match t {
                    Ty::Str => (s, Ty::Str),
                    Ty::Char => (format!("(String.singleton {s})"), Ty::Str),
                    t if joined.starts_with("Cow") => (s, t),
                    _ => return no("String::from"),
                }
            }
            "Vec::from" => self.ex(a0.unwrap(), want)?,
            "BTreeMap::new" | "HashMap::new" | "BTreeSet::new" | "HashSet::new" | "VecDeque::new" | "HashMap::with_capacity" => {
                ("#[]".into(), want.cloned().unwrap_or(Ty::Unknown))
            }
            "std::mem::take" | "mem::take" | "std::mem::replace" | "mem::replace" => {
                let Expr::Reference(r) = a0.unwrap() else { return no("mem::take") };
                let (s, t) = self.ex(&r.expr, None)?;
                let v = match c.args.get(1) {
                    Some(e) => self.ex(e, Some(&t))?.0,
                    None => "default".into(),
                };
                let old = self.keep(&s)?;
                self.assign(&r.expr, v)?;
                (old, t)
            }
            "std::mem::swap" | "mem::swap" => {
                let (Expr::Reference(a), Expr::Reference(b)) = (&c.args[0], &c.args[1]) else { return no("mem::swap") };
                let (x, _) = self.ex(&a.expr, None)?;
                let (y, _) = self.ex(&b.expr, None)?;
                let old = self.keep(&x)?;
                self.assign(&a.expr, y)?;
                self.assign(&b.expr, old)?;
                ("()".into(), Ty::Unit)
            }
            "Some" | "Ok" | "Err" => return Ok(None),
            "char::from_u32" => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                (format!("(Rs.charOf {s})"), opt(Ty::Char))
            }
            "u32::from" | "u64::from" | "i64::from" | "i32::from" | "usize::from" if matches!(self.ex(a0.unwrap(), None), Ok((_, Ty::Char))) => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                (format!("(Rs.cp {s})"), Ty::int_name(&segs[0]).expect("an integer"))
            }
            "char::from" => {
                let (s, t) = self.ex(a0.unwrap(), None)?;
                match t {
                    Ty::Int(..) => (format!("(Char.ofNat {s}.toNat)"), Ty::Char),
                    t => (s, t),
                }
            }
            "AtomicBool::new" | "atomic::AtomicBool::new" => self.ex(a0.unwrap(), Some(&Ty::Bool))?,
            "AtomicUsize::new" | "AtomicU64::new" | "AtomicU32::new" | "atomic::AtomicUsize::new" | "atomic::AtomicU64::new" => {
                self.ex(a0.unwrap(), Some(&USIZE))?
            }
            "mem::discriminant" => {
                let (s, t) = self.ex(a0.unwrap(), None)?;
                let Ty::Named(id) = &t else { return no("discriminant") };
                let n = self.refer(id);
                (format!("(Int.ofNat ({n}.ctorIdx {s}))"), USIZE)
            }
            "str::from_utf8" | "String::from_utf8" => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                (format!("(Rs.fromUtf8 {s})"), Ty::Res(Box::new(Ty::Str), Box::new(Ty::Unit)))
            }
            "String::from_utf8_lossy" => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                self.notes.insert("lossy text cut at the first bad byte".into());
                (format!("(Rs.fromUtf8Lossy {s})"), Ty::Str)
            }
            "iter::repeat_n" => {
                let (s, t) = self.ex(a0.unwrap(), None)?;
                let (n, _) = self.ex(&c.args[1], Some(&USIZE))?;
                (format!("(Array.replicate (Int.toNat {n}) {s})"), arr(t))
            }
            "iter::once" => {
                let (s, t) = self.ex(a0.unwrap(), want.map(Ty::elem).as_ref())?;
                (format!("#[{}]", strip(&s)), arr(t))
            }
            "iter::empty" => ("#[]".into(), want.cloned().unwrap_or(arr(Ty::Unknown))),
            _ if segs.len() == 2 && matches!(segs[1].as_str(), "from_le_bytes" | "from_be_bytes") => {
                let (s, _) = self.ex(a0.unwrap(), None)?;
                let big = segs[1] == "from_be_bytes";
                let s = if big { format!("{s}.reverse") } else { s };
                match (segs[0].as_str(), Ty::int_name(&segs[0])) {
                    ("f64", _) => (format!("(Num.ofBits (Rs.leInt {s}) : α)"), Ty::F),
                    ("f32", _) => (format!("(Num.ofBits32 (Rs.leInt {s}) : α)"), Ty::F32),
                    (_, Some(t)) => {
                        let Ty::Int(b, g) = &t else { unreachable!() };
                        (if *g { format!("(Rs.wrapI {b} (Rs.leInt {s}))") } else { format!("(Rs.leInt {s})") }, t)
                    }
                    _ => return no("bytes"),
                }
            }
            "process::id" => ("Rs.World.process".into(), Ty::Int(32, false)),
            "drop" => ("()".into(), Ty::Unit),
            // Two references: the values they show, when these can be compared.
            "Arc::ptr_eq" | "ptr::eq" => {
                let (a, t) = self.ex(a0.unwrap(), None)?;
                let (b, _) = self.ex(&c.args[1], Some(&t))?;
                (format!("(Rs.same {a} {b})"), Ty::Bool)
            }
            "f32::from" => {
                let (s, t) = self.ex(a0.unwrap(), None)?;
                self.cast(s, t, Ty::F32)?
            }
            "thread::sleep" => {
                self.notes.insert("the wait is not in the model".into());
                ("()".into(), Ty::Unit)
            }
            "Weak::new" => ("none".into(), want.cloned().unwrap_or(Ty::Unknown)),
            "Duration::from_millis" => self.ex(a0.unwrap(), Some(&Ty::Int(64, false)))?,
            "Duration::from_secs" => (format!("({} * 1000)", self.ex(a0.unwrap(), Some(&Ty::Int(64, false)))?.0), Ty::Int(64, false)),
            _ if joined == "Default::default" => match want {
                Some(Ty::Named(id)) if self.world.derives_default(id) || self.world.method(id, "default").is_some() => {
                    if let Some(f) = self.world.method(id, "default") {
                        let n = self.refer(&f);
                        (format!("({n} (α := α))"), Ty::Named(id.clone()))
                    } else {
                        let t = Ty::Named(id.clone());
                        let lt = self.lean_ty(&t)?;
                        (self.world.default_value(id, &lt), t)
                    }
                }
                Some(w) if w.known() && !matches!(w, Ty::Named(_)) => ("default".into(), w.clone()),
                _ => return no("Default::default"),
            },
            _ if segs.len() == 2
                && segs[1] == "default"
                && c.args.is_empty()
                && self.owner(&segs[..1]).is_none_or(|id| self.world.method(&id, "default").is_none()) =>
            match want {
                Some(w) if w.known() && !matches!(w, Ty::Named(_)) => {
                    (if matches!(w, Ty::Str) { "\"\"".into() } else { "default".into() }, w.clone())
                }
                _ => return Ok(None),
            },
            // `str::trim(x)` is `x.trim()`.
            _ if segs.len() == 2
                && matches!(segs[0].as_str(), "ToString" | "str" | "String" | "char" | "u8" | "Vec" | "Option" | "Iterator" | "usize" | "i32" | "u32")
                && !c.args.is_empty()
                && !matches!(segs[1].as_str(), "from" | "try_from" | "from_utf8" | "from_utf8_lossy" | "from_le_bytes" | "from_be_bytes" | "from_str_radix" | "from_u32" | "from_digit" | "with_capacity") =>
            {
                let m = &p.path.segments[1].ident;
                let recv = &c.args[0];
                let rest: Vec<&Expr> = c.args.iter().skip(1).collect();
                let e: Expr = syn::parse_quote!((#recv).#m(#(#rest),*));
                self.ex(&e, want)?
            }
            _ => return Ok(None),
        }))
    }

    /// The value now, under a name an assignment does not change.
    fn keep(&mut self, s: &str) -> R<String> {
        if !self.can_lift() {
            return no("effect inside an expression");
        }
        self.effects = true;
        let t = self.temp();
        self.line(format!("let {t} := {}", strip(s)));
        Ok(t)
    }

    /// `path::method` as a function: `|x| x.method()`.
    pub fn method_value(&mut self, segs: &[String], args: &[Ty]) -> R<Option<(String, Ty)>> {
        if segs.len() != 2 && !(segs.len() > 2 && segs[0] == "std") {
            return Ok(None);
        }
        let (owner, name) = (&segs[segs.len() - 2], &segs[segs.len() - 1]);
        if !matches!(
            owner.as_str(),
            "Path" | "PathBuf" | "OsStr" | "OsString" | "str" | "String" | "char" | "u8" | "Vec" | "Option" | "Result" | "ToOwned" | "ToString" | "Into" | "AsRef" | "Clone" | "f64" | "usize" | "i32" | "u32" | "ops" | "Ord" | "PartialOrd"
        ) {
            return Ok(None);
        }
        if args.iter().any(|a| !a.known()) {
            return no("function value on an unknown type");
        }
        let m: syn::Ident = syn::parse_str(name).map_err(|e| e.to_string())?;
        let c: syn::ExprClosure = match args.len() {
            1 => syn::parse_quote!(|x__| x__.#m()),
            2 => syn::parse_quote!(|x__, y__| x__.#m(y__)),
            _ => return Ok(None),
        };
        let (s, t) = self.closure(&c, args, None)?;
        let Ty::Fun(_, r) = t else { unreachable!() };
        Ok(Some((s, *r)))
    }

    /// Methods of the standard library that `expr.rs` does not know. `None`: not one of them.
    pub fn std_method(&mut self, m: &ExprMethodCall, want: Option<&Ty>) -> R<Option<(String, Ty)>> {
        if matches!(&*m.receiver, Expr::Lit(l) if matches!(l.lit, syn::Lit::Float(_) | syn::Lit::Int(_))) {
            return Ok(None);
        }
        let name = m.method.to_string();
        // A `thread_local!`: the value it starts with.
        if name == "with" && m.args.len() == 1 && matches!(&*m.receiver, Expr::Path(_)) {
            let (s, t) = self.ex(&m.receiver, None)?;
            if matches!(&t, Ty::Named(id) if self.world.method(id, "with").is_some()) {
                return Ok(None);
            }
            self.notes.insert("flag of the thread at its first value".into());
            if text(&m.args[0]).replace(' ', "").ends_with("Cell::get") {
                return Ok(Some((s, t)));
            }
            return Ok(Some(match self.clone().fun(&m.args[0], &[t.clone()]) {
                Ok(_) => {
                    let (f, r) = self.fun(&m.args[0], &[t])?;
                    (format!("({f} {s})"), r)
                }
                // What it changes is lost with the thread.
                Err(e) if want.is_none() && !e.starts_with("type") => ("()".into(), Ty::Unit),
                Err(e) => return no(e),
            }));
        }
        let probe = self.ex(&m.receiver, None)?.1;
        match probe {
            Ty::Bool | Ty::Int(..) if name == "get" && m.args.is_empty() => Ok(Some(self.ex(&m.receiver, None)?)),
            Ty::Bool | Ty::Int(..) if name == "set" && m.args.len() == 1 => {
                self.notes.insert("flag not set".into());
                Ok(Some(("()".into(), Ty::Unit)))
            }
            Ty::Bool if name == "replace" && m.args.len() == 1 => {
                self.notes.insert("flag not set".into());
                Ok(Some(self.ex(&m.receiver, None)?))
            }
            // A lock taken by the only thread of the model.
            _ if matches!(name.as_str(), "lock" | "read" | "write" | "borrow" | "borrow_mut" | "get_mut" | "into_inner") && m.args.is_empty() && self.world_named(&probe, &name).is_none() => {
                let (s, t) = self.ex(&m.receiver, None)?;
                Ok(Some(if matches!(name.as_str(), "lock" | "read" | "write" | "into_inner") {
                    (format!("(.ok {s} : Except Unit _)"), Ty::Res(Box::new(t), Box::new(Ty::Unit)))
                } else {
                    (s, t)
                }))
            }
            Ty::Bool | Ty::Int(..) if name == "load" => Ok(Some(self.ex(&m.receiver, None)?)),
            Ty::Int(..) if matches!(name.as_str(), "fetch_add" | "fetch_sub") => {
                self.notes.insert("counter not set".into());
                Ok(Some(self.ex(&m.receiver, None)?))
            }
            Ty::Bool | Ty::Int(..) if name == "store" => {
                self.notes.insert("flag not set".into());
                Ok(Some(("()".into(), Ty::Unit)))
            }
            Ty::Str if name == "pop" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let last = self.keep(&format!("(Rs.chars {s}).back?"))?;
                self.assign(&m.receiver, format!("(String.ofList {s}.toList.dropLast)"))?;
                Ok(Some((last, opt(Ty::Char))))
            }
            Ty::Str if matches!(name.as_str(), "write_str" | "write_char") => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (a, _) = self.ex(&m.args[0], None)?;
                self.keep(&s)?;
                let new = if name == "write_str" { format!("({s} ++ {a})") } else { format!("({s}.push {a})") };
                self.assign(&m.receiver, new)?;
                Ok(Some(("(.ok ())".into(), Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Unit)))))
            }
            Ty::Str => self.str_method(m, &name, want).map(Some),
            Ty::Char => self.char_method(m, &name).map(Some),
            Ty::Ordering => self.ordering_method(m, &name).map(Some),
            Ty::Map(k, v, o) => self.map_method(m, &name, *k, *v, o),
            Ty::Set(k, o) => self.set_method(m, &name, *k, o),
            Ty::Int(b, g) => self.more_int(m, &name, Ty::Int(b, g)),
            Ty::F | Ty::F32 => self.more_float(m, &name),
            Ty::Arr(t) => self.more_array(m, &name, *t, want),
            Ty::Opt(t) => self.more_option(m, &name, *t),
            Ty::Bool | Ty::Tuple(_) if name == "cmp" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], Some(&t))?;
                let f = self.cmp_fn(&t)?;
                Ok(Some((format!("({f} {s} {b})"), Ty::Ordering)))
            }
            Ty::Named(id) if matches!(name.as_str(), "cmp" | "partial_cmp") && self.world.method(&id, &name).is_none() => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], Some(&t))?;
                let f = self.cmp_fn(&t)?;
                Ok(Some(if name == "cmp" {
                    (format!("({f} {s} {b})"), Ty::Ordering)
                } else {
                    (format!("(some ({f} {s} {b}))"), opt(Ty::Ordering))
                }))
            }
            Ty::Named(id) if name == "to_string" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let _ = id;
                Ok(Some((self.display(s, &t)?, Ty::Str)))
            }
            _ => Ok(None),
        }
    }

    /// `(a..=b).contains(&x)`.
    pub fn range_contains(&mut self, m: &ExprMethodCall) -> R<Option<(String, Ty)>> {
        if m.method == "contains" {
            let mut r = &*m.receiver;
            while let Expr::Paren(p) = r {
                r = &p.expr;
            }
            if let Expr::Range(r) = r {
                let (x, t) = self.ex(&m.args[0], None)?;
                let mut parts = Vec::new();
                if let Some(e) = &r.start {
                    let (s, _) = self.ex(e, Some(&t))?;
                    parts.push(format!("decide ({s} ≤ {x})"));
                }
                if let Some(e) = &r.end {
                    let (s, _) = self.ex(e, Some(&t))?;
                    let op = if matches!(r.limits, syn::RangeLimits::Closed(_)) { "≤" } else { "<" };
                    parts.push(format!("decide ({x} {op} {s})"));
                }
                if !matches!(t, Ty::F | Ty::Int(..) | Ty::Char) {
                    return no("contains of an unknown type");
                }
                return Ok(Some((format!("({})", parts.join(" && ")), Ty::Bool)));
            }
        }
        Ok(None)
    }

    fn str_method(&mut self, m: &ExprMethodCall, name: &str, want: Option<&Ty>) -> R<(String, Ty)> {
        let (s, _) = self.ex(&m.receiver, None)?;
        let a = |k: usize| &m.args[k];
        let strs = || arr(Ty::Str);
        Ok(match (name, m.args.len()) {
            (
                "clone" | "to_owned" | "to_string" | "as_str" | "as_ref" | "into_owned" | "borrow" | "as_mut_str" | "into_string"
                | "deref" | "to_string_lossy" | "into_boxed_str" | "copied" | "cloned",
                0,
            ) => (s, Ty::Str),
            ("into", 0) => match want {
                None | Some(Ty::Str | Ty::Unknown) => (s, Ty::Str),
                _ => return no("into()"),
            },
            ("len", 0) => (format!("(Rs.slen {s})"), USIZE),
            ("is_empty", 0) => (format!("{s}.isEmpty"), Ty::Bool),
            ("trim", 0) => (format!("(Rs.trim {s})"), Ty::Str),
            ("trim_start", 0) => (format!("(Rs.trimStart {s})"), Ty::Str),
            ("trim_end", 0) => (format!("(Rs.trimEnd {s})"), Ty::Str),
            ("to_ascii_lowercase" | "to_lowercase", 0) => {
                if name == "to_lowercase" {
                    self.notes.insert("ascii case".into());
                }
                (format!("(Rs.lower {s})"), Ty::Str)
            }
            ("to_ascii_uppercase" | "to_uppercase", 0) => {
                if name == "to_uppercase" {
                    self.notes.insert("ascii case".into());
                }
                (format!("(Rs.upper {s})"), Ty::Str)
            }
            ("split_whitespace" | "split_ascii_whitespace", 0) => (format!("(Rs.words {s})"), strs()),
            ("lines", 0) => (format!("(Rs.lines {s})"), strs()),
            ("as_bytes" | "bytes" | "into_bytes", 0) => (format!("(Rs.bytes {s})"), arr(Ty::Int(8, false))),
            ("chars", 0) => (format!("(Rs.chars {s})"), arr(Ty::Char)),
            ("char_indices", 0) => (format!("(Rs.charIndices {s})"), arr(Ty::Tuple(vec![USIZE, Ty::Char]))),
            ("is_ascii", 0) => (format!("((Rs.bytes {s}).all Rs.isAscii)"), Ty::Bool),
            ("eq_ignore_ascii_case", 1) => {
                let (b, _) = self.ex(a(0), None)?;
                (format!("(Rs.eqIgnoreCase {s} {b})"), Ty::Bool)
            }
            ("starts_with", 1) => (format!("(Rs.startsWith {s} {})", self.pattern(a(0))?), Ty::Bool),
            ("ends_with", 1) => (format!("(Rs.endsWith {s} {})", self.pattern(a(0))?), Ty::Bool),
            ("contains", 1) => (format!("(Rs.contains {s} {})", self.pattern(a(0))?), Ty::Bool),
            ("find", 1) => (format!("(Rs.find {s} {})", self.pattern(a(0))?), opt(USIZE)),
            ("rfind", 1) => (format!("(Rs.rfind {s} {})", self.pattern(a(0))?), opt(USIZE)),
            ("strip_prefix", 1) => (format!("(Rs.stripPrefix {s} {})", self.pattern(a(0))?), opt(Ty::Str)),
            ("strip_suffix", 1) => (format!("(Rs.stripSuffix {s} {})", self.pattern(a(0))?), opt(Ty::Str)),
            ("trim_matches", 1) => (format!("(Rs.trimMatches {s} {})", self.pattern(a(0))?), Ty::Str),
            ("trim_start_matches", 1) => (format!("(Rs.trimStartMatches {s} {})", self.pattern(a(0))?), Ty::Str),
            ("trim_end_matches", 1) => (format!("(Rs.trimEndMatches {s} {})", self.pattern(a(0))?), Ty::Str),
            ("split", 1) => (format!("(Rs.split {s} {})", self.pattern(a(0))?), strs()),
            ("rsplit", 1) => (format!("(Rs.split {s} {}).reverse", self.pattern(a(0))?), strs()),
            ("splitn", 2) => {
                let (n, _) = self.ex(a(0), Some(&USIZE))?;
                (format!("(Rs.splitn {s} {n} {})", self.pattern(a(1))?), strs())
            }
            ("split_once", 1) => (format!("(Rs.splitOnce {s} {})", self.pattern(a(0))?), opt(Ty::Tuple(vec![Ty::Str, Ty::Str]))),
            ("rsplit_once", 1) => (format!("(Rs.rsplitOnce {s} {})", self.pattern(a(0))?), opt(Ty::Tuple(vec![Ty::Str, Ty::Str]))),
            ("replacen", 3) => {
                let p = self.pattern(a(0))?;
                let (r, _) = self.ex(a(1), None)?;
                let (n, _) = self.ex(a(2), Some(&USIZE))?;
                (format!("(Rs.join (Rs.splitn {s} ({n} + 1) {p}) {r})"), Ty::Str)
            }
            ("replace", 2) => {
                let p = self.pattern(a(0))?;
                let (r, _) = self.ex(a(1), None)?;
                (format!("(Rs.replace {s} {p} {r})"), Ty::Str)
            }
            ("join", 1) => {
                let (a, _) = self.ex(a(0), None)?;
                (format!("(Rs.pathJoin {s} {a})"), Ty::Str)
            }
            ("exists" | "is_file" | "is_dir", 0) => {
                let mut f = |n: &str| self.refer(&crate::ty::Id { module: vec!["outside".into()], name: n.into() });
                let (file, dir) = (f("is_file"), f("is_dir"));
                let text = match name {
                    "is_file" => format!("({file} (α := α) {s})"),
                    "is_dir" => format!("({dir} (α := α) {s})"),
                    _ => format!("({file} (α := α) {s} || {dir} (α := α) {s})"),
                };
                (text, Ty::Bool)
            }
            ("file_name", 0) => (format!("(Rs.fileName {s})"), opt(Ty::Str)),
            ("parent", 0) => (format!("(Rs.parent {s})"), opt(Ty::Str)),
            ("split_inclusive", 1) => (format!("(Rs.splitInclusive {s} {})", self.pattern(a(0))?), strs()),
            ("to_str", 0) => (format!("(some {s})"), opt(Ty::Str)),
            ("to_path_buf" | "as_path" | "as_os_str" | "display" | "to_os_string" | "into_os_string" | "to_string_lossy" | "as_mut_os_str" | "into_boxed_str", 0) => (s, Ty::Str),
            ("repeat", 1) => {
                let (n, _) = self.ex(a(0), Some(&USIZE))?;
                (format!("(Rs.repeatS {s} {n})"), Ty::Str)
            }
            ("split_at", 1) => {
                let (n, _) = self.ex(a(0), Some(&USIZE))?;
                (format!("(Rs.sliceStr {s} 0 {n}, Rs.sliceStr {s} {n} (Rs.slen {s}))"), Ty::Tuple(vec![Ty::Str, Ty::Str]))
            }
            ("get", 1) => {
                let Expr::Range(r) = a(0) else { return no("str::get") };
                let (lo, hi) = self.str_range(&s, r)?;
                (format!("(Rs.getStr {s} {lo} {hi})"), opt(Ty::Str))
            }
            ("cmp", 1) => {
                let (b, _) = self.ex(a(0), None)?;
                (format!("(Rs.cmpS {s} {b})"), Ty::Ordering)
            }
            ("parse", 0) => {
                let t = match &m.turbofish {
                    Some(t) => match t.args.first() {
                        Some(syn::GenericArgument::Type(t)) => self.ty(t)?,
                        _ => return no("parse"),
                    },
                    None => match want {
                        Some(Ty::Res(t, _)) => (**t).clone(),
                        // A guess that Lean checks.
                        _ => match self.returned() {
                            Ty::Int(b, g) => Ty::Int(b, g),
                            _ => Ty::F,
                        },
                    },
                };
                match &t {
                    Ty::F => (format!("(Rs.parseF {s} : Except Unit α)"), Ty::Res(Box::new(Ty::F), Box::new(Ty::Unit))),
                    Ty::Int(b, g) => {
                        let (lo, hi) = Ty::bounds(*b, *g);
                        (format!("(Rs.parseInt {lo} {hi} {s})"), Ty::Res(Box::new(t), Box::new(Ty::Unit)))
                    }
                    _ => return no("parse"),
                }
            }
            _ => return no(format!("string method {name}")),
        })
    }

    pub fn str_range(&mut self, s: &str, r: &syn::ExprRange) -> R<(String, String)> {
        let lo = match &r.start {
            Some(e) => self.ex(e, Some(&USIZE))?.0,
            None => "0".into(),
        };
        let hi = match (&r.end, &r.limits) {
            (Some(e), syn::RangeLimits::HalfOpen(_)) => self.ex(e, Some(&USIZE))?.0,
            (Some(e), _) => format!("({} + 1)", self.ex(e, Some(&USIZE))?.0),
            (None, _) => format!("(Rs.slen {s})"),
        };
        Ok((lo, hi))
    }

    /// A type of the crate with a method of that name.
    fn world_named(&self, t: &Ty, method: &str) -> Option<()> {
        matches!(t, Ty::Named(id) if self.world.method(id, method).is_some() || self.world.is_trait(id)).then_some(())
    }

    fn char_class(name: &str) -> Option<&'static str> {
        Some(match name {
            "is_ascii_digit" => "Rs.isDigit",
            "is_ascii_alphabetic" => "Rs.isAlpha",
            "is_ascii_alphanumeric" => "Rs.isAlnum",
            "is_ascii_uppercase" => "Rs.isUpper",
            "is_ascii_lowercase" => "Rs.isLower",
            "is_ascii_whitespace" => "Rs.isAsciiWs",
            "is_ascii_punctuation" => "Rs.isPunct",
            "is_ascii_graphic" => "Rs.isGraphic",
            "is_ascii_control" => "Rs.isControl",
            "is_ascii_hexdigit" => "Rs.isHex",
            "is_ascii" => "Rs.isAscii",
            _ => return None,
        })
    }

    fn char_method(&mut self, m: &ExprMethodCall, name: &str) -> R<(String, Ty)> {
        let (s, _) = self.ex(&m.receiver, None)?;
        if let Some(f) = Self::char_class(name) {
            return Ok((format!("({f} (Rs.cp {s}))"), Ty::Bool));
        }
        // Beyond ASCII these follow Unicode in Rust.
        let unicode = match name {
            "is_alphabetic" => Some("Rs.isAlpha"),
            "is_alphanumeric" => Some("Rs.isAlnum"),
            "is_numeric" => Some("Rs.isDigit"),
            "is_uppercase" => Some("Rs.isUpper"),
            "is_lowercase" => Some("Rs.isLower"),
            _ => None,
        };
        if let Some(f) = unicode {
            self.notes.insert("ascii class".into());
            return Ok((format!("({f} (Rs.cp {s}))"), Ty::Bool));
        }
        Ok(match (name, m.args.len()) {
            ("clone" | "to_owned", 0) => (s, Ty::Char),
            ("is_whitespace", 0) => (format!("(Rs.isWs {s})"), Ty::Bool),
            ("to_ascii_lowercase", 0) => (format!("(Rs.lowerC {s})"), Ty::Char),
            ("to_ascii_uppercase", 0) => (format!("(Rs.upperC {s})"), Ty::Char),
            ("to_lowercase", 0) => (format!("#[Rs.lowerU {s}]"), arr(Ty::Char)),
            ("to_uppercase", 0) => (format!("#[Rs.upperC {s}]"), arr(Ty::Char)),
            ("len_utf8", 0) => (format!("(Int.ofNat {s}.utf8Size)"), USIZE),
            ("to_string", 0) => (format!("(String.singleton {s})"), Ty::Str),
            ("is_digit", 1) => {
                let (r, _) = self.ex(&m.args[0], None)?;
                (format!("(Rs.toDigit {s} {r}).isSome"), Ty::Bool)
            }
            ("to_digit", 1) => {
                let (r, _) = self.ex(&m.args[0], None)?;
                (format!("(Rs.toDigit {s} {r})"), opt(Ty::Int(32, false)))
            }
            ("eq_ignore_ascii_case", 1) => {
                let (b, _) = self.ex(&m.args[0], None)?;
                (format!("(Rs.lowerC {s} == Rs.lowerC {b})"), Ty::Bool)
            }
            ("cmp", 1) => {
                let (b, _) = self.ex(&m.args[0], None)?;
                (format!("(Rs.cmpC {s} {b})"), Ty::Ordering)
            }
            _ => return no(format!("char method {name}")),
        })
    }

    fn ordering_method(&mut self, m: &ExprMethodCall, name: &str) -> R<(String, Ty)> {
        let (s, _) = self.ex(&m.receiver, None)?;
        Ok(match (name, m.args.len()) {
            ("reverse", 0) => (format!("{s}.swap"), Ty::Ordering),
            ("then", 1) => {
                let (b, _) = self.ex(&m.args[0], None)?;
                (format!("(Ordering.then {s} {b})"), Ty::Ordering)
            }
            ("then_with", 1) => {
                let Expr::Closure(c) = &m.args[0] else { return no("then_with") };
                let (b, _) = self.pure(|t| t.ex(&c.body, None))?;
                (format!("(Ordering.then {s} {b})"), Ty::Ordering)
            }
            ("is_lt", 0) => (format!("({s} == .lt)"), Ty::Bool),
            ("is_gt", 0) => (format!("({s} == .gt)"), Ty::Bool),
            ("is_eq", 0) => (format!("({s} == .eq)"), Ty::Bool),
            ("is_ne", 0) => (format!("({s} != .eq)"), Ty::Bool),
            ("is_le", 0) => (format!("({s} != .gt)"), Ty::Bool),
            ("is_ge", 0) => (format!("({s} != .lt)"), Ty::Bool),
            _ => return no(format!("Ordering::{name}")),
        })
    }

    fn map_method(&mut self, m: &ExprMethodCall, name: &str, k: Ty, v: Ty, o: bool) -> R<Option<(String, Ty)>> {
        let (s, t) = self.ex(&m.receiver, None)?;
        if !self.world.has_eq(&k) {
            return no("map with a float key");
        }
        let entry = Ty::Tuple(vec![k.clone(), v.clone()]);
        if !o && matches!(name, "iter" | "keys" | "values" | "into_iter") {
            self.notes.insert("hash order".into());
        }
        Ok(Some(match (name, m.args.len()) {
            ("clone", 0) => (s, t),
            ("get", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                (format!("(Rs.mapGet {s} {a})"), opt(v))
            }
            ("contains_key", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                (format!("(Rs.mapHas {s} {a})"), Ty::Bool)
            }
            ("len", 0) => (format!("(Int.ofNat {s}.size)"), USIZE),
            ("is_empty", 0) => (format!("{s}.isEmpty"), Ty::Bool),
            ("iter" | "into_iter", 0) => (s, arr(entry)),
            ("keys" | "into_keys", 0) => (format!("({s}.map fun e => e.1)"), arr(k)),
            ("values" | "into_values", 0) => (format!("({s}.map fun e => e.2)"), arr(v)),
            ("remove", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                let old = self.keep(&format!("Rs.mapGet {s} {a}"))?;
                self.assign(&m.receiver, format!("(Rs.mapDel {s} {a})"))?;
                (old, opt(v))
            }
            ("insert", 2) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                let (b, _) = self.ex(&m.args[1], Some(&v))?;
                let old = self.keep(&format!("Rs.mapGet {s} {a}"))?;
                let f = self.key_order(&k, o)?;
                self.assign(&m.receiver, format!("(Rs.mapPut {f} {s} {a} {b})"))?;
                (old, opt(v))
            }
            _ => return no(format!("map method {name}")),
        }))
    }

    fn set_method(&mut self, m: &ExprMethodCall, name: &str, k: Ty, o: bool) -> R<Option<(String, Ty)>> {
        let (s, t) = self.ex(&m.receiver, None)?;
        if !self.world.has_eq(&k) {
            return no("set of floats");
        }
        if !o && matches!(name, "iter" | "into_iter") {
            self.notes.insert("hash order".into());
        }
        Ok(Some(match (name, m.args.len()) {
            ("clone", 0) => (s, t),
            ("contains", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                (format!("({s}.contains {a})"), Ty::Bool)
            }
            ("len", 0) => (format!("(Int.ofNat {s}.size)"), USIZE),
            ("is_empty", 0) => (format!("{s}.isEmpty"), Ty::Bool),
            ("iter" | "into_iter", 0) => (s, arr(k)),
            ("insert", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                let new = self.keep(&format!("!({s}.contains {a})"))?;
                let f = self.key_order(&k, o)?;
                self.assign(&m.receiver, format!("(Rs.setPut {f} {s} {a})"))?;
                (new, Ty::Bool)
            }
            ("remove", 1) => {
                let (a, _) = self.ex(&m.args[0], Some(&k))?;
                let had = self.keep(&format!("{s}.contains {a}"))?;
                self.assign(&m.receiver, format!("(Rs.setDel {s} {a})"))?;
                (had, Ty::Bool)
            }
            _ => return no(format!("set method {name}")),
        }))
    }

    fn more_int(&mut self, m: &ExprMethodCall, name: &str, t: Ty) -> R<Option<(String, Ty)>> {
        if let Some(f) = Self::char_class(name) {
            let (s, _) = self.ex(&m.receiver, None)?;
            return Ok(Some((format!("({f} {s})"), Ty::Bool)));
        }
        let one = |me: &mut Self| -> R<(String, String)> {
            let (s, _) = me.ex(&m.receiver, None)?;
            let (b, _) = me.ex(&m.args[0], Some(&t))?;
            Ok((s, b))
        };
        Ok(Some(match name {
            "cmp" => {
                let (s, b) = one(self)?;
                (format!("(Rs.cmpI {s} {b})"), Ty::Ordering)
            }
            "partial_cmp" => {
                let (s, b) = one(self)?;
                (format!("(some (Rs.cmpI {s} {b}))"), opt(Ty::Ordering))
            }
            "to_string" => (format!("(toString {})", self.ex(&m.receiver, None)?.0), Ty::Str),
            "to_ascii_lowercase" => (format!("(Rs.lowerI {})", self.ex(&m.receiver, None)?.0), t),
            "to_ascii_uppercase" => (format!("(Rs.upperI {})", self.ex(&m.receiver, None)?.0), t),
            "eq_ignore_ascii_case" => {
                let (s, b) = one(self)?;
                (format!("(decide (Rs.lowerI {s} = Rs.lowerI {b}))"), Ty::Bool)
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" => {
                let (s, b) = one(self)?;
                let op = match name {
                    "wrapping_add" => "+",
                    "wrapping_sub" => "-",
                    _ => "*",
                };
                let Ty::Int(bits, g) = t else { unreachable!() };
                (format!("(Rs.{} {bits} ({s} {op} {b}))", if g { "wrapI" } else { "wrapU" }), t)
            }
            "saturating_mul" => {
                let (s, b) = one(self)?;
                let Ty::Int(bits, g) = t else { unreachable!() };
                let (lo, hi) = Ty::bounds(bits, g);
                (format!("(Rs.imax {lo} (Rs.imin {hi} ({s} * {b})))"), t)
            }
            "checked_div" | "checked_rem" => {
                let (s, b) = one(self)?;
                let f = if name == "checked_div" { "Int.tdiv" } else { "Int.tmod" };
                (format!("(if {b} = 0 then none else some ({f} {s} {b}))"), opt(t))
            }
            // Of a `Duration`, held in milliseconds.
            "as_secs" => (format!("(Int.tdiv {} 1000)", self.ex(&m.receiver, None)?.0), Ty::Int(64, false)),
            // A duration is a number of milliseconds: what is below is lost.
            "as_secs_f64" => (format!("((Num.ofInt {} : α) / (1000.0 : α))", self.ex(&m.receiver, None)?.0), Ty::F),
            "checked_add_signed" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], None)?;
                let Ty::Int(bits, g) = t else { unreachable!() };
                let (lo, hi) = Ty::bounds(bits, g);
                (format!("(if {lo} ≤ {s} + {b} ∧ {s} + {b} ≤ {hi} then some ({s} + {b}) else none)"), opt(t))
            }
            "is_power_of_two" => (format!("(Rs.isPowerOfTwo {})", self.ex(&m.receiver, None)?.0), Ty::Bool),
            "trailing_zeros" => (format!("(Rs.trailingZeros {})", self.ex(&m.receiver, None)?.0), Ty::Int(32, false)),
            "div_ceil" => {
                let (s, b) = one(self)?;
                (format!("(Int.tdiv ({s} + {b} - 1) {b})"), t)
            }
            "abs_diff" => {
                let (s, b) = one(self)?;
                (format!("(Int.ofNat ({s} - {b}).natAbs)"), t)
            }
            _ => return Ok(None),
        }))
    }

    fn more_float(&mut self, m: &ExprMethodCall, name: &str) -> R<Option<(String, Ty)>> {
        Ok(Some(match name {
            "partial_cmp" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], Some(&Ty::F))?;
                (format!("(Rs.cmpF {s} {b})"), opt(Ty::Ordering))
            }
            "to_string" => (format!("(Num.disp {})", self.ex(&m.receiver, None)?.0), Ty::Str),
            "total_cmp" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], Some(&Ty::F))?;
                (format!("(Rs.totalCmpF {s} {b})"), Ty::Ordering)
            }
            _ => return Ok(None),
        }))
    }

    fn more_option(&mut self, m: &ExprMethodCall, name: &str, v: Ty) -> R<Option<(String, Ty)>> {
        Ok(Some(match name {
            "take" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let old = self.keep(&s)?;
                self.assign(&m.receiver, "none".into())?;
                (old, t)
            }
            "replace" | "insert" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let (a, _) = self.ex(&m.args[0], Some(&v))?;
                let old = self.keep(&s)?;
                self.assign(&m.receiver, format!("(some {a})"))?;
                (old, t)
            }
            // What it looks at is not changed.
            "inspect" => self.ex(&m.receiver, None)?,
            "is_none_or" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (f, _) = self.test_fun(&m.args[0], &[v])?;
                (format!("((Option.map {f} {s}).getD true)"), Ty::Bool)
            }
            "zip" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (b, bt) = self.ex(&m.args[0], None)?;
                (
                    format!("({s}.bind fun x => {b}.map fun y => (x, y))"),
                    opt(Ty::Tuple(vec![v, bt.elem()])),
                )
            }
            "and" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (b, bt) = self.ex(&m.args[0], None)?;
                (format!("({s}.bind fun _ => {b})"), bt)
            }
            "iter" | "into_iter" => (format!("{}.toArray", self.ex(&m.receiver, None)?.0), arr(v)),
            "flatten" => (format!("{}.join", self.ex(&m.receiver, None)?.0), v),
            "cmp" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let (b, _) = self.ex(&m.args[0], Some(&t))?;
                (format!("({} {s} {b})", self.cmp_fn(&t)?), Ty::Ordering)
            }
            "map_or_else" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let (f, r) = self.fun(&m.args[1], &[v])?;
                let (d, w) = self.fun_to(&m.args[0], &[], Some(&Ty::Fun(vec![], Box::new(r.clone()))))?;
                (format!("((Option.map {f} {s}).getD ({d} ()))"), r.or(&w))
            }
            _ => return Ok(None),
        }))
    }

    fn collect(&mut self, s: String, v: Ty, target: Option<Ty>) -> R<(String, Ty)> {
        Ok(match (target, &v) {
            (Some(Ty::Str), Ty::Char) => (format!("(String.ofList {s}.toList)"), Ty::Str),
            (Some(Ty::Str), Ty::Str) => (format!("(Rs.join {s} \"\")"), Ty::Str),
            (Some(Ty::Res(_, _)), Ty::Res(t, e)) => (format!("(Rs.sequence {s})"), Ty::Res(Box::new(arr((**t).clone())), e.clone())),
            (Some(Ty::Opt(_)), Ty::Opt(t)) => (format!("(Rs.sequenceO {s})"), opt(arr((**t).clone()))),
            (Some(Ty::Set(k, o)), _) => {
                let k = (*k).or(&v);
                let f = self.key_order(&k, o)?;
                (format!("({s}.foldl (fun m x => Rs.setPut {f} m x) #[])"), Ty::Set(Box::new(k), o))
            }
            (Some(Ty::Map(..)), Ty::Tuple(kv)) => {
                let Some(Ty::Map(_, _, o)) = (if let [k, w] = kv.as_slice() { Some(Ty::Map(Box::new(k.clone()), Box::new(w.clone()), false)) } else { None }) else {
                    return no("collect into a map");
                };
                let _ = o;
                let f = "none".to_owned();
                (
                    format!("({s}.foldl (fun m x => Rs.mapPut {f} m x.1 x.2) #[])"),
                    Ty::Map(Box::new(kv[0].clone()), Box::new(kv[1].clone()), false),
                )
            }
            (None | Some(Ty::Arr(_) | Ty::Unknown), _) => (s, arr(v)),
            _ => return no("collect"),
        })
    }

    fn more_array(&mut self, m: &ExprMethodCall, name: &str, v: Ty, want: Option<&Ty>) -> R<Option<(String, Ty)>> {
        let a0 = m.args.first();
        let s = |me: &mut Self| -> R<String> { Ok(me.ex(&m.receiver, None)?.0) };
        Ok(Some(match name {
            "collect" => {
                let s = s(self)?;
                let target = match &m.turbofish {
                    Some(t) => match t.args.first() {
                        Some(syn::GenericArgument::Type(t)) => Some(self.ty(t)?),
                        _ => None,
                    },
                    None => want.cloned(),
                };
                // An unknown target in return position is the return type.
                let target = match target {
                    Some(Ty::Unknown) | None if matches!(v, Ty::Res(..) | Ty::Opt(_)) => return no("collect of an unknown type"),
                    t => t,
                };
                self.collect(s, v, target)?
            }
            "filter_map" => {
                let s = s(self)?;
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                (format!("({s}.filterMap {f})"), arr(r.elem()))
            }
            "flat_map" => {
                let s = s(self)?;
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                let f = if matches!(r, Ty::Opt(_)) { format!("(fun x => ({f} x).toArray)") } else { f };
                (format!("({s}.flatMap {f})"), arr(r.elem()))
            }
            "find_map" => {
                let s = s(self)?;
                let (f, r) = self.fun(a0.unwrap(), &[v])?;
                (format!("({s}.findSome? {f})"), r)
            }
            "flatten" => {
                let s = s(self)?;
                match &v {
                    Ty::Arr(_) => (format!("{s}.flatten"), v),
                    Ty::Opt(t) => (format!("({s}.filterMap fun x => x)"), arr((**t).clone())),
                    _ => return no("flatten"),
                }
            }
            "take_while" => {
                let s = s(self)?;
                let (f, _) = self.fun(a0.unwrap(), &[v.clone()])?;
                (format!("(Rs.takeWhileA {f} {s})"), arr(v))
            }
            "skip_while" => {
                let s = s(self)?;
                let (f, _) = self.fun(a0.unwrap(), &[v.clone()])?;
                (format!("(Rs.skipWhileA {f} {s})"), arr(v))
            }
            "step_by" => {
                let s = s(self)?;
                let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                (format!("(Rs.stepBy {s} {n})"), arr(v))
            }
            "min_by" | "max_by" => {
                let s = s(self)?;
                let (f, _) = self.fun(a0.unwrap(), &[v.clone(), v.clone()])?;
                (format!("(Rs.{} {f} {s})", if name == "min_by" { "minBy" } else { "maxBy" }), opt(v))
            }
            "min_by_key" | "max_by_key" => {
                let s = s(self)?;
                let (f, k) = self.fun(a0.unwrap(), &[v.clone()])?;
                let c = self.cmp_fn(&k)?;
                (
                    format!("(Rs.{} (fun x y => {c} ({f} x) ({f} y)) {s})", if name == "min_by_key" { "minBy" } else { "maxBy" }),
                    opt(v),
                )
            }
            "min" | "max" if m.args.is_empty() => {
                let s = s(self)?;
                let c = self.cmp_fn(&v)?;
                (format!("(Rs.{}By {c} {s})", name), opt(v))
            }
            "sum" if v == opt(Ty::F) => (format!("(Option.map (fun x => Rs.sumF x) (Rs.sequenceO {}))", s(self)?), v),
            "sum" if v.is_int() => (format!("(Rs.sumI {})", s(self)?), v),
            "product" if v == Ty::F => (format!("({}.foldl (fun p x => p * x) (1.0 : α))", s(self)?), v),
            "join" | "concat" if v == Ty::Str => {
                let s = s(self)?;
                let sep = match a0 {
                    Some(e) => self.ex(e, None)?.0,
                    None => "\"\"".into(),
                };
                (format!("(Rs.join {s} {sep})"), Ty::Str)
            }
            "concat" => (format!("{}.flatten", s(self)?), v),
            "next" if matches!(&*m.receiver, Expr::MethodCall(_)) => (format!("(Rs.getO {} 0)", s(self)?), opt(v)),
            "next_back" if matches!(&*m.receiver, Expr::MethodCall(_)) => (format!("({}.back?)", s(self)?), opt(v)),
            "nth" if matches!(&*m.receiver, Expr::MethodCall(_)) => {
                let s = s(self)?;
                let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                (format!("(Rs.getO {s} {n})"), opt(v))
            }
            // An iterator kept in a variable is the items it still has.
            "peekable" | "fuse" => (s(self)?, arr(v)),
            "peek" => (format!("(Rs.getO {} 0)", s(self)?), opt(v)),
            "next" | "next_back" => {
                let s = s(self)?;
                let (get, left) = if name == "next" {
                    (format!("Rs.getO {s} 0"), format!("(Rs.slice {s} 1 (Int.ofNat {s}.size))"))
                } else {
                    (format!("{s}.back?"), format!("{s}.pop"))
                };
                let x = self.keep(&get)?;
                self.assign(&m.receiver, left)?;
                (x, opt(v))
            }
            "nth" => {
                let s = s(self)?;
                let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                let x = self.keep(&format!("Rs.getO {s} {n}"))?;
                self.assign(&m.receiver, format!("(Rs.slice {s} ({n} + 1) (Int.ofNat {s}.size))"))?;
                (x, opt(v))
            }
            "next_if_eq" | "next_if" => return no("next_if"),
            "as_str" if v == Ty::Char => (format!("(String.ofList {}.toList)", s(self)?), Ty::Str),
            "get" if matches!(a0, Some(Expr::Range(_))) => {
                let s = s(self)?;
                let Some(Expr::Range(r)) = a0 else { unreachable!() };
                let lo = match &r.start {
                    Some(e) => self.ex(e, Some(&USIZE))?.0,
                    None => "0".into(),
                };
                let hi = match (&r.end, &r.limits) {
                    (Some(e), syn::RangeLimits::HalfOpen(_)) => self.ex(e, Some(&USIZE))?.0,
                    (Some(e), _) => format!("({} + 1)", self.ex(e, Some(&USIZE))?.0),
                    (None, _) => format!("(Int.ofNat {s}.size)"),
                };
                (
                    format!("(if {lo} ≤ {hi} ∧ {hi} ≤ Int.ofNat {s}.size then some (Rs.slice {s} {lo} {hi}) else none)"),
                    opt(arr(v)),
                )
            }
            "starts_with" | "ends_with" if self.world.has_eq(&v) => {
                let s = s(self)?;
                let (b, _) = self.ex(a0.unwrap(), Some(&arr(v)))?;
                let f = if name == "starts_with" { "isPrefixOf" } else { "isSuffixOf" };
                (format!("({b}.toList.{f} {s}.toList)"), Ty::Bool)
            }
            "split_at" => {
                let s = s(self)?;
                let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                (
                    format!("(Rs.slice {s} 0 {n}, Rs.slice {s} {n} (Int.ofNat {s}.size))"),
                    Ty::Tuple(vec![arr(v.clone()), arr(v)]),
                )
            }
            "split_first" | "split_last" => {
                let s = s(self)?;
                let t = opt(Ty::Tuple(vec![v.clone(), arr(v)]));
                let text = if name == "split_first" {
                    format!("((Rs.getO {s} 0).map fun x => (x, Rs.slice {s} 1 (Int.ofNat {s}.size)))")
                } else {
                    format!("({s}.back?.map fun x => (x, {s}.pop))")
                };
                (text, t)
            }
            "rposition" => {
                let s = s(self)?;
                let (f, _) = self.fun(a0.unwrap(), &[v])?;
                (format!("(({s}.reverse.findIdx? {f}).map fun k => Int.ofNat {s}.size - 1 - k)"), opt(USIZE))
            }
            "chunks" => {
                let s = s(self)?;
                let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                (format!("(Rs.chunksUp {s} {n})"), arr(arr(v)))
            }
            "cmp" => {
                let s = s(self)?;
                let (b, _) = self.ex(a0.unwrap(), Some(&arr(v.clone())))?;
                (format!("({} {s} {b})", self.cmp_fn(&arr(v))?), Ty::Ordering)
            }
            "pop" => {
                let s = s(self)?;
                let last = self.keep(&format!("{s}.back?"))?;
                self.assign(&m.receiver, format!("{s}.pop"))?;
                (last, opt(v))
            }
            "pop_front" => {
                let s = s(self)?;
                let first = self.keep(&format!("Rs.getO {s} 0"))?;
                self.assign(&m.receiver, format!("(Rs.slice {s} 1 (Int.ofNat {s}.size))"))?;
                (first, opt(v))
            }
            "remove" => {
                let s = s(self)?;
                let (k, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                let k = self.keep(&k)?;
                let old = self.keep(&format!("Rs.idx {s} {k}"))?;
                self.assign(&m.receiver, format!("({s}.eraseIdxIfInBounds {k}.toNat)"))?;
                (old, v)
            }
            "drain" => {
                let s = s(self)?;
                let Expr::Range(r) = a0.unwrap() else { return no("drain") };
                let lo = match &r.start {
                    Some(e) => self.ex(e, Some(&USIZE))?.0,
                    None => "0".into(),
                };
                let hi = match (&r.end, &r.limits) {
                    (Some(e), syn::RangeLimits::HalfOpen(_)) => self.ex(e, Some(&USIZE))?.0,
                    (Some(e), _) => format!("({} + 1)", self.ex(e, Some(&USIZE))?.0),
                    (None, _) => format!("(Int.ofNat {s}.size)"),
                };
                let out = self.keep(&format!("Rs.slice {s} {lo} {hi}"))?;
                self.assign(&m.receiver, format!("(Rs.slice {s} 0 {lo} ++ Rs.slice {s} {hi} (Int.ofNat {s}.size))"))?;
                (out, arr(v))
            }
            "swap_remove" => {
                let s = s(self)?;
                let (k, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                let k = self.keep(&k)?;
                let old = self.keep(&format!("Rs.idx {s} {k}"))?;
                self.assign(&m.receiver, format!("((Rs.setIdx {s} {k} (Rs.idx {s} (Int.ofNat {s}.size - 1))).pop)"))?;
                (old, v)
            }
            "eq_ignore_ascii_case" if v.is_int() => {
                let s = s(self)?;
                let (b, _) = self.ex(a0.unwrap(), None)?;
                (format!("(decide ({s}.map Rs.lowerI = {b}.map Rs.lowerI))"), Ty::Bool)
            }
            "front" => (format!("(Rs.getO {} 0)", s(self)?), opt(v)),
            "back" => (format!("({}.back?)", s(self)?), opt(v)),
            _ => return Ok(None),
        }))
    }

    /// Methods that change their receiver and give nothing the statement uses. `false`: not one of them.
    pub fn std_mutation(&mut self, m: &ExprMethodCall) -> R<bool> {
        let name = m.method.to_string();
        let a0 = m.args.first();
        if name == "clone_into" {
            let (v, _) = self.ex(&m.receiver, None)?;
            self.effects = true;
            self.assign(a0.unwrap(), v)?;
            return Ok(true);
        }
        let probe = self.ex(&m.receiver, None)?.1;
        match probe {
            Ty::Str => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let v = match name.as_str() {
                    "push_str" => {
                        let (a, _) = self.ex(a0.unwrap(), None)?;
                        format!("({s} ++ {a})")
                    }
                    "push" => {
                        let (a, t) = self.ex(a0.unwrap(), None)?;
                        // `OsString::push`: the crate pushes no path onto a `PathBuf`.
                        if t == Ty::Str { format!("({s} ++ {a})") } else { format!("({s}.push {a})") }
                    }
                    "clear" => "\"\"".into(),
                    "clone_from" => self.ex(a0.unwrap(), Some(&Ty::Str))?.0,
                    "make_ascii_lowercase" => format!("(Rs.lower {s})"),
                    "make_ascii_uppercase" => format!("(Rs.upper {s})"),
                    "insert" | "insert_str" => {
                        let (k, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        let (a, t) = self.ex(&m.args[1], None)?;
                        let a = if t == Ty::Char { format!("(String.singleton {a})") } else { a };
                        format!("(Rs.sliceStr {s} 0 {k} ++ {a} ++ Rs.sliceStr {s} {k} (Rs.slen {s}))")
                    }
                    "truncate" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        format!("(if {a} < Rs.slen {s} then Rs.sliceStr {s} 0 {a} else {s})")
                    }
                    "extend" => {
                        let (a, t) = self.ex(a0.unwrap(), None)?;
                        match t.elem() {
                            Ty::Char => format!("({s} ++ String.ofList {a}.toList)"),
                            Ty::Str => format!("({s} ++ Rs.join {a} \"\")"),
                            _ => return no("extend of a string"),
                        }
                    }
                    _ => return no(format!("string method {name}")),
                };
                self.effects = true;
                self.assign(&m.receiver, v)?;
                Ok(true)
            }
            Ty::Opt(_) if name == "get_or_insert" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let (a, _) = self.ex(a0.unwrap(), Some(&t.elem()))?;
                self.effects = true;
                self.assign(&m.receiver, format!("({s}.orElse fun _ => some {a})"))?;
                Ok(true)
            }
            Ty::Map(k, v, o) if name == "extend" || name == "clear" => {
                let (s, t) = self.ex(&m.receiver, None)?;
                let _ = v;
                let new = if name == "clear" {
                    "#[]".into()
                } else {
                    let (a, _) = self.ex(a0.unwrap(), Some(&t))?;
                    let f = self.key_order(&k, o)?;
                    format!("({a}.foldl (fun m x => Rs.mapPut {f} m x.1 x.2) {s})")
                };
                self.effects = true;
                self.assign(&m.receiver, new)?;
                Ok(true)
            }
            Ty::Set(k, o) if name == "extend" || name == "clear" => {
                let (s, _) = self.ex(&m.receiver, None)?;
                let new = if name == "clear" {
                    "#[]".into()
                } else {
                    let (a, _) = self.ex(a0.unwrap(), None)?;
                    let f = self.key_order(&k, o)?;
                    format!("({a}.foldl (fun m x => Rs.setPut {f} m x) {s})")
                };
                self.effects = true;
                self.assign(&m.receiver, new)?;
                Ok(true)
            }
            Ty::Arr(v) => {
                let v = *v;
                let (s, t) = self.ex(&m.receiver, None)?;
                let new = match name.as_str() {
                    "push" | "push_back" => {
                        let (a, at) = self.ex(a0.unwrap(), Some(&v))?;
                        let a = self.boxed(a, &at, &v)?;
                        format!("({s}.push {a})")
                    }
                    "push_front" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&v))?;
                        format!("(#[{a}] ++ {s})")
                    }
                    "reverse" => format!("{s}.reverse"),
                    "fill" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&v))?;
                        format!("(Array.replicate {s}.size {a})")
                    }
                    "extend" | "extend_from_slice" => {
                        let (a, at) = self.ex(a0.unwrap(), Some(&t))?;
                        let a = if matches!(at, Ty::Opt(_)) { format!("{a}.toArray") } else { a };
                        format!("({s} ++ {a})")
                    }
                    "append" => {
                        let Expr::Reference(r) = a0.unwrap() else { return no("append") };
                        let (a, _) = self.ex(&r.expr, Some(&t))?;
                        self.effects = true;
                        self.assign(&m.receiver, format!("({s} ++ {a})"))?;
                        self.assign(&r.expr, "#[]".into())?;
                        return Ok(true);
                    }
                    "copy_from_slice" | "clone_from_slice" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&t))?;
                        if let Expr::Index(i) = &*m.receiver {
                            let Expr::Range(r) = &*i.index else { return no("copy_from_slice") };
                            let (whole, _) = self.ex(&i.expr, None)?;
                            let lo = match &r.start {
                                Some(e) => self.ex(e, Some(&USIZE))?.0,
                                None => "0".into(),
                            };
                            self.effects = true;
                            let e = (*i.expr).clone();
                            self.assign(&e, format!("(Rs.blit {whole} {lo} {a})"))?;
                            return Ok(true);
                        }
                        a
                    }
                    "clone_from" => self.ex(a0.unwrap(), Some(&t))?.0,
                    "swap" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        let (b, _) = self.ex(&m.args[1], Some(&USIZE))?;
                        format!("(Rs.setIdx (Rs.setIdx {s} {a} (Rs.idx {s} {b})) {b} (Rs.idx {s} {a}))")
                    }
                    "clear" => "#[]".into(),
                    "sort" | "sort_unstable" => format!("(Rs.sortBy {} {s})", self.cmp_fn(&v)?),
                    "sort_by" | "sort_unstable_by" => {
                        let (f, _) = self.fun(a0.unwrap(), &[v.clone(), v.clone()])?;
                        format!("(Rs.sortBy {f} {s})")
                    }
                    "sort_by_key" | "sort_unstable_by_key" => {
                        let (f, k) = self.fun(a0.unwrap(), &[v.clone()])?;
                        let c = self.cmp_fn(&k)?;
                        format!("(Rs.sortBy (fun x y => {c} ({f} x) ({f} y)) {s})")
                    }
                    "dedup" if self.world.has_eq(&v) => format!("(Rs.dedupBy (fun x y => decide (x = y)) {s})"),
                    "dedup_by_key" => {
                        let (f, k) = self.fun(a0.unwrap(), &[v.clone()])?;
                        if !self.world.has_eq(&k) {
                            return no("dedup on floats");
                        }
                        format!("(Rs.dedupBy (fun x y => decide ({f} x = {f} y)) {s})")
                    }
                    "truncate" => {
                        let (a, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        format!("(Rs.slice {s} 0 {a})")
                    }
                    "resize" => {
                        let (n, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        let (a, _) = self.ex(&m.args[1], Some(&v))?;
                        format!("(Rs.slice {s} 0 {n} ++ Array.replicate ({n}.toNat - {s}.size) {a})")
                    }
                    "retain" => {
                        let (f, _) = self.fun(a0.unwrap(), &[v.clone()])?;
                        format!("({s}.filter {f})")
                    }
                    "insert" => {
                        let (k, _) = self.ex(a0.unwrap(), Some(&USIZE))?;
                        let (a, _) = self.ex(&m.args[1], Some(&v))?;
                        format!("(Rs.slice {s} 0 {k} ++ #[{a}] ++ Rs.slice {s} {k} (Int.ofNat {s}.size))")
                    }
                    _ => return no(format!("slice method {name}")),
                };
                self.effects = true;
                self.assign(&m.receiver, new)?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    // ---- formatting

    /// `{}` of a value.
    pub fn display(&mut self, s: String, t: &Ty) -> R<String> {
        Ok(match t {
            Ty::Str => s,
            Ty::Char => format!("(String.singleton {s})"),
            Ty::Int(..) | Ty::Bool => format!("(toString {s})"),
            Ty::Named(id) if self.world.traits.contains_key(&(id.clone(), "Display".to_owned())) => {
                let m = self
                    .world
                    .trait_method(id, "Display", "fmt")
                    .or_else(|| self.world.method(id, "fmt"))
                    .ok_or("Display")?;
                let n = self.refer(&m);
                format!("(({n} (α := α) {s} \"\").toOption.getD \"\")")
            }
            Ty::F => format!("(Num.disp {s})"),
            Ty::Named(id) if self.world.method(id, "to_string").is_some() => {
                let n = self.refer(&self.world.method(id, "to_string").expect("to_string"));
                format!("({n} (α := α) {s})")
            }
            _ => return no("format of a value"),
        })
    }

    /// `{:?}` of a value.
    fn debug(&mut self, s: String, t: &Ty) -> R<String> {
        Ok(match t {
            Ty::Str => format!("(Rs.quoted {s})"),
            Ty::Int(..) | Ty::Bool => format!("(toString {s})"),
            Ty::F => format!("(Rs.debugF {s})"),
            Ty::Opt(v) => {
                let v = self.debug("v".into(), v)?;
                format!("(match {s} with | some v => \"Some(\" ++ {v} ++ \")\" | none => \"None\")")
            }
            Ty::Arr(v) => {
                let v = self.debug("v".into(), v)?;
                format!("(\"[\" ++ Rs.join ({s}.map fun v => {v}) \", \" ++ \"]\")")
            }
            Ty::Named(id) if self.world.is_enum(id) && self.world.derives(id, "Debug") => {
                let names = self.world.unit_variants(id).ok_or("{:?} of a value")?;
                let n = self.refer(id);
                let arms: Vec<String> = names.iter().map(|v| format!("| {n}.{} => {}", crate::ty::ident(v), lean_string(v))).collect();
                format!("(match {s} with {})", arms.join(" "))
            }
            _ => return no("{:?} of a value"),
        })
    }

    pub fn pieces(&mut self, tokens: proc_macro2::TokenStream) -> R<String> {
        struct Args(String, Vec<(Option<String>, Expr)>);
        impl syn::parse::Parse for Args {
            fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
                let f: syn::LitStr = i.parse()?;
                let mut v = Vec::new();
                while !i.is_empty() {
                    i.parse::<syn::Token![,]>()?;
                    if i.is_empty() {
                        break;
                    }
                    if i.peek(syn::Ident) && i.peek2(syn::Token![=]) && !i.peek2(syn::Token![==]) {
                        let n: syn::Ident = i.parse()?;
                        i.parse::<syn::Token![=]>()?;
                        v.push((Some(n.to_string()), i.parse()?));
                    } else {
                        v.push((None, i.parse()?));
                    }
                }
                Ok(Args(f.value(), v))
            }
        }
        let Args(f, args) = syn::parse2(tokens).map_err(|e| e.to_string())?;
        let mut out: Vec<String> = Vec::new();
        let mut lit = String::new();
        let mut it = f.chars().peekable();
        let mut next = 0;
        while let Some(c) = it.next() {
            match c {
                '{' if it.peek() == Some(&'{') => {
                    it.next();
                    lit.push('{');
                }
                '}' => {
                    it.next();
                    lit.push('}');
                }
                '{' => {
                    let spec: String = it.by_ref().take_while(|c| *c != '}').collect();
                    let (name, spec) = spec.split_once(':').map_or((spec.clone(), String::new()), |(a, b)| (a.into(), b.into()));
                    let e: Expr = if name.is_empty() {
                        next += 1;
                        args.get(next - 1).ok_or("format argument")?.1.clone()
                    } else if let Ok(k) = name.parse::<usize>() {
                        args.get(k).ok_or("format argument")?.1.clone()
                    } else if let Some((_, e)) = args.iter().find(|(n, _)| n.as_deref() == Some(&name)) {
                        e.clone()
                    } else {
                        syn::parse_str(&name).map_err(|e| e.to_string())?
                    };
                    if !lit.is_empty() {
                        out.push(lean_string(&lit));
                        lit.clear();
                    }
                    let (s, t) = self.ex(&e, None)?;
                    if spec == "?" {
                        out.push(self.debug(s, &t)?);
                        continue;
                    }
                    let amount = |t: &mut Self, w: &str| -> R<String> {
                        let Some(v) = w.strip_suffix('$') else {
                            return Ok(w.parse::<usize>().map_err(|_| "format spec")?.to_string());
                        };
                        let e: Expr = match args.iter().find(|(n, _)| n.as_deref() == Some(v)) {
                            Some((_, e)) => e.clone(),
                            None => syn::parse_str(v).map_err(|e| e.to_string())?,
                        };
                        Ok(format!("(Int.toNat {})", t.ex(&e, Some(&USIZE))?.0))
                    };
                    let kind = spec.chars().last().filter(|c| matches!(c, 'e' | 'x' | 'X'));
                    let spec = kind.map_or(spec.as_str(), |_| &spec[..spec.len() - 1]);
                    let (mut width, digits) = spec.split_once('.').map_or((spec, None), |(w, p)| (w, Some(p)));
                    let d = match (&t, digits, kind) {
                        (Ty::F, Some(p), None | Some('e')) => {
                            let n = amount(self, p)?;
                            format!("({} {n} {s})", if kind.is_some() { "Num.expo" } else { "Num.fixed" })
                        }
                        (t, None, Some(k @ ('x' | 'X'))) if t.is_int() => {
                            let digits = format!("Nat.toDigits 16 (Int.toNat {s})");
                            let digits = if k == 'X' { format!("({digits}).map Char.toUpper") } else { digits };
                            format!("(String.ofList ({digits}))")
                        }
                        (t, None, None) => self.display(s, t)?,
                        _ => return no("format spec"),
                    };
                    if width.is_empty() {
                        out.push(d);
                        continue;
                    }
                    let (mut fill, mut right) = (' ', t.is_int() || t == Ty::F);
                    let head: Vec<char> = width.chars().take(2).collect();
                    if let [f, '<' | '>', ..] = head[..] {
                        (fill, right) = (f, head[1] == '>');
                        width = &width[f.len_utf8() + 1..];
                    } else if let ['<' | '>', ..] = head[..] {
                        right = head[0] == '>';
                        width = &width[1..];
                    }
                    if let Some(w) = width.strip_prefix('0') {
                        fill = '0';
                        width = w;
                    }
                    let n = amount(self, width)?;
                    out.push(format!("(Rs.{} {n} '{fill}' {d})", if right { "padLeft" } else { "padRight" }));
                }
                c => lit.push(c),
            }
        }
        if !lit.is_empty() || out.is_empty() {
            out.push(lean_string(&lit));
        }
        Ok(if out.len() == 1 { out.remove(0) } else { format!("({})", out.join(" ++ ")) })
    }

    pub fn format(&mut self, m: &syn::Macro) -> R<(String, Ty)> {
        let saved = self.clone();
        match self.pieces(m.tokens.clone()) {
            Ok(s) => Ok((s, Ty::Str)),
            // What a command prints and what a shader says is the program itself.
            Err(why) if self.module.first().is_some_and(|m| m == "bin" || m == "gpu") => Err(why),
            Err(why) => {
                if std::env::var_os("PROJ_FORMAL_CUT").is_some() {
                    eprintln!("cut: {why}: {}", m.tokens);
                }
                // The text of an error message: kept as written, without its values.
                *self = saved;
                self.notes.insert("text cut".into());
                let first = m.tokens.clone().into_iter().next().ok_or("format")?;
                let l: syn::LitStr = syn::parse2(first.into()).map_err(|e| e.to_string())?;
                Ok((lean_string(&l.value()), Ty::Str))
            }
        }
    }

    pub fn write(&mut self, m: &syn::Macro) -> R<(String, Ty)> {
        struct Args(Expr, proc_macro2::TokenStream);
        impl syn::parse::Parse for Args {
            fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
                let e = i.parse()?;
                i.parse::<syn::Token![,]>()?;
                Ok(Args(e, i.parse()?))
            }
        }
        let Args(f, rest) = syn::parse2(m.tokens.clone()).map_err(|e| e.to_string())?;
        let (s, t) = self.ex(&f, None)?;
        if t != Ty::Str {
            return no("write! to a stream");
        }
        let text = self.pieces(rest)?;
        self.keep(&s)?;
        self.assign(&f, format!("({s} ++ {text})"))?;
        Ok(("(.ok ())".into(), Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Unit))))
    }
}
