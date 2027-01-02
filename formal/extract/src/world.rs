//! What every item of the crate is: its type, its signature, its Lean name.

use crate::expr::R;
use crate::table::{left_out, excluded, Crate};
use crate::ty::{ident, lean_mod, Id, Ty};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use syn::{Fields, FnArg, ImplItem, Item, Type};

#[derive(Clone, Debug)]
pub struct Sig {
    pub vars: Vec<String>,
    /// The type parameters that stand for one type of the model.
    pub generics: BTreeMap<String, Ty>,
    /// The constant parameters a call gives between `::<` and `>`: the last ones of the Lean function.
    pub consts: Vec<String>,
    pub args: Vec<Ty>,
    pub names: Vec<Option<syn::Pat>>,
    /// The parameters passed by `&mut`: the Lean function gives their new values back, after the value.
    /// When it fails, they are lost, unless it `keeps` them.
    pub muts: Vec<usize>,
    /// The error comes with the new values: a command prints before it fails.
    pub keeps: bool,
    pub raw_ret: Ty,
    /// What the Lean function gives.
    pub ret: Ty,
}

#[derive(Clone)]
pub enum Def<'a> {
    Const(&'a Type, &'a syn::Expr),
    Fn(&'a syn::Signature, &'a syn::Block, Option<Id>),
    Struct(&'a syn::ItemStruct),
    Enum(&'a syn::ItemEnum),
    /// `derive(PartialEq)` of a type with floats inside.
    Beq(Id),
    /// A trait used as a type: the record of its methods.
    Trait(&'a syn::ItemTrait),
    /// The record a type with `impl Trait` is.
    ToTrait(Id, Id),
}

pub struct World<'a> {
    pub krate: &'a Crate,
    pub defs: BTreeMap<Id, Def<'a>>,
    pub lines: BTreeMap<Id, (usize, usize)>,
    /// `(type, trait) -> methods it writes`.
    pub traits: BTreeMap<(Id, String), Vec<String>>,
    conversions: BTreeMap<(Id, String), Id>,
    types: BTreeMap<Id, (Vec<String>, &'a Type)>,
    alpha: RefCell<BTreeMap<Id, Option<bool>>>,
    /// `(owner, name) -> type` of the associated types of the implementations.
    assoc: BTreeMap<(Id, String), &'a Type>,
    /// The bounds of the parameters of a generic struct, `Classic<K>` with `K: Kernel`.
    params: BTreeMap<(Id, String), Ty>,
    /// The Lean text of the functions the outside answers.
    pub externs: BTreeMap<Id, String>,
    /// What `model/notes.txt` says of a function.
    pub said: BTreeMap<Id, String>,
    /// The module of a method written in a trait of the vectors.
    written_in: BTreeMap<Id, Vec<String>>,
}

/// The types of the model for the traits of `src/simd/vec.rs`.
fn packet(name: &str) -> Option<Ty> {
    let name = match name {
        "Vector" | "VectorMath" => "Packet",
        "SimdToken" => "PacketToken",
        "Mask" => "PacketMask",
        _ => return None,
    };
    Some(Ty::Named(Id { module: vec!["outside".into()], name: name.into() }))
}

/// The traits that stand for a type somewhere.
/// The function as the source writes it, when the model runs a stand-in under its name.
pub const WRITTEN: &str = "_written";

const RECORDS: &[&str] = &["Step", "Kernel", "UnitForward", "ProjectedBatch", "Grid", "GridSet", "GridProvider", "FileApi", "NetworkCallbacks", "Transform", "Lanes", "Lanes3", "UnitLanes"];

/// A type as part of a name: `Crs::from_ProjectedCRS`.
fn type_key(t: &Ty) -> String {
    match t {
        Ty::Named(i) => i.name.clone(),
        t => format!("{t:?}").chars().filter(|c| c.is_alphanumeric()).collect(),
    }
}

/// The variant marked `#[default]`.
pub fn default_variant(e: &syn::ItemEnum) -> Option<usize> {
    e.variants.iter().position(|v| v.attrs.iter().any(|a| a.path().is_ident("default")))
}

impl<'a> World<'a> {
    pub fn new(krate: &'a Crate) -> Self {
        let mut w = Self {
            krate,
            defs: BTreeMap::new(),
            lines: BTreeMap::new(),
            traits: BTreeMap::new(),
            conversions: BTreeMap::new(),
            types: BTreeMap::new(),
            alpha: RefCell::default(),
            assoc: BTreeMap::new(),
            params: BTreeMap::new(),
            externs: BTreeMap::new(),
            written_in: BTreeMap::new(),
            said: BTreeMap::new(),
        };
        let said: Vec<(Id, String)> = krate
            .said
            .iter()
            .map(|(path, text)| {
                let parts: Vec<String> = path.split("::").map(str::to_owned).collect();
                let k = parts.iter().position(|p| p.starts_with(char::is_uppercase)).unwrap_or(parts.len() - 1);
                (Id { module: parts[..k].to_vec(), name: parts[k..].join("::") }, text.clone())
            })
            .collect();
        for m in krate.modules.values() {
            for i in &m.items {
                if let Item::Type(t) = i {
                    let vars = t.generics.type_params().map(|p| p.ident.to_string()).collect();
                    w.types.insert(Id { module: m.path.clone(), name: t.ident.to_string() }, (vars, &t.ty));
                }
            }
        }
        for m in krate.modules.values() {
            for i in &m.items {
                w.item(&m.path, i);
            }
        }
        for m in krate.modules.values() {
            for i in &m.items {
                let Item::Fn(f) = i else { continue };
                let Some(a) = f.attrs.iter().find(|a| a.path().is_ident("lean")) else { continue };
                let syn::Meta::NameValue(nv) = &a.meta else { continue };
                let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = &nv.value else { continue };
                w.externs.insert(Id { module: m.path.clone(), name: f.sig.ident.to_string() }, s.value());
            }
        }
        for m in krate.modules.values() {
            for i in &m.items {
                if let Item::Impl(imp) = i {
                    w.struct_params(&m.path, imp);
                }
            }
        }
        // The methods of a type first: a trait method of the same name takes the longer one.
        for own in [true, false] {
            for m in krate.modules.values() {
                for i in &m.items {
                    if let Item::Impl(imp) = i {
                        if imp.trait_.is_none() == own {
                            w.implementation(&m.path, imp);
                        }
                    }
                }
            }
        }
        // A parameter that only the use of the struct bounds.
        for (id, text) in said {
            w.said.entry(id).or_insert(text);
        }
        let of = |m: &[&str], n: &str| Id { module: m.iter().map(|s| (*s).to_owned()).collect(), name: n.into() };
        let model = ["projections", "models", "defmodel"];
        w.params.insert((of(&model, "Slot"), "G".into()), Ty::Named(of(&model, "GridSet")));
        let ids: Vec<Id> = w.defs.keys().cloned().collect();
        for id in ids {
            if matches!(w.defs[&id], Def::Struct(_) | Def::Enum(_)) && w.derives(&id, "PartialEq") && !w.has_eq(&Ty::Named(id.clone())) {
                w.defs.insert(Id { module: id.module.clone(), name: format!("{}::beq", id.name) }, Def::Beq(id));
            }
        }
        let records: BTreeMap<String, Id> = w
            .defs
            .iter()
            .filter(|(_, d)| matches!(d, Def::Trait(_)))
            .map(|(id, _)| (id.name.clone(), id.clone()))
            .collect();
        let pairs: Vec<(Id, Id)> =
            w.traits.keys().filter_map(|(id, t)| records.get(t).map(|t| (id.clone(), t.clone()))).collect();
        for (id, t) in pairs {
            let name = format!("{}::to{}", id.name, t.name);
            w.defs.insert(Id { module: id.module.clone(), name }, Def::ToTrait(id, t));
        }
        w
    }

    pub fn is_replaced(&self, id: &Id) -> bool {
        let name = crate::emit::show(id);
        self.krate.replaced.contains_key(&name) && !self.krate.same.contains(&name)
    }

    fn put(&mut self, id: Id, def: Def<'a>, span: proc_macro2::Span) {
        let def = match (def, self.krate.replaced.get(&crate::emit::show(&id))) {
            (Def::Fn(_, _, owner), Some(f)) if self.krate.same.contains(&crate::emit::show(&id)) => Def::Fn(&f.sig, &f.block, owner),
            (Def::Fn(sig, body, owner), Some(f)) => {
                let written = Id { module: id.module.clone(), name: format!("{}{WRITTEN}", id.name) };
                self.lines.insert(written.clone(), (span.start().line, span.end().line));
                self.defs.insert(written, Def::Fn(sig, body, owner.clone()));
                Def::Fn(&f.sig, &f.block, owner)
            }
            (d, _) => d,
        };
        self.lines.insert(id.clone(), (span.start().line, span.end().line));
        self.defs.insert(id, def);
    }

    fn item(&mut self, path: &[String], i: &'a Item) {
        use syn::spanned::Spanned;
        let id = |n: &syn::Ident| Id { module: path.to_vec(), name: n.to_string() };
        match i {
            Item::Const(c) if !excluded(&c.attrs) => self.put(id(&c.ident), Def::Const(&c.ty, &c.expr), c.span()),
            Item::Static(c) if !excluded(&c.attrs) => self.put(id(&c.ident), Def::Const(&c.ty, &c.expr), c.span()),
            Item::Fn(f) if !left_out(&f.attrs) => self.put(id(&f.sig.ident), Def::Fn(&f.sig, &f.block, None), f.span()),
            Item::Struct(s) if !excluded(&s.attrs) => self.put(id(&s.ident), Def::Struct(s), s.span()),
            Item::Enum(e) if !excluded(&e.attrs) => self.put(id(&e.ident), Def::Enum(e), e.span()),
            Item::Trait(t) if !excluded(&t.attrs) && RECORDS.contains(&t.ident.to_string().as_str()) => {
                let owner = id(&t.ident);
                self.put(owner.clone(), Def::Trait(t), t.span());
                for i in &t.items {
                    if let syn::TraitItem::Fn(f) = i {
                        if let (Some(b), false) = (&f.default, excluded(&f.attrs)) {
                            let id = Id { module: path.to_vec(), name: format!("{}::{}", owner.name, f.sig.ident) };
                            self.put(id, Def::Fn(&f.sig, b, Some(owner.clone())), f.span());
                        }
                    }
                }
            }
            Item::Trait(t) if t.ident == "VectorMath" => {
                let owner = Id { module: vec!["outside".into()], name: "Packet".into() };
                for i in &t.items {
                    let syn::TraitItem::Fn(f) = i else { continue };
                    let Some(b) = &f.default else { continue };
                    let id = Id { module: owner.module.clone(), name: format!("Packet::{}", f.sig.ident) };
                    self.written_in.insert(id.clone(), path.to_vec());
                    self.put(id, Def::Fn(&f.sig, b, Some(owner.clone())), f.span());
                }
            }
            _ => {}
        }
    }

    /// `impl<K: Kernel> Classic<K>` says what the `K` of the struct is.
    fn struct_params(&mut self, path: &[String], imp: &'a syn::ItemImpl) {
        let Type::Path(p) = &*imp.self_ty else { return };
        let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some((m, n)) = self.krate.resolve(path, &segs) else { return };
        let owner = Id { module: m, name: n };
        for g in imp.generics.type_params() {
            let bounds = g.bounds.iter().chain(imp.generics.where_clause.iter().flat_map(|w| {
                w.predicates.iter().flat_map(|q| match q {
                    syn::WherePredicate::Type(t) if matches!(&t.bounded_ty, Type::Path(x) if x.path.is_ident(&g.ident)) => {
                        t.bounds.iter().collect::<Vec<_>>()
                    }
                    _ => vec![],
                })
            }));
            let bounds: Vec<_> = bounds.collect();
            if let Ok(t) = self.bounds(path, None, bounds.into_iter(), &BTreeMap::new()) {
                self.params.insert((owner.clone(), g.ident.to_string()), t);
            }
        }
    }

    fn implementation(&mut self, path: &[String], imp: &'a syn::ItemImpl) {
        use syn::spanned::Spanned;
        if excluded(&imp.attrs) {
            return;
        }
        let Type::Path(p) = &*imp.self_ty else { return };
        let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let Some((m, n)) = self.krate.resolve(path, &segs) else { return };
        let owner = self.alias(&Id { module: m, name: n });
        let tr = imp.trait_.as_ref().map(|(_, p, _)| p.segments.last().unwrap());
        let tname = tr.map(|t| t.ident.to_string()).unwrap_or_default();
        let from = (tname == "From")
            .then(|| match &tr.unwrap().arguments {
                syn::PathArguments::AngleBracketed(a) => match a.args.first() {
                    Some(syn::GenericArgument::Type(t)) => self.ty(path, None, t).ok().map(|t| type_key(&t)),
                    _ => None,
                },
                _ => None,
            })
            .flatten();
        let mut names = Vec::new();
        for i in &imp.items {
            match i {
                ImplItem::Fn(f) if !left_out(&f.attrs) => {
                    let mut name = f.sig.ident.to_string();
                    names.push(name.clone());
                    if let Some(from) = &from {
                        name = format!("from_{from}");
                    }
                    let mut id = Id { module: owner.module.clone(), name: format!("{}::{name}", owner.name) };
                    if !tname.is_empty() && from.is_none() && self.defs.contains_key(&id) {
                        id.name = format!("{}::{tname}_{name}", owner.name);
                    }
                    if let Some(from) = &from {
                        self.conversions.insert((owner.clone(), from.clone()), id.clone());
                    }
                    self.put(id, Def::Fn(&f.sig, &f.block, Some(owner.clone())), f.span());
                }
                ImplItem::Const(c) => {
                    let id = Id { module: owner.module.clone(), name: format!("{}::{}", owner.name, c.ident) };
                    self.put(id, Def::Const(&c.ty, &c.expr), c.span());
                }
                ImplItem::Type(t) => {
                    self.assoc.insert((owner.clone(), t.ident.to_string()), &t.ty);
                }
                _ => {}
            }
        }
        if !tname.is_empty() {
            self.traits.insert((owner, tname), names);
        }
    }

    pub fn alias(&self, id: &Id) -> Id {
        if let Some((_, Type::Path(p))) = self.types.get(id) {
            let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            if let Some((m, n)) = self.krate.resolve(&id.module, &segs) {
                return self.alias(&Id { module: m, name: n });
            }
        }
        id.clone()
    }

    fn attrs(&self, id: &Id) -> &'a [syn::Attribute] {
        match self.defs.get(id) {
            Some(Def::Struct(s)) => &s.attrs,
            Some(Def::Enum(e)) => &e.attrs,
            _ => &[],
        }
    }

    pub fn derives(&self, id: &Id, what: &str) -> bool {
        self.attrs(id).iter().any(|a| a.path().is_ident("derive") && {
            let t = quote::quote!(#a).to_string();
            t.split(|c: char| !c.is_alphanumeric()).any(|w| w == what)
        })
    }

    /// `derive(Default)` gives what Lean's `Inhabited` gives: zeros, empties and the first variant.
    /// `Default::default()` of a type that derives it: Lean's default array is empty, a Rust one is full.
    pub fn default_value(&self, id: &Id, lean: &str) -> String {
        let Some(Def::Struct(s)) = self.defs.get(id) else { return format!("(default : {lean})") };
        let full: Vec<String> = s
            .fields
            .iter()
            .filter_map(|f| match (&f.ident, &f.ty) {
                (Some(name), Type::Array(a)) => match &a.len {
                    syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(n), .. }) => {
                        Some(format!("{} := Array.replicate {} default", crate::ty::ident(&name.to_string()), n.base10_digits()))
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        if full.is_empty() {
            return format!("(default : {lean})");
        }
        format!("({{ (default : {lean}) with {} }} : {lean})", full.join(", "))
    }

    pub fn derives_default(&self, id: &Id) -> bool {
        if !self.derives(id, "Default") {
            return false;
        }
        match self.defs.get(id) {
            Some(Def::Enum(e)) => default_variant(e).is_some(),
            Some(Def::Struct(s)) => s.fields.iter().all(|f| match self.ty(&id.module, Some(id), &f.ty) {
                Ok(Ty::Named(n)) => self.derives_default(&n),
                Ok(_) => true,
                Err(_) => false,
            }),
            _ => false,
        }
    }

    /// `fn x_mut(&mut self) -> &mut T` that only picks a place: read, it is that place.
    pub fn lends(&self, id: &Id) -> bool {
        id.name.split_once("::").is_some_and(|(o, n)| self.accessor(&Id { module: id.module.clone(), name: o.into() }, n).is_some())
    }

    /// The body of `fn x_mut(&mut self) -> &mut T` when it only picks a place.
    pub fn accessor(&self, id: &Id, name: &str) -> Option<syn::Expr> {
        let Some(Def::Fn(s, b, Some(_))) = self.defs.get(&self.method(id, name)?) else { return None };
        let lends = matches!(&s.output, syn::ReturnType::Type(_, t) if matches!(&**t, Type::Reference(r) if r.mutability.is_some()));
        match b.stmts.as_slice() {
            [syn::Stmt::Expr(e, None)] if lends && !matches!(e, syn::Expr::Path(_)) => Some(e.clone()),
            _ => None,
        }
    }

    /// `fn lock(&self) -> MutexGuard<T>`.
    pub fn gives_guard(&self, id: &Id, name: &str) -> bool {
        let Some(Def::Fn(s, ..)) = self.method(id, name).and_then(|m| self.defs.get(&m)) else { return false };
        quote::quote!(#s).to_string().contains("Guard")
    }

    pub fn is_unit_struct(&self, id: &Id) -> bool {
        matches!(self.defs.get(id), Some(Def::Struct(s)) if matches!(s.fields, Fields::Unit))
    }

    pub fn is_trait(&self, id: &Id) -> bool {
        matches!(self.defs.get(id), Some(Def::Trait(_)))
    }

    /// `trait UnitLanes: Kernel`: a record of the one has the methods of the other.
    pub fn record_above(&self, id: &Id) -> Option<Id> {
        let Some(Def::Trait(t)) = self.defs.get(id) else { return None };
        if t.ident != "UnitLanes" {
            return None;
        }
        let (m, n) = self.krate.resolve(&id.module, &["Kernel".to_owned()])?;
        Some(Id { module: m, name: n })
    }

    /// The methods of a trait record, in the order of the trait.
    pub fn trait_methods(&self, id: &Id) -> Vec<&'a syn::Signature> {
        let Some(Def::Trait(t)) = self.defs.get(id) else { return vec![] };
        let above = self.record_above(id).and_then(|a| match self.defs.get(&a) {
            Some(Def::Trait(t)) => Some(t),
            _ => None,
        });
        above
            .into_iter()
            .flat_map(|t| &t.items)
            .chain(&t.items)
            .filter_map(|i| match i {
                syn::TraitItem::Fn(f) if !excluded(&f.attrs) => Some(&f.sig),
                _ => None,
            })
            .collect()
    }

    /// What a call of `method` on a value of `id` needs: the function, or the field of a trait record.
    pub fn callee(&self, id: &Id, method: &str) -> Option<R<Sig>> {
        if self.is_trait(id) {
            if let Some(above) = self.record_above(id) {
                if self.trait_methods(&above).iter().any(|s| s.ident == method) {
                    return self.callee(&above, method);
                }
            }
            let s = self.trait_methods(id).into_iter().find(|s| s.ident == method)?;
            return Some(self.signature(id, s, Some(id)));
        }
        self.sig(&self.method(id, method)?)
    }

    pub fn is_enum(&self, id: &Id) -> bool {
        matches!(self.defs.get(id), Some(Def::Enum(_)))
    }

    /// `==` on it is decidable in Lean: no float inside.
    pub fn has_eq(&self, t: &Ty) -> bool {
        match t {
            Ty::F | Ty::F32 | Ty::Unknown | Ty::Fun(..) | Ty::Var(_) => false,
            Ty::Tuple(v) => v.iter().all(|t| self.has_eq(t)),
            Ty::Arr(t) | Ty::Opt(t) => self.has_eq(t),
            Ty::Res(..) => false,
            Ty::Map(k, v, _) => self.has_eq(k) && self.has_eq(v),
            Ty::Set(k, _) => self.has_eq(k),
            Ty::Named(id) => !self.has_alpha(id) && !self.has_fun(t) && !self.recursive(id) && !self.holds_recursive(id, &mut BTreeSet::new()),
            _ => true,
        }
    }

    /// Whether the Lean type takes `α`.
    pub fn has_alpha(&self, id: &Id) -> bool {
        if let Some(v) = self.alpha.borrow().get(id) {
            return v.unwrap_or(false);
        }
        self.alpha.borrow_mut().insert(id.clone(), None);
        let tys: Vec<Ty> = match self.defs.get(id) {
            Some(Def::Struct(s)) => s.fields.iter().filter_map(|f| self.ty(&id.module, Some(id), &f.ty).ok()).collect(),
            Some(Def::Enum(e)) => {
                e.variants.iter().flat_map(|v| v.fields.iter()).filter_map(|f| self.ty(&id.module, Some(id), &f.ty).ok()).collect()
            }
            Some(Def::Trait(_)) => {
                self.alpha.borrow_mut().insert(id.clone(), Some(true));
                return true;
            }
            _ => vec![],
        };
        let r = tys.iter().any(|t| self.mentions_alpha(t));
        self.alpha.borrow_mut().insert(id.clone(), Some(r));
        r
    }

    fn mentions_alpha(&self, t: &Ty) -> bool {
        match t {
            Ty::F | Ty::F32 => true,
            Ty::Tuple(v) => v.iter().any(|t| self.mentions_alpha(t)),
            Ty::Arr(t) | Ty::Opt(t) => self.mentions_alpha(t),
            Ty::Res(a, b) => self.mentions_alpha(a) || self.mentions_alpha(b),
            Ty::Map(a, b, _) => self.mentions_alpha(a) || self.mentions_alpha(b),
            Ty::Set(a, _) => self.mentions_alpha(a),
            Ty::Fun(a, r) => a.iter().any(|t| self.mentions_alpha(t)) || self.mentions_alpha(r),
            Ty::Named(id) => self.has_alpha(id),
            _ => false,
        }
    }

    pub fn ty(&self, module: &[String], self_ty: Option<&Id>, t: &Type) -> R<Ty> {
        self.ty_with(module, self_ty, t, &BTreeMap::new())
    }

    pub fn ty_with(&self, module: &[String], self_ty: Option<&Id>, t: &Type, generics: &BTreeMap<String, Ty>) -> R<Ty> {
        let sub = |t: &Type| self.ty_with(module, self_ty, t, generics);
        if let Type::Path(p) = t {
            if let Some(g) = p.path.get_ident().and_then(|i| generics.get(&i.to_string())) {
                return Ok(g.clone());
            }
        }
        Ok(match t {
            Type::Paren(p) => sub(&p.elem)?,
            Type::Group(p) => sub(&p.elem)?,
            Type::Reference(r) => sub(&r.elem)?,
            Type::Tuple(ts) if ts.elems.is_empty() => Ty::Unit,
            Type::Tuple(ts) => Ty::Tuple(ts.elems.iter().map(sub).collect::<R<_>>()?),
            Type::Array(a) => Ty::Arr(Box::new(sub(&a.elem)?)),
            Type::Slice(a) => Ty::Arr(Box::new(sub(&a.elem)?)),
            Type::Infer(_) => Ty::Unknown,
            Type::BareFn(f) => {
                let args = f.inputs.iter().map(|a| sub(&a.ty)).collect::<R<_>>()?;
                let ret = match &f.output {
                    syn::ReturnType::Default => Ty::Unit,
                    syn::ReturnType::Type(_, t) => sub(t)?,
                };
                Ty::Fun(args, Box::new(ret))
            }
            Type::ImplTrait(i) => self.bounds(module, self_ty, i.bounds.iter(), generics)?,
            Type::TraitObject(i) => self.bounds(module, self_ty, i.bounds.iter(), generics)?,
            Type::Path(p) => {
                let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                let last = p.path.segments.last().unwrap();
                let args: Vec<&Type> = match &last.arguments {
                    syn::PathArguments::AngleBracketed(a) => {
                        a.args.iter().filter_map(|a| if let syn::GenericArgument::Type(t) = a { Some(t) } else { None }).collect()
                    }
                    _ => vec![],
                };
                let name = last.ident.to_string();
                if let (1, Some(o)) = (segs.len(), self_ty) {
                    if let Some(t) = self.params.get(&(o.clone(), name.clone())) {
                        return Ok(t.clone());
                    }
                }
                if let ([head, last], Some(Ty::Fun(_, r))) = (segs.as_slice(), segs.first().and_then(|h| generics.get(h))) {
                    if last == "Output" && !head.is_empty() {
                        return Ok((**r).clone());
                    }
                }
                if let [head, last] = segs.as_slice() {
                    let owner = match generics.get(head) {
                        Some(Ty::Named(i)) => Some(i.clone()),
                        _ if head == "Self" => self_ty.cloned(),
                        _ => match self_ty.and_then(|o| self.params.get(&(o.clone(), head.clone()))) {
                            Some(Ty::Named(i)) => Some(i.clone()),
                            _ => None,
                        },
                    };
                    if let Some(o) = owner {
                        if let Some(t) = self.assoc.get(&(o.clone(), last.clone())) {
                            return self.ty(module, Some(&o), t).or_else(|_| self.ty(&o.module, Some(&o), t));
                        }
                        if let Some(Def::Trait(t)) = self.defs.get(&o) {
                            for i in &t.items {
                                if let syn::TraitItem::Type(a) = i {
                                    if a.ident == last {
                                        return self.bounds(&o.module, None, a.bounds.iter(), generics);
                                    }
                                }
                            }
                        }
                    }
                }
                if segs.len() == 1 && name == "Self" {
                    return self_ty.cloned().map(Ty::Named).ok_or("Self".into());
                }
                match (name.as_str(), args.as_slice()) {
                    ("f64", _) => return Ok(Ty::F),
                    ("f32", _) => return Ok(Ty::F32),
                    ("bool", _) => return Ok(Ty::Bool),
                    ("str" | "String", _) => return Ok(Ty::Str),
                    ("char", _) => return Ok(Ty::Char),
                    ("Ordering", _) if segs.len() == 1 || segs[segs.len() - 2] == "cmp" => return Ok(Ty::Ordering),
                    ("Formatter", _) => return Ok(Ty::Str),
                    ("Result", []) if segs.len() >= 2 && segs[segs.len() - 2] == "fmt" => {
                        return Ok(Ty::Res(Box::new(Ty::Unit), Box::new(Ty::Unit)))
                    }
                    ("Error", []) if segs.len() == 2 && segs[0] == "fmt" => return Ok(Ty::Unit),
                    // In milliseconds.
                    ("Duration", []) => return Ok(Ty::Int(64, false)),
                    ("NonZeroUsize", []) => return Ok(Ty::Int(64, false)),
                    // A flag set through `&self`: the model keeps the value it is built with.
                    ("AtomicBool", _) => return Ok(Ty::Bool),
                    ("Range", [t]) => {
                        let t = sub(t)?;
                        return Ok(Ty::Tuple(vec![t.clone(), t]));
                    }
                    ("AtomicUsize" | "AtomicU64", _) => return Ok(Ty::Int(64, false)),
                    ("AtomicU32", _) => return Ok(Ty::Int(32, false)),
                    ("Connection", _) if self.krate.resolve(module, &segs).is_none() => return Ok(Ty::Unit),
                    // One thread at a time: a lock is what it guards.
                    ("Mutex" | "RwLock" | "MutexGuard" | "RwLockReadGuard" | "RefCell" | "Cell" | "NonNull", [t]) => return sub(t),
                    ("OnceLock" | "OnceCell", [t]) => return Ok(Ty::Opt(Box::new(sub(t)?))),
                    ("Path" | "PathBuf" | "OsStr" | "OsString", _) => return Ok(Ty::Str),
                    ("BTreeMap", [k, v]) => return Ok(Ty::Map(Box::new(sub(k)?), Box::new(sub(v)?), true)),
                    ("HashMap", [k, v, ..]) => return Ok(Ty::Map(Box::new(sub(k)?), Box::new(sub(v)?), false)),
                    ("BTreeSet", [k]) => return Ok(Ty::Set(Box::new(sub(k)?), true)),
                    ("HashSet", [k, ..]) => return Ok(Ty::Set(Box::new(sub(k)?), false)),
                    ("Weak", [t]) => return Ok(Ty::Opt(Box::new(sub(t)?))),
                    ("VecDeque", [t]) => return Ok(Ty::Arr(Box::new(sub(t)?))),
                    ("Vec", [t]) => return Ok(Ty::Arr(Box::new(sub(t)?))),
                    ("Box" | "Arc" | "Rc" | "Cow", [t]) => return sub(t),
                    ("Option", [t]) => return Ok(Ty::Opt(Box::new(sub(t)?))),
                    ("Result", [t]) if segs.len() >= 2 && matches!(segs[segs.len() - 2].as_str(), "io" | "rusqlite") => {
                        let name = if segs[segs.len() - 2] == "io" { "IoError" } else { "SqlError" };
                        let e = Ty::Named(Id { module: vec!["outside".into()], name: name.into() });
                        return Ok(Ty::Res(Box::new(sub(t)?), Box::new(e)));
                    }
                    ("Result", [t, e]) if segs.len() == 1 => return Ok(Ty::Res(Box::new(sub(t)?), Box::new(sub(e)?))),
                    _ => {}
                }
                if let Some(t) = Ty::int_name(&name) {
                    return Ok(t);
                }
                if let Some((m, n)) = self.krate.resolve(module, &segs) {
                    let id = Id { module: m, name: n };
                    if let Some((vars, t)) = self.types.get(&id) {
                        let given = vars.iter().zip(&args).map(|(v, a)| Ok((v.clone(), sub(a)?))).collect::<R<_>>()?;
                        return self.ty_with(&id.module, None, t, &given);
                    }
                    if self.defs.contains_key(&id) {
                        return Ok(Ty::Named(id));
                    }
                }
                return Err(format!("type {}", segs.join("::")));
            }
            _ => return Err("type".into()),
        })
    }

    fn bounds<'b>(
        &self,
        module: &[String],
        self_ty: Option<&Id>,
        bs: impl Iterator<Item = &'b syn::TypeParamBound>,
        generics: &BTreeMap<String, Ty>,
    ) -> R<Ty> {
        for b in bs {
            let syn::TypeParamBound::Trait(t) = b else { continue };
            let last = t.path.segments.last().unwrap();
            let name = last.ident.to_string();
            if let Some(t) = packet(&name) {
                return Ok(t);
            }
            if name == "NullaryFnOnce" {
                return Ok(Ty::Fun(vec![], Box::new(Ty::Var("Output".into()))));
            }
            if matches!(name.as_str(), "ApiFile" | "Read" | "Seek" | "BufRead") {
                return Ok(Ty::Named(Id { module: vec!["outside".into()], name: "File".into() }));
            }
            // The model reads the public functions on `f64` and on pairs of them.
            if name == "CoordinateType" {
                return Ok(Ty::F);
            }
            if name == "Coord" {
                return Ok(Ty::Tuple(vec![Ty::F, Ty::F]));
            }
            if name == "Write" {
                return Ok(Ty::Named(Id { module: vec!["outside".into()], name: "Sink".into() }));
            }
            // An error behind `dyn Error` is its text.
            if name == "Error" {
                return Ok(Ty::Str);
            }
            if RECORDS.contains(&name.as_str()) {
                let segs: Vec<String> = t.path.segments.iter().map(|s| s.ident.to_string()).collect();
                if let Some((m, n)) = self.krate.resolve(module, &segs) {
                    return Ok(Ty::Named(Id { module: m, name: n }));
                }
            }
            if let syn::PathArguments::AngleBracketed(a) = &last.arguments {
                let first = a.args.first();
                match (name.as_str(), first) {
                    ("IntoIterator" | "Iterator" | "ExactSizeIterator" | "DoubleEndedIterator", Some(syn::GenericArgument::AssocType(t))) => {
                        return Ok(Ty::Arr(Box::new(self.ty_with(module, self_ty, &t.ty, generics)?)));
                    }
                    ("Into" | "AsRef" | "Borrow", Some(syn::GenericArgument::Type(t))) => {
                        return self.ty_with(module, self_ty, t, generics);
                    }
                    _ => {}
                }
            }
            if name == "Share" {
                return Ok(Ty::Named(Id { module: vec!["iso19111".into(), "model".into()], name: "Crs".into() }));
            }
            if name == "Display" || name == "ToString" {
                return Ok(Ty::Str);
            }
            if let syn::PathArguments::Parenthesized(p) = &last.arguments {
                let args = p.inputs.iter().map(|t| self.ty_with(module, self_ty, t, generics)).collect::<R<Vec<Ty>>>()?;
                let ret = match &p.output {
                    syn::ReturnType::Default => Ty::Unit,
                    syn::ReturnType::Type(_, t) => self.ty_with(module, self_ty, t, generics)?,
                };
                let lent = |t: &Type| matches!(t, Type::Reference(r) if r.mutability.is_some());
                let ret = match (ret, args.as_slice()) {
                    (Ty::Res(t, e), [one]) if *t == Ty::Unit && p.inputs.iter().all(lent) => Ty::Res(Box::new(one.clone()), e),
                    (ret, _) => ret,
                };
                return Ok(Ty::Fun(args, Box::new(ret)));
            }
            return Err(format!("trait object {}", last.ident));
        }
        Err("trait object".into())
    }

    /// A Lean type; `Err` when it needs an item that is not translated.
    pub fn lean_ty(&self, module: &[String], t: &Ty, deps: &mut BTreeSet<Id>) -> R<String> {
        Ok(match t {
            Ty::F | Ty::F32 => "α".into(),
            Ty::Int(..) => "Int".into(),
            Ty::Bool => "Bool".into(),
            Ty::Str => "String".into(),
            Ty::Char => "Char".into(),
            Ty::Unit => "Unit".into(),
            Ty::Tuple(v) => {
                let v = v.iter().map(|t| self.lean_ty(module, t, deps)).collect::<R<Vec<_>>>()?;
                format!("({})", v.join(" × "))
            }
            Ty::Arr(t) => format!("(Array {})", self.lean_ty(module, t, deps)?),
            Ty::Opt(t) => format!("(Option {})", self.lean_ty(module, t, deps)?),
            Ty::Res(a, e) => format!("(Except {} {})", self.lean_ty(module, e, deps)?, self.lean_ty(module, a, deps)?),
            Ty::Fun(a, r) if a.is_empty() => format!("(Unit → {})", self.lean_ty(module, r, deps)?),
            Ty::Fun(a, r) => {
                let mut v = a.iter().map(|t| self.lean_ty(module, t, deps)).collect::<R<Vec<_>>>()?;
                v.push(self.lean_ty(module, r, deps)?);
                format!("({})", v.join(" → "))
            }
            Ty::Named(id) => {
                if !matches!(self.defs.get(id), Some(Def::Struct(_) | Def::Enum(_) | Def::Trait(_))) {
                    return Err(format!("type {}", id.name));
                }
                deps.insert(id.clone());
                let n = self.name(module, id);
                if self.has_alpha(id) {
                    format!("({n} α)")
                } else {
                    n
                }
            }
            Ty::Var(n) => format!("{n}'"),
            Ty::Ordering => "Ordering".into(),
            Ty::Map(k, v, _) => {
                format!("(Array ({} × {}))", self.lean_ty(module, k, deps)?, self.lean_ty(module, v, deps)?)
            }
            Ty::Set(k, _) => format!("(Array {})", self.lean_ty(module, k, deps)?),
            Ty::Unknown => return Err("type not inferred".into()),
        })
    }

    pub fn name(&self, _from: &[String], id: &Id) -> String {
        format!("{}.{}", lean_mod(&id.module), self.local_name(id))
    }

    /// The name inside the namespace of its module. `Ellipsoid::a()` beside the field `a` is `Ellipsoid.a'`.
    pub fn local_name(&self, id: &Id) -> String {
        let parts: Vec<String> = id.name.split("::").map(ident).collect();
        if let [owner, last] = parts.as_slice() {
            let o = Id { module: id.module.clone(), name: id.name.split_once("::").unwrap().0.into() };
            if self.field_ty(&o, id.name.split_once("::").unwrap().1).is_ok() {
                return format!("{owner}.{last}'");
            }
        }
        parts.join(".")
    }

    pub fn const_ty(&self, id: &Id) -> Option<R<Ty>> {
        let Some(Def::Const(t, _)) = self.defs.get(id) else { return None };
        let owner = id.name.split_once("::").map(|(o, _)| Id { module: id.module.clone(), name: o.into() });
        Some(self.ty(&id.module, owner.as_ref(), t))
    }

    pub fn sig(&self, id: &Id) -> Option<R<Sig>> {
        match self.defs.get(id)? {
            Def::Fn(s, _, owner) => Some(self.signature(id, s, owner.as_ref())),
            Def::ToTrait(o, t) => {
                let step = Ty::Named(t.clone());
                Some(Ok(Sig { vars: vec![], generics: BTreeMap::new(), consts: vec![], args: vec![Ty::Named(o.clone())], names: vec![None], muts: vec![], keeps: false, raw_ret: step.clone(), ret: step }))
            }
            _ => None,
        }
    }

    /// The module whose names a function body sees: an `impl` may stand in another module than its type.
    pub fn home(&self, id: &Id) -> Vec<String> {
        self.homes().get(id).cloned().unwrap_or_else(|| id.module.clone())
    }

    fn homes(&self) -> BTreeMap<Id, Vec<String>> {
        thread_local!(static CACHE: RefCell<Option<BTreeMap<Id, Vec<String>>>> = const { RefCell::new(None) });
        CACHE.with(|c| {
            if c.borrow().is_none() {
                let mut out = BTreeMap::new();
                for m in self.krate.modules.values() {
                    for i in &m.items {
                        let Item::Impl(imp) = i else { continue };
                        out.extend(self.written_in.clone());
                        for f in &imp.items {
                            if let ImplItem::Fn(f) = f {
                                for (id, d) in &self.defs {
                                    if let Def::Fn(s, _, Some(_)) = d {
                                        if std::ptr::eq(*s, &f.sig) && id.module != m.path {
                                            out.insert(id.clone(), m.path.clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                *c.borrow_mut() = Some(out);
            }
            c.borrow().clone().unwrap()
        })
    }

    fn signature(&self, id: &Id, s: &syn::Signature, owner: Option<&Id>) -> R<Sig> {
        let module = self.home(id);
        let mut generics: BTreeMap<String, Ty> = BTreeMap::new();
        let mut vars = Vec::new();
        for p in s.generics.type_params() {
            let t = self.bounds(&module, owner, p.bounds.iter(), &generics).or_else(|e| {
                let w = s.generics.where_clause.as_ref().ok_or(e.clone())?;
                for q in &w.predicates {
                    if let syn::WherePredicate::Type(t) = q {
                        if matches!(&t.bounded_ty, Type::Path(x) if x.path.is_ident(&p.ident)) {
                            return self.bounds(&module, owner, t.bounds.iter(), &generics);
                        }
                    }
                }
                Err(e)
            });
            let plain = |b: &syn::TypeParamBound| match b {
                syn::TypeParamBound::Trait(t) => {
                    matches!(t.path.segments.last().unwrap().ident.to_string().as_str(), "Clone" | "Copy" | "Send" | "Sync" | "Sized" | "Default" | "Debug")
                }
                _ => true,
            };
            let name = p.ident.to_string();
            let bounded = s.generics.where_clause.as_ref().is_some_and(|w| {
                w.predicates.iter().any(|q| matches!(q, syn::WherePredicate::Type(t) if matches!(&t.bounded_ty, Type::Path(x) if x.path.is_ident(&p.ident)) && !t.bounds.iter().all(plain)))
            });
            if t.is_err() && !bounded && p.bounds.iter().all(plain) {
                vars.push(name.clone());
                generics.insert(name.clone(), Ty::Var(name));
                continue;
            }
            let t = t.map_err(|_| format!("generic {}", p.ident))?;
            if let Ty::Fun(_, r) = &t {
                if **r == Ty::Var("Output".into()) {
                    vars.push("Output".into());
                }
            }
            generics.insert(name, t);
        }
        let lanes = generics.values().any(|t| Some(t) == packet("Vector").as_ref()) || self.written_in.contains_key(id);
        let near = id.module.first().is_some_and(|m| m == "outside" || m == "simd");
        let consts: Vec<String> =
            if lanes || !near { vec![] } else { s.generics.const_params().map(|p| p.ident.to_string()).collect() };
        let ty = |t: &Type| -> R<Ty> { self.ty_with(&module, owner, t, &generics) };
        let mut args = Vec::new();
        let mut names = Vec::new();
        let mut muts = Vec::new();
        for (k, a) in s.inputs.iter().enumerate() {
            match a {
                FnArg::Receiver(r) => {
                    let picks = self.lends(id);
                    if r.mutability.is_some() && r.reference.is_some() && !picks {
                        muts.push(k);
                    }
                    args.push(owner.cloned().map(Ty::Named).ok_or("self")?);
                    names.push(None);
                }
                FnArg::Typed(t) => {
                    // What a callback changes on its side is not in the model.
                    let called = |t: &Type| matches!(t, Type::TraitObject(o) if o.bounds.iter().any(|b| matches!(b, syn::TypeParamBound::Trait(t) if t.path.segments.last().is_some_and(|s| s.ident == "FnMut"))));
                    let lent = |t: &Type| matches!(t, Type::Reference(r) if r.mutability.is_some() && !called(&r.elem));
                    if lent(&t.ty) || matches!(&*t.ty, Type::Array(a) if lent(&a.elem)) {
                        muts.push(k);
                    }
                    args.push(ty(&t.ty)?);
                    names.push(Some((*t.pat).clone()));
                }
            }
        }
        let raw_ret = match &s.output {
            syn::ReturnType::Default => Ty::Unit,
            syn::ReturnType::Type(_, t) => ty(t)?,
        };
        let with = |value: &Ty| {
            let mut all: Vec<Ty> = if *value == Ty::Unit { vec![] } else { vec![value.clone()] };
            all.extend(muts.iter().map(|k| args[*k].clone()));
            if all.len() == 1 {
                all.remove(0)
            } else {
                Ty::Tuple(all)
            }
        };
        let keeps = id.module.first().is_some_and(|m| m == "bin" || m == "projinfo") && !muts.is_empty() && matches!(raw_ret, Ty::Res(..));
        let ret = match &raw_ret {
            _ if muts.is_empty() => raw_ret.clone(),
            Ty::Res(t, e) if keeps => {
                let error = std::iter::once((**e).clone()).chain(muts.iter().map(|k| args[*k].clone())).collect();
                Ty::Res(Box::new(with(t)), Box::new(Ty::Tuple(error)))
            }
            Ty::Res(t, e) => Ty::Res(Box::new(with(t)), e.clone()),
            t => with(t),
        };
        Ok(Sig { vars, generics, consts, args, names, muts, keeps, raw_ret, ret })
    }

    pub fn method(&self, owner: &Id, name: &str) -> Option<Id> {
        let id = Id { module: owner.module.clone(), name: format!("{}::{name}", owner.name) };
        self.defs.contains_key(&id).then_some(id)
    }

    pub fn trait_method(&self, owner: &Id, tr: &str, name: &str) -> Option<Id> {
        let id = Id { module: owner.module.clone(), name: format!("{}::{tr}_{name}", owner.name) };
        self.defs.contains_key(&id).then_some(id)
    }

    pub fn conversion(&self, to: &Id, from: &Ty) -> Option<Id> {
        self.conversions.get(&(to.clone(), type_key(from))).cloned()
    }

    pub fn field_ty(&self, id: &Id, field: &str) -> R<Ty> {
        if self.is_trait(id) {
            let sig = self.callee(id, field).ok_or(format!("field {}.{field}", id.name))??;
            return Ok(if sig.args.len() == 1 { sig.ret } else { Ty::Fun(sig.args[1..].to_vec(), Box::new(sig.ret)) });
        }
        let Some(Def::Struct(s)) = self.defs.get(id) else {
            return Err(format!("field {}.{field}", id.name));
        };
        for (k, f) in s.fields.iter().enumerate() {
            let n = f.ident.as_ref().map_or(format!("f{k}"), ToString::to_string);
            if n == field {
                return self.ty(&id.module, Some(id), &f.ty);
            }
        }
        Err(format!("field {}.{field}", id.name))
    }

    /// The variants of an enum whose variants all hold nothing.
    pub fn unit_variants(&self, id: &Id) -> Option<Vec<String>> {
        let Some(Def::Enum(e)) = self.defs.get(&self.alias(id)) else { return None };
        e.variants.iter().map(|v| matches!(v.fields, syn::Fields::Unit).then(|| v.ident.to_string())).collect()
    }

    pub fn variant(&self, id: &Id, name: &str) -> R<Option<Vec<Ty>>> {
        let Some(Def::Enum(e)) = self.defs.get(id) else { return Err(format!("variant {}::{name}", id.name)) };
        let v = e.variants.iter().find(|v| v.ident == name).ok_or(format!("variant {}::{name}", id.name))?;
        match &v.fields {
            Fields::Unit => Ok(None),
            f => Ok(Some(f.iter().map(|f| self.ty(&id.module, Some(id), &f.ty)).collect::<R<_>>()?)),
        }
    }

    pub fn variant_fields(&self, id: &Id, name: &str) -> R<Vec<(String, Ty)>> {
        let Some(Def::Enum(e)) = self.defs.get(id) else { return Err("variant".into()) };
        let v = e.variants.iter().find(|v| v.ident == name).ok_or("variant")?;
        v.fields
            .iter()
            .enumerate()
            .map(|(k, f)| {
                let n = f.ident.as_ref().map_or(format!("f{k}"), ToString::to_string);
                Ok((n, self.ty(&id.module, Some(id), &f.ty)?))
            })
            .collect()
    }

    /// A function inside: neither printed nor compared.
    pub fn has_fun(&self, t: &Ty) -> bool {
        self.fun_in(t, &mut BTreeSet::new())
    }

    fn fun_in(&self, t: &Ty, seen: &mut BTreeSet<Id>) -> bool {
        match t {
            Ty::Fun(..) => true,
            Ty::Tuple(v) => v.iter().any(|t| self.fun_in(t, seen)),
            Ty::Arr(t) | Ty::Opt(t) => self.fun_in(t, seen),
            Ty::Res(a, b) => self.fun_in(a, seen) || self.fun_in(b, seen),
            Ty::Named(id) if !seen.insert(id.clone()) => false,
            Ty::Named(id) => match self.defs.get(id) {
                Some(Def::Trait(_)) => true,
                Some(Def::Struct(s)) => {
                    s.fields.iter().any(|f| self.ty(&id.module, Some(id), &f.ty).is_ok_and(|t| self.fun_in(&t, seen)))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// `Repr` and `DecidableEq` can be derived: no float, function or recursive type inside.
    pub fn printable(&self, t: &Ty) -> bool {
        match t {
            Ty::Named(id) => {
                if !self.has_eq(t) {
                    return false;
                }
                let fields: Vec<&Type> = match self.defs.get(id) {
                    Some(Def::Struct(s)) => s.fields.iter().map(|f| &f.ty).collect(),
                    Some(Def::Enum(e)) => e.variants.iter().flat_map(|v| v.fields.iter()).map(|f| &f.ty).collect(),
                    _ => return false,
                };
                fields.iter().all(|f| self.ty(&id.module, Some(id), f).is_ok_and(|t| self.printable(&t)))
            }
            Ty::Tuple(v) => v.iter().all(|t| self.printable(t)),
            Ty::Arr(t) | Ty::Opt(t) | Ty::Set(t, _) => self.printable(t),
            Ty::Map(a, b, _) => self.printable(a) && self.printable(b),
            t => self.has_eq(t),
        }
    }

    /// Whether a type holds itself.
    pub fn recursive(&self, id: &Id) -> bool {
        let mut seen = BTreeSet::new();
        self.holds(id, id, &mut seen)
    }

    fn holds_recursive(&self, id: &Id, seen: &mut BTreeSet<Id>) -> bool {
        self.parts(id).iter().any(|p| seen.insert(p.clone()) && (self.recursive(p) || self.holds_recursive(p, seen)))
    }

    fn holds(&self, from: &Id, what: &Id, seen: &mut BTreeSet<Id>) -> bool {
        self.parts(from).iter().any(|n| n == what || (seen.insert(n.clone()) && self.holds(n, what, seen)))
    }

    /// The named types right inside a type.
    fn parts(&self, from: &Id) -> Vec<Id> {
        let tys: Vec<Ty> = match self.defs.get(from) {
            Some(Def::Struct(s)) => s.fields.iter().filter_map(|f| self.ty(&from.module, Some(from), &f.ty).ok()).collect(),
            Some(Def::Enum(e)) => {
                e.variants.iter().flat_map(|v| v.fields.iter()).filter_map(|f| self.ty(&from.module, Some(from), &f.ty).ok()).collect()
            }
            _ => vec![],
        };
        fn names(t: &Ty, out: &mut Vec<Id>) {
            match t {
                Ty::Named(i) => out.push(i.clone()),
                Ty::Tuple(v) => v.iter().for_each(|t| names(t, out)),
                Ty::Arr(t) | Ty::Opt(t) | Ty::Set(t, _) => names(t, out),
                Ty::Res(a, b) | Ty::Map(a, b, _) => {
                    names(a, out);
                    names(b, out);
                }
                _ => {}
            }
        }
        let mut out = Vec::new();
        tys.iter().for_each(|t| names(t, &mut out));
        out
    }

    pub fn tuple_struct(&self, id: &Id) -> R<Option<Vec<Ty>>> {
        match self.defs.get(id) {
            Some(Def::Struct(s)) if matches!(s.fields, Fields::Unnamed(_)) => {
                Ok(Some(s.fields.iter().map(|f| self.ty(&id.module, Some(id), &f.ty)).collect::<R<_>>()?))
            }
            _ => Ok(None),
        }
    }
}
