//! Items to Lean files: what fails is left out with everything that uses it, the rest is ordered.

use crate::expr::{Monad, Tr, R};
use crate::ty::{ident, lean_mod, Id, Ty};
use crate::world::{Def, World};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use syn::{Expr, Pat};

struct Done {
    text: String,
    deps: BTreeSet<Id>,
    notes: BTreeSet<String>,
}

/// Whether `?` is used outside the closures of a body.
fn has_try(b: &syn::Block) -> bool {
    struct V(bool);
    impl<'a> syn::visit::Visit<'a> for V {
        fn visit_expr_try(&mut self, _: &'a syn::ExprTry) {
            self.0 = true;
        }
        fn visit_expr_closure(&mut self, _: &'a syn::ExprClosure) {}
    }
    let mut v = V(false);
    syn::visit::Visit::visit_block(&mut v, b);
    v.0
}

/// Bodies the translation writes in a way Lean refuses: their type stands, not what they compute.
const OPAQUE: &[(&str, &str)] = &[
];

/// Code whose work is not a value: why the ledger gives it no translation when the extractor finds none.
fn beyond(id: &Id) -> Option<&'static str> {
    let at = |k: usize| id.module.get(k).map(String::as_str);
    match (at(0), at(1)) {
        (Some("gpu"), _) => Some("runs on the GPU"),
        _ if id.name.ends_with("lower_gpu") || id.name.ends_with("gpu_kernel") || id.name.ends_with("gpu_program") => {
            Some("a step of the GPU path, of a method that the record of the model has not")
        }
        (Some("bin"), Some("gpu_bench_main")) => Some("measures the GPU"),
        (Some("bin"), Some("bench_main")) => Some("measures time"),
        (Some("bin"), Some("serve")) if id.name == "handle" => Some("a socket"),
        (Some("network_http"), _) if matches!(id.name.as_str(), "connect" | "open_tunnel") => Some("a socket"),
        _ => None,
    }
}

fn translate(w: &World, id: &Id) -> R<Done> {
    if let Some((_, why)) = OPAQUE.iter().find(|(n, _)| *n == show(id)) {
        return Err((*why).to_owned());
    }
    let short = w.name(&id.module, id);
    match &w.defs[id] {
        Def::Const(t, e) => {
            let owner = id.name.split_once("::").map(|(o, _)| Id { module: id.module.clone(), name: o.into() });
            let mut tr = Tr::new(w, &id.module, owner, Ty::Unit, Monad::Id);
            let t = tr.ty(t)?;
            let lt = tr.lean_ty(&t)?;
            tr.lift_off();
            let (v, _) = tr.ex(e, Some(&t))?;
            Ok(Done {
                text: format!("def {short} {{α : Type}} [Num α] : {lt} :=\n  {}", crate::expr::strip(&v)),
                deps: tr.deps,
                notes: tr.notes,
            })
        }
        Def::Struct(s) => {
            let mut deps = BTreeSet::new();
            let alpha = w.has_alpha(id);
            let mut out = format!("structure {short}{} where\n", if alpha { " (α : Type)" } else { "" });
            for (k, f) in s.fields.iter().enumerate() {
                let n = f.ident.as_ref().map_or(format!("f{k}"), |i| ident(&i.to_string()));
                let t = w.ty(&id.module, Some(id), &f.ty)?;
                out.push_str(&format!("  {n} : {}\n", w.lean_ty(&id.module, &t, &mut deps)?));
            }
            if w.recursive(id) {
                out.pop();
                return Ok(Done { text: out, deps, notes: BTreeSet::new() });
            }
            out.push_str("deriving Inhabited");
            if w.printable(&Ty::Named(id.clone())) {
                out.push_str(", Repr, DecidableEq");
            }
            Ok(Done { text: out, deps, notes: BTreeSet::new() })
        }
        Def::Enum(e) => {
            if e.generics.type_params().next().is_some() {
                return Err("generic enum".into());
            }
            let mut deps = BTreeSet::new();
            let alpha = w.has_alpha(id);
            let mut out = format!("inductive {short}{} where\n", if alpha { " (α : Type)" } else { "" });
            for v in &e.variants {
                out.push_str(&format!("  | {}", ident(&v.ident.to_string())));
                for (k, f) in v.fields.iter().enumerate() {
                    let n = f.ident.as_ref().map_or(format!("f{k}"), |i| ident(&i.to_string()));
                    let t = w.ty(&id.module, Some(id), &f.ty)?;
                    let lt = w.lean_ty(&id.module, &t, &mut deps)?;
                    out.push_str(&format!(" ({n} : {lt})"));
                }
                out.push('\n');
            }
            if w.recursive(id) {
                out.pop();
                return Ok(Done { text: out, deps, notes: BTreeSet::new() });
            }
            // Lean takes the first constructor for the default.
            match crate::world::default_variant(e).filter(|k| *k > 0) {
                Some(k) => {
                    let v = ident(&e.variants[k].ident.to_string());
                    out.push_str(&format!("deriving Repr, DecidableEq\ninstance : Inhabited {short} := ⟨.{v}⟩"));
                }
                None if w.printable(&Ty::Named(id.clone())) => out.push_str("deriving Inhabited, Repr, DecidableEq"),
                None => out.push_str("deriving Inhabited"),
            }
            if e.variants.iter().all(|v| v.fields.is_empty()) {
                out.push_str(&format!("\ndef {short}.toIdx : {short} → Int\n"));
                let mut next = 0i64;
                for v in &e.variants {
                    if let Some((_, Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }))) = &v.discriminant {
                        next = i.base10_parse().unwrap_or(next);
                    }
                    out.push_str(&format!("  | .{} => {next}\n", ident(&v.ident.to_string())));
                    next += 1;
                }
                out.pop();
            }
            Ok(Done { text: out, deps, notes: BTreeSet::new() })
        }
        Def::Beq(owner) => {
            let mut tr = Tr::new(w, &id.module, Some(owner.clone()), Ty::Bool, Monad::Id);
            let lt = tr.lean_ty(&Ty::Named(owner.clone()))?;
            let head = format!("def {short} {{α : Type}} [Num α] (a b : {lt}) : Bool :=");
            let body = match &w.defs[owner] {
                Def::Struct(s) => {
                    let mut out = Vec::new();
                    for (k, f) in s.fields.iter().enumerate() {
                        let n = f.ident.as_ref().map_or(format!("f{k}"), |i| ident(&i.to_string()));
                        let t = tr.ty(&f.ty)?;
                        out.push(tr.eq_text(&format!("a.{n}"), &format!("b.{n}"), &t)?);
                    }
                    if out.is_empty() { "true".to_owned() } else { out.join(" && ") }
                }
                Def::Enum(e) => {
                    let mut out = vec!["match a, b with".to_owned()];
                    for v in &e.variants {
                        let n = ident(&v.ident.to_string());
                        let mut parts = Vec::new();
                        let xs: Vec<String> = (0..v.fields.len()).map(|k| format!("x{k}")).collect();
                        let ys: Vec<String> = (0..v.fields.len()).map(|k| format!("y{k}")).collect();
                        for (k, f) in v.fields.iter().enumerate() {
                            let t = tr.ty(&f.ty)?;
                            parts.push(tr.eq_text(&xs[k], &ys[k], &t)?);
                        }
                        let body = if parts.is_empty() { "true".to_owned() } else { parts.join(" && ") };
                        out.push(format!("  | .{n} {}, .{n} {} => {body}", xs.join(" "), ys.join(" ")));
                    }
                    if e.variants.len() > 1 {
                        out.push("  | _, _ => false".to_owned());
                    }
                    out.join("\n")
                }
                _ => unreachable!(),
            };
            Ok(Done { text: format!("{head}\n  {body}"), deps: tr.deps, notes: tr.notes })
        }
        Def::Trait(_) => {
            let mut deps = BTreeSet::new();
            let mut out = format!("structure {short} (α : Type) where\n");
            for m in w.trait_methods(id) {
                let n = m.ident.to_string();
                let t = w.field_ty(id, &n)?;
                out.push_str(&format!("  {} : {}\n", ident(&n), w.lean_ty(&id.module, &t, &mut deps)?));
            }
            out.push_str("deriving Inhabited");
            Ok(Done { text: out, deps, notes: BTreeSet::new() })
        }
        Def::ToTrait(owner, tr) => {
            let mut deps = BTreeSet::new();
            let mut notes = BTreeSet::new();
            let t = w.lean_ty(&id.module, &Ty::Named(owner.clone()), &mut deps)?;
            let lt = w.lean_ty(&id.module, &Ty::Named(tr.clone()), &mut deps)?;
            let mut written = w.traits[&(owner.clone(), tr.name.clone())].clone();
            let above = w.record_above(tr);
            written.extend(above.iter().filter_map(|a| w.traits.get(&(owner.clone(), a.name.clone()))).flatten().cloned());
            let (mut own, mut rest) = (Vec::new(), Vec::new());
            for m in w.trait_methods(tr) {
                let m = m.ident.to_string();
                // Their contract is the default loop, whatever the vector path does.
                let vector = tr.name == "Step" && m.ends_with("_batch");
                if vector && written.contains(&m) {
                    notes.insert("vector path: the default loop".to_owned());
                }
                if written.contains(&m) && !vector {
                    let mid = w.trait_method(owner, &tr.name, &m).or_else(|| w.method(owner, &m)).ok_or("trait method")?;
                    let f = format!("{} (α := α) self", w.name(&id.module, &mid));
                    // `type Node = X` where the record of the trait asks for the record of `Node`.
                    let (have, want) = (w.sig(&mid).ok_or("trait method")??, w.callee(tr, &m).ok_or("trait method")??);
                    let f = match (&have.ret, &want.ret) {
                        (Ty::Opt(a), Ty::Opt(b)) => match (&**a, &**b) {
                            (Ty::Named(a), Ty::Named(b)) if a != b && w.is_trait(b) => {
                                let to = Id { module: a.module.clone(), name: format!("{}::to{}", a.name, b.name) };
                                let to_name = w.name(&id.module, &to);
                                deps.insert(to);
                                let xs: Vec<String> = (1..have.args.len()).map(|k| format!("x{k}")).collect();
                                format!("fun {} => ({f} {}).map ({to_name} (α := α))", xs.join(" "), xs.join(" "))
                            }
                            _ => f,
                        },
                        _ => f,
                    };
                    own.push(format!("{} := {f}", ident(&m)));
                    deps.insert(mid);
                } else {
                    let from = above.as_ref().filter(|a| w.method(a, &m).is_some()).unwrap_or(tr);
                    let mid = w.method(from, &m).ok_or(format!("{}::{m} not written", tr.name))?;
                    rest.push(format!("{} := {} (α := α) base", ident(&m), w.name(&id.module, &mid)));
                    deps.insert(mid);
                }
            }
            let mut out = format!("def {short} {{α : Type}} [Num α] (self : {t}) : {lt} :=\n");
            out.push_str(&format!("  let base : {lt} := {{ (default : {lt}) with {} }}\n", own.join(", ")));
            if rest.is_empty() {
                out.push_str("  base");
            } else {
                out.push_str(&format!("  {{ base with {} }}", rest.join(", ")));
            }
            Ok(Done { text: out, deps, notes })
        }
        Def::Fn(rust, body, owner) => {
            let sig = w.sig(id).unwrap()?;
            let home = w.home(id);
            let monad = match &sig.raw_ret {
                Ty::Res(..) => Monad::Except,
                Ty::Opt(_) if has_try(body) && sig.muts.is_empty() => Monad::Option,
                _ => Monad::Id,
            };
            let mut tr = Tr::new(w, &home, owner.clone(), sig.raw_ret.clone(), monad);
            tr.picks = w.lends(id);
            tr.type_vars = sig.vars.clone();
            tr.generics = sig.generics.clone();
            let mut params = String::new();
            let mut remut = Vec::new();
            for (k, (t, n)) in sig.args.iter().zip(&sig.names).enumerate() {
                let lt = tr.lean_ty(t)?;
                let is_mut = sig.muts.contains(&k);
                let name = match n {
                    None => {
                        if matches!(rust.receiver(), Some(r) if r.mutability.is_some() && r.reference.is_none()) {
                            remut.push("self".into());
                        }
                        tr.bind("self", t.clone());
                        "self".to_owned()
                    }
                    Some(Pat::Ident(i)) => {
                        let n = i.ident.to_string();
                        tr.bind(&n, t.clone());
                        if i.mutability.is_some() {
                            remut.push(ident(&n));
                        }
                        ident(&n)
                    }
                    Some(Pat::Wild(_)) => "_".into(),
                    Some(Pat::Slice(q)) => {
                        let v = format!("p'{k}");
                        tr.slots(q, &v, &t.elem())?;
                        v
                    }
                    Some(p) => {
                        let v = format!("p'{k}");
                        let (s, m) = tr.pat(p, t)?;
                        tr.line(format!("let {s} := {v}"));
                        remut.extend(m);
                        v
                    }
                };
                if is_mut {
                    remut.push(name.clone());
                    tr.back.push(name.clone());
                    tr.keeps = sig.keeps;
                }
                params.push_str(&format!(" ({name} : {lt})"));
            }
            for c in &sig.consts {
                tr.bind(c, crate::ty::INT);
                params.push_str(&format!(" ({} : Int)", ident(c)));
            }
            if sig.consts.is_empty() {
                tr.width = width(rust, &sig, id);
            }
            let ret = tr.lean_ty(&sig.ret)?;
            if let Some(text) = w.said.get(id) {
                tr.notes.insert(text.clone());
            }
            if w.is_replaced(id) {
                tr.notes.insert("stand-in".into());
            }
            if let Some(text) = w.externs.get(id) {
                let mut parts = text.split('@');
                let mut body = parts.next().unwrap_or_default().to_owned();
                while let (Some(n), Some(rest)) = (parts.next(), parts.next()) {
                    let n = tr.refer(&Id { module: id.module.clone(), name: n.into() });
                    body.push_str(&format!("({n} (α := α)){rest}"));
                }
                let head = format!("def {short} {{α : Type}} [Num α]{params} : {ret} :=");
                tr.notes.insert("the outside".into());
                return Ok(Done { text: format!("{head}\n  {body}"), deps: tr.deps, notes: tr.notes });
            }
            let vars: String = sig.vars.iter().map(|v| format!(" {{{v}' : Type}} [Inhabited {v}']")).collect();
            let head = format!("def {short} {{α : Type}} [Num α]{vars}{params} : {ret} :=");
            // A body that is one expression stays one.
            if remut.is_empty() && !sig.keeps && tr.lines.is_empty() && monad != Monad::Option {
                let mut one = tr.clone();
                one.lift_off();
                let e: Expr = Expr::Block(syn::ExprBlock { attrs: vec![], label: None, block: (*body).clone() });
                if let Ok((v, t)) = one.ex(&e, Some(&sig.ret)) {
                    let ok = match (&sig.ret, &t) {
                        (Ty::Named(a), Ty::Named(b)) => a == b,
                        (Ty::Res(_, a), Ty::Res(_, b)) => a == b || !b.known(),
                        _ => true,
                    };
                    if ok {
                        return Ok(Done {
                            text: format!("{head}\n  {}", crate::expr::strip(&v)),
                            deps: one.deps,
                            notes: one.notes,
                        });
                    }
                }
            }
            for m in &remut {
                tr.set_mutable(m);
                tr.line(format!("let mut {m} := {m}"));
            }
            tr.body(body)?;
            let open = if monad == Monad::Id { "Id.run do" } else { "do" };
            Ok(Done { text: format!("{head} {open}\n{}", tr.lines.join("\n")), deps: tr.deps, notes: tr.notes })
        }
    }
}

/// The `N` of a function on any `Vector<N>`: the name of the parameter and the place of its width.
fn width(rust: &syn::Signature, sig: &crate::world::Sig, id: &Id) -> Option<(String, String)> {
    let name = |k: usize| match &sig.names[k] {
        None => Some("self".to_owned()),
        Some(Pat::Ident(i)) => Some(ident(&i.ident.to_string())),
        _ => None,
    };
    let n = match rust.generics.const_params().next() {
        Some(c) => c.ident.to_string(),
        None if id.name.starts_with("Packet::") => "N".to_owned(),
        None => return None,
    };
    sig.args.iter().enumerate().find_map(|(k, t)| {
        let Ty::Named(i) = t else { return None };
        let at = name(k)?;
        match i.name.as_str() {
            "PacketToken" => Some((n.clone(), format!("{at}.width"))),
            "Packet" => Some((n.clone(), format!("(Int.ofNat {at}.lanes.size)"))),
            _ => None,
        }
    })
}

/// `Inhabited` for types that hold each other: each after the ones its value needs.
fn inhabited(w: &World, cycle: &[Id]) -> String {
    let mut have: BTreeSet<Id> = BTreeSet::new();
    let mut out = String::from("\n");
    // A field behind an array or an option starts empty.
    fn needs(t: &Ty, out: &mut Vec<Id>) {
        match t {
            Ty::Named(i) => out.push(i.clone()),
            Ty::Tuple(v) => v.iter().for_each(|t| needs(t, out)),
            _ => {}
        }
    }
    let ready = |tys: Vec<Ty>, have: &BTreeSet<Id>| {
        let mut n = Vec::new();
        tys.iter().for_each(|t| needs(t, &mut n));
        n.iter().all(|i| !cycle.contains(i) || have.contains(i))
    };
    while have.len() < cycle.len() {
        let before = have.len();
        for id in cycle {
            if have.contains(id) {
                continue;
            }
            let field = |f: &syn::Field| w.ty(&id.module, Some(id), &f.ty).unwrap_or(Ty::Unknown);
            let name = w.name(&id.module, id);
            let head = if w.has_alpha(id) {
                format!("instance {name}.instInhabited {{α : Type}} [Inhabited α] : Inhabited ({name} α)")
            } else {
                format!("instance {name}.instInhabited : Inhabited {name}")
            };
            let value = match &w.defs[id] {
                Def::Struct(s) if ready(s.fields.iter().map(field).collect(), &have) => {
                    Some(format!("⟨⟨{}⟩⟩", vec!["default"; s.fields.len()].join(", ")))
                }
                Def::Enum(e) => e
                    .variants
                    .iter()
                    .find(|v| ready(v.fields.iter().map(field).collect(), &have))
                    .map(|v| format!("⟨.{}{}⟩", ident(&v.ident.to_string()), " default".repeat(v.fields.len()))),
                _ => None,
            };
            if let Some(v) = value {
                out.push_str(&format!("{head} := {v}\n"));
                have.insert(id.clone());
            }
        }
        assert!(have.len() > before, "no value of {}", show(&cycle[0]));
    }
    out
}

/// `word` as a type, written `_root_.word`; not the variant `.word`, nor its declaration.
fn rooted(text: &str, word: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(k) = rest.find(word) {
        let before = rest[..k].chars().next_back().or(out.chars().next_back());
        let after = rest[k + word.len()..].chars().next();
        let boundary = |c: Option<char>| c.is_none_or(|c| !c.is_alphanumeric() && !matches!(c, '_' | '.' | '\'' | '"'));
        let declared = rest[..k].ends_with("  | ");
        out.push_str(&rest[..k]);
        if boundary(before) && after.is_none_or(|c| !c.is_alphanumeric() && !matches!(c, '_' | '\'' | '"')) && !declared {
            out.push_str("_root_.");
        }
        out.push_str(word);
        rest = &rest[k + word.len()..];
    }
    out.push_str(rest);
    out
}

/// Strongly connected components, dependencies first.
fn components<K: Ord + Clone>(nodes: &BTreeMap<K, BTreeSet<K>>) -> Vec<Vec<K>> {
    struct S<'a, K> {
        nodes: &'a BTreeMap<K, BTreeSet<K>>,
        index: BTreeMap<K, usize>,
        low: BTreeMap<K, usize>,
        stack: Vec<K>,
        on: BTreeSet<K>,
        out: Vec<Vec<K>>,
    }
    fn go<K: Ord + Clone>(s: &mut S<K>, v: &K) {
        let i = s.index.len();
        s.index.insert(v.clone(), i);
        s.low.insert(v.clone(), i);
        s.stack.push(v.clone());
        s.on.insert(v.clone());
        for w in &s.nodes[v] {
            if !s.nodes.contains_key(w) {
                continue;
            }
            if !s.index.contains_key(w) {
                go(s, w);
                let l = s.low[v].min(s.low[w]);
                s.low.insert(v.clone(), l);
            } else if s.on.contains(w) {
                let l = s.low[v].min(s.index[w]);
                s.low.insert(v.clone(), l);
            }
        }
        if s.low[v] == s.index[v] {
            let mut c = Vec::new();
            loop {
                let w = s.stack.pop().unwrap();
                s.on.remove(&w);
                let end = w == *v;
                c.push(w);
                if end {
                    break;
                }
            }
            c.sort();
            s.out.push(c);
        }
    }
    let mut s = S { nodes, index: BTreeMap::new(), low: BTreeMap::new(), stack: vec![], on: BTreeSet::new(), out: vec![] };
    for v in nodes.keys() {
        if !s.index.contains_key(v) {
            go(&mut s, v);
        }
    }
    s.out
}

pub fn emit(w: &World) -> BTreeMap<PathBuf, String> {
    let mut done: BTreeMap<Id, Done> = BTreeMap::new();
    let mut failed: BTreeMap<Id, String> = BTreeMap::new();
    // Inside `ParameterValue.f`, `String` is the variant of `ParameterValue`.
    let hidden = |id: &Id| -> Vec<&'static str> {
        let owner = Id { module: id.module.clone(), name: id.name.split("::").next().unwrap_or("").to_owned() };
        let Some(Def::Enum(e)) = w.defs.get(&owner) else { return vec![] };
        ["String", "Bool", "Array", "Int", "Option", "Unit", "Char"]
            .into_iter()
            .filter(|t| e.variants.iter().any(|v| v.ident == t))
            .collect()
    };
    for id in w.defs.keys() {
        if std::env::var_os("TRACE").is_some() { eprintln!("{}", show(id)); }
        if let Ok(only) = std::env::var("PROJ_FORMAL_ONLY") {
            if only.split(',').any(|o| show(id).contains(o)) {
                match translate(w, id) {
                    Ok(d) => println!("{}\n", d.text),
                    Err(e) => println!("{}: {e}\n", show(id)),
                }
            }
            continue;
        }
        match translate(w, id) {
            Ok(mut d) => {
                for t in hidden(id) {
                    d.text = rooted(&d.text, t);
                }
                done.insert(id.clone(), d);
            }
            Err(e) => {
                let e = match beyond(id) {
                    Some(why) => why.to_owned(),
                    None => {
                        if let Ok(d) = opaque(w, id, &e) {
                            done.insert(id.clone(), d);
                        }
                        e
                    }
                };
                failed.insert(id.clone(), e);
            }
        }
    }
    if std::env::var_os("PROJ_FORMAL_ONLY").is_some() {
        return BTreeMap::new();
    }
    if let Some(path) = std::env::var_os("PROJ_FORMAL_WHY") {
        let mut out = String::new();
        for (id, why) in &failed {
            out.push_str(&format!("{}\tfails\t{why}\n", show(id)));
        }
        for (id, d) in &done {
            let deps: Vec<String> = d.deps.iter().map(show).collect();
            out.push_str(&format!("{}\tuses\t{}\n", show(id), deps.join(" ")));
        }
        std::fs::write(path, out).expect("the reasons");
    }
    loop {
        let lost: Vec<(Id, String)> = done
            .iter()
            .filter_map(|(id, d)| {
                let bad = d.deps.iter().find(|x| !done.contains_key(*x))?;
                Some((id.clone(), beyond(id).map_or_else(|| format!("uses {}", show(bad)), str::to_owned)))
            })
            .collect();
        if lost.is_empty() {
            break;
        }
        for (id, why) in lost {
            done.remove(&id);
            // The signature may still stand when the body does not.
            if !failed.contains_key(&id) && beyond(&id).is_none() {
                if let Ok(d) = opaque(w, &id, &why) {
                    done.insert(id.clone(), d);
                }
            }
            failed.entry(id).or_insert(why);
        }
    }
    let graph: BTreeMap<Id, BTreeSet<Id>> = done.iter().map(|(k, d)| (k.clone(), d.deps.clone())).collect();
    let order = components(&graph);
    let rank: BTreeMap<Id, usize> = order.iter().enumerate().flat_map(|(i, c)| c.iter().map(move |x| (x.clone(), i))).collect();
    let mutual: BTreeMap<Id, usize> = order.iter().filter(|c| c.len() > 1).flat_map(|c| c.iter().map(|x| (x.clone(), c.len()))).collect();
    // Modules that use each other share a file.
    let mut mods: BTreeMap<Vec<String>, BTreeSet<Vec<String>>> = BTreeMap::new();
    for (id, d) in &done {
        let e = mods.entry(id.module.clone()).or_default();
        for x in &d.deps {
            if x.module != id.module {
                e.insert(x.module.clone());
            }
        }
    }
    // Modules that use each other are cut in stages: an item stands one stage after the last item of another
    // module it needs, so the files have an order.
    let groups = components(&mods);
    let mut looped: BTreeSet<&Vec<String>> = BTreeSet::new();
    for g in groups.iter().filter(|g| g.len() > 1) {
        looped.extend(g);
    }
    let mut place: BTreeMap<&Id, (Vec<String>, usize)> = BTreeMap::new();
    for cycle in &order {
        let home = cycle[0].module.clone();
        let mut stage = 0;
        for i in cycle {
            for d in &done[i].deps {
                if let Some((m, s)) = place.get(d) {
                    if looped.contains(m) {
                        stage = stage.max(if *m == home { *s } else { s + 1 });
                    }
                }
            }
        }
        for i in cycle {
            place.insert(done.get_key_value(i).expect("a translated item").0, (home.clone(), if looped.contains(&home) { stage } else { 0 }));
        }
    }
    let mut files: BTreeMap<(Vec<String>, usize), Vec<&Id>> = BTreeMap::new();
    for (i, p) in &place {
        files.entry(p.clone()).or_default().push(i);
    }
    let name = |(m, s): &(Vec<String>, usize)| if looped.contains(m) { format!("{}.s{s:02}", lean_mod(m)) } else { lean_mod(m) };
    let mut out = BTreeMap::new();
    let mut all = String::new();
    for (key, mut ids) in files.clone() {
        ids.sort_by_key(|i| (rank[*i], *i));
        let mut imports = BTreeSet::new();
        for i in &ids {
            for d in &done[*i].deps {
                if place[d] != key {
                    imports.insert(name(&place[d]));
                }
            }
        }
        let sources: BTreeSet<&str> = ids.iter().filter_map(|i| w.krate.modules.get(&i.module)).map(|m| m.file.as_str()).collect();
        let mut text = format!(
            "-- Written by formal/extract from {}. Do not edit.\nimport ProjModel.World\n",
            sources.iter().copied().collect::<Vec<_>>().join(", ")
        );
        for i in imports {
            text.push_str(&format!("import ProjModel.{i}\n"));
        }
        text.push_str("\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\nset_option match.ignoreUnusedAlts true\n\nnamespace ProjModel\n");
        if ids.iter().map(|i| done[*i].text.len()).sum::<usize>() > 100_000 {
            text = text.replacen("\nset_option maxRecDepth", "\nset_option maxHeartbeats 4000000\nset_option maxRecDepth", 1);
        }
        let mut open = 0usize;
        let mut tied: BTreeSet<&Id> = BTreeSet::new();
        for i in ids {
            if tied.contains(i) {
                continue;
            }
            let d = &done[i];
            let typed = |i: &Id| matches!(w.defs[i], Def::Struct(_) | Def::Enum(_));
            let cycle = &order[rank[i]];
            if (d.deps.contains(i) || cycle.len() > 1) && !typed(i) && !d.text.starts_with("opaque") {
                let members: Vec<&str> = cycle.iter().map(|m| done[m].text.as_str()).collect();
                text.push_str(&knot(&members));
                tied.extend(cycle);
                continue;
            }
            // Without this the compiler copies the whole model for each instance of `Num`.
            let body = match d.text.strip_prefix("def ") {
                Some(_) => format!("@[nospecialize] {}", d.text),
                None => d.text.clone(),
            };
            // A cycle is contiguous: its members share a rank.
            if let Some(n) = mutual.get(i) {
                if open == 0 {
                    text.push_str("\nmutual\n");
                    open = *n;
                }
            }
            text.push_str(&format!("\n{body}\n"));
            if open > 0 {
                open -= 1;
                if open == 0 {
                    text.push_str("\nend\n");
                    if typed(i) {
                        text.push_str(&inhabited(w, cycle));
                    }
                }
            } else if typed(i) && w.recursive(i) {
                text.push_str(&inhabited(w, cycle));
            }
        }
        text.push_str("\nend ProjModel\n");
        let full = name(&key);
        all.push_str(&format!("import ProjModel.{full}\n"));
        out.insert(PathBuf::from(format!("lean/ProjModel/{}.lean", full.replace('.', "/"))), text);
    }
    out.insert(PathBuf::from("lean/ProjModel/Gen.lean"), format!("-- Written by formal/extract. Do not edit.\n{all}"));
    out.insert(PathBuf::from("coverage.tsv"), ledger(w, &done, &failed));
    out
}

/// `def NAME {α : Type} [Num α]VARS PARAMS : RET := BODY`, cut in its parts.
struct Head<'a> {
    name: &'a str,
    vars: &'a str,
    params: &'a str,
    args: Vec<&'a str>,
    ret: &'a str,
    body: &'a str,
}

fn head(text: &str) -> Head<'_> {
    const ALPHA: &str = " {α : Type} [Num α]";
    let text = text.strip_prefix("def ").expect("a definition");
    let (name, rest) = text.split_once(ALPHA).expect("the number type");
    let (mut depth, mut start, mut vars) = (0usize, 0usize, 0usize);
    let mut args = Vec::new();
    let mut sign = 0;
    for (k, c) in rest.char_indices() {
        match c {
            '(' | '{' | '[' => {
                if depth == 0 {
                    start = k;
                }
                depth += 1;
            }
            ')' | '}' | ']' => {
                depth -= 1;
                if depth == 0 {
                    if rest[start..].starts_with('(') {
                        args.extend(rest[start + 1..k].split(':').next().unwrap_or("").split_whitespace());
                    } else {
                        vars = k + 1;
                    }
                }
            }
            ':' if depth == 0 => {
                sign = k;
                break;
            }
            _ => {}
        }
    }
    let (ret, body) = rest[sign + 1..].split_once(":=").expect("a body");
    Head { name, vars: &rest[..vars], params: rest[vars..sign].trim(), args, ret: ret.trim(), body }
}

/// Functions that call each other, without `partial`, so that a theorem can unfold them. Each body takes the
/// functions of the cycle as an argument, and the knot is tied `Rs.loopFuel` calls deep.
fn knot(members: &[&str]) -> String {
    let heads: Vec<Head> = members.iter().map(|t| head(t)).collect();
    let field = |name: &str| name.trim_start_matches("Gen.").replace('.', "_");
    let table = heads[0].name;
    let single = heads.len() == 1 && heads[0].vars.is_empty();
    let known = "@[nospecialize] def";
    let alpha = "{α : Type} [Num α]";
    let pi = |h: &Head| {
        let binders = [h.vars.trim(), h.params].iter().filter(|s| !s.is_empty()).copied().collect::<Vec<_>>().join(" ");
        if binders.is_empty() { h.ret.to_owned() } else { format!("∀ {binders}, {}", h.ret) }
    };
    let mut out = String::new();
    // The compiler takes 255 fields at most in one structure.
    const FIELDS: usize = 100;
    let parts = if heads.len() > FIELDS { heads.len().div_ceil(FIELDS) } else { 0 };
    let path = |k: usize| if parts == 0 { String::new() } else { format!("part{}.", k / FIELDS) };
    let given = if single {
        format!("(rec' : {})", pi(&heads[0]))
    } else {
        let mut table_of = |name: String, fields: Vec<String>| {
            out.push_str(&format!(
                "\nset_option genInjectivity false in\nset_option genSizeOf false in\nstructure {name} (α : Type) [Num α] where\n  {}\n",
                fields.join("\n  ")
            ));
        };
        let fields: Vec<String> = heads.iter().map(|h| format!("{} : {}", field(h.name), pi(h))).collect();
        if parts == 0 {
            table_of(format!("{table}.Cycle"), fields);
        } else {
            for (p, some) in fields.chunks(FIELDS).enumerate() {
                table_of(format!("{table}.Cycle{p}"), some.to_vec());
            }
            table_of(format!("{table}.Cycle"), (0..parts).map(|p| format!("part{p} : {table}.Cycle{p} α")).collect());
        }
        format!("(rec' : Unit → {table}.Cycle α)")
    };
    for h in &heads {
        let mut body = h.body.to_owned();
        for (k, o) in heads.iter().enumerate() {
            let to = if single { "rec'".to_owned() } else { format!("(rec' ()).{}{}", path(k), field(o.name)) };
            body = body.replace(&format!("{} (α := α)", o.name), &to);
        }
        out.push_str(&format!("\n{known} {}.once {alpha}{} {given} {} : {} :={body}\n", h.name, h.vars, h.params, h.ret));
    }
    if single {
        let h = &heads[0];
        let args = h.args.join(" ");
        out.push_str(&format!(
            "\n{known} {table}.deep {alpha} (n : Nat) : {} :=\n  match n with\n  | 0 => fun {args} => default\n  | n + 1 => fun {args} => {table}.once (α := α) ({table}.deep (α := α) n) {args}\n",
            pi(h)
        ));
    } else {
        out.push_str(&format!("\n{known} {table}.deep {alpha} (n : Nat) : Unit → {table}.Cycle α :=\n  match n with\n  | 0 => fun _ => {{\n"));
        for (k, h) in heads.iter().enumerate() {
            let args = h.args.join(" ");
            out.push_str(&format!("      {}{} := fun {args} => default\n", path(k), field(h.name)));
        }
        out.push_str("    }\n  | n + 1 => fun _ => {\n");
        for (k, h) in heads.iter().enumerate() {
            let args = h.args.join(" ");
            out.push_str(&format!("      {}{} := fun {args} => {}.once (α := α) ({table}.deep (α := α) n) {args}\n", path(k), field(h.name), h.name));
        }
        out.push_str("    }\n");
    }
    for h in &heads {
        out.push_str(&format!(
            "\n{known} {} {alpha}{} {} : {} :=\n  {}.once (α := α) ({table}.deep (α := α) Rs.loopFuel) {}\n",
            h.name,
            h.vars,
            h.params,
            h.ret,
            h.name,
            h.args.join(" ")
        ));
    }
    out
}

/// A function whose body is not translated: a constant of its type, about which nothing can be proved.
fn opaque(w: &World, id: &Id, why: &str) -> R<Done> {
    let Def::Fn(..) = w.defs[id] else { return Err("not a function".into()) };
    let sig = w.sig(id).ok_or("signature")??;
    let mut deps = BTreeSet::new();
    let mut params = String::new();
    for (k, t) in sig.args.iter().enumerate() {
        params.push_str(&format!(" (a{k} : {})", w.lean_ty(&id.module, t, &mut deps)?));
    }
    let ret = w.lean_ty(&id.module, &sig.ret, &mut deps)?;
    let vars: String = sig.vars.iter().map(|v| format!(" {{{v}' : Type}} [Inhabited {v}']")).collect();
    let name = w.name(&id.module, id);
    Ok(Done {
        // The oracle names each opaque function it runs into: what follows is worth nothing.
        text: format!(
            "@[noinline, nospecialize] def {name}.hit {{α : Type}} [Num α]{vars}{params} : {ret} :=\n  dbgTrace \"opaque {shown}\" fun _ => default\n@[implemented_by {name}.hit] opaque {name} {{α : Type}} [Num α]{vars}{params} : {ret}",
            shown = show(id)
        ),
        deps,
        notes: [format!("opaque: {why}")].into(),
    })
}

pub fn show(id: &Id) -> String {
    [id.module.join("::"), id.name.clone()].iter().filter(|s| !s.is_empty()).cloned().collect::<Vec<_>>().join("::")
}

fn ledger(w: &World, done: &BTreeMap<Id, Done>, failed: &BTreeMap<Id, String>) -> String {
    let mut out = String::from("file\titem\tkind\tlines\tstate\tnote\n");
    let mut listed: Vec<(String, (usize, usize), String)> = Vec::new();
    for (id, def) in &w.defs {
        let kind = match def {
            Def::Const(..) => "const",
            Def::Fn(..) if w.is_replaced(id) => "stand-in",
            Def::Fn(..) => "fn",
            Def::Struct(_) => "struct",
            Def::Enum(_) => "enum",
            Def::ToTrait(..) | Def::Beq(_) => continue,
            Def::Trait(_) => "trait",
        };
        if let (Def::Fn(..), Some(at)) = (def, w.lines.get(id)) {
            listed.push((w.krate.modules[&w.home(id)].file.clone(), *at, show(id)));
        }
        let lines = w.lines.get(id).map_or(0, |(a, b)| b + 1 - a);
        let file = &w.krate.modules[&w.home(id)].file;
        let (state, note) = match (done.get(id), failed.get(id)) {
            (Some(d), Some(_)) => ("opaque", d.notes.iter().cloned().collect::<Vec<_>>().join(",").replace(['\t', '\n'], " ")),
            (Some(d), None) => ("translated", d.notes.iter().cloned().collect::<Vec<_>>().join(",")),
            (None, Some(e)) => ("no", e.replace(['\t', '\n'], " ")),
            _ => unreachable!(),
        };
        out.push_str(&format!("{file}\t{}\t{kind}\t{lines}\t{state}\t{note}\n", show(id)));
    }
    // What the tables of the translation do not hold: another build, or a type of another crate.
    for f in &w.krate.written {
        let here = listed.iter().any(|(file, lines, _)| *file == f.file && lines.1 == f.lines.1 && lines.0 >= f.lines.0);
        if !here {
            let (a, b) = f.lines;
            let why = if f.file.ends_with("libproj_timer.rs") { "runs the C library" } else if f.file.starts_with("src/gpu/") { "runs on the GPU" } else if f.file.ends_with("bench.rs") || f.file.ends_with("bench_billion.rs") { "measures time" } else if f.name.contains("gpu") { "a step of the GPU path" } else { "not in the tables of the translation" };
            out.push_str(&format!("{}\t{}\tfn\t{}\tno\t{why}\n", f.file, f.item, b + 1 - a));
        }
    }
    for f in &w.krate.inlined {
        let (a, b) = f.lines;
        out.push_str(&format!("{}\t{}\tfn\t{}\ttranslated\twritten in the function that uses it\n", f.file, f.item, b + 1 - a));
    }
    out
}
