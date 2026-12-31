//! What a command reads and writes as parameters: a function of `src/bin` that prints takes the stream it prints on
//! and gives it back, and one that calls it does too. An exit code is a number.

use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{parse_quote, Expr, Item};

use crate::table::Crate;

type Name = (Vec<String>, String);

const STREAMS: [&str; 3] = ["out_stream", "err_stream", "in_stream"];

fn stream_of(e: &Expr) -> Option<usize> {
    let text = e.to_token_stream().to_string().replace(' ', "");
    let text = text.strip_prefix("std::").unwrap_or(&text);
    let text = text.strip_suffix(".lock()").unwrap_or(text);
    ["io::stdout()", "io::stderr()", "io::stdin()"].iter().position(|t| *t == text)
}

struct Args(syn::punctuated::Punctuated<Expr, syn::Token![,]>);
impl syn::parse::Parse for Args {
    fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
        Ok(Self(syn::punctuated::Punctuated::parse_terminated(i)?))
    }
}

/// The macros that print, as calls on the stream.
struct Plain {
    /// `writeln!` of the module adds to a text.
    text: bool,
}

impl Plain {
    fn line(args: &mut Vec<Expr>, end: &str) {
        if let Some(Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. })) = args.first_mut() {
            *s = syn::LitStr::new(&format!("{}{end}", s.value()), s.span());
        } else if args.is_empty() {
            args.push(parse_quote!(#end));
        }
    }

    fn printed(&self, m: &syn::Macro) -> Option<Expr> {
        let name = m.path.segments.last()?.ident.to_string();
        let mut args: Vec<Expr> = syn::parse2::<Args>(m.tokens.clone()).ok()?.0.into_iter().collect();
        let end = if name.ends_with("ln") { "\n" } else { "" };
        match name.as_str() {
            "println" | "print" | "eprintln" | "eprint" => {
                Self::line(&mut args, end);
                let to = syn::Ident::new(STREAMS[usize::from(name.starts_with('e'))], m.path.segments[0].ident.span());
                Some(parse_quote!(#to.print(&format!(#(#args),*))))
            }
            "writeln" | "write" => {
                let to = args.remove(0);
                Self::line(&mut args, end);
                if self.text {
                    return Some(parse_quote!(write!(#to, #(#args),*)));
                }
                Some(parse_quote!(#to.write_all(format!(#(#args),*).as_bytes())))
            }
            _ => None,
        }
    }
}

impl VisitMut for Plain {
    fn visit_stmt_mut(&mut self, s: &mut syn::Stmt) {
        if let syn::Stmt::Macro(m) = s {
            if let Some(e) = self.printed(&m.mac) {
                *s = syn::Stmt::Expr(e, Some(Default::default()));
            }
        }
        syn::visit_mut::visit_stmt_mut(self, s);
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Macro(m) = e {
            if let Some(new) = self.printed(&m.mac) {
                *e = new;
            }
        }
        if let Some(k) = stream_of(e) {
            let to = syn::Ident::new(STREAMS[k], proc_macro2::Span::call_site());
            *e = parse_quote!(#to);
            return;
        }
        if let Expr::Path(p) = e {
            if p.path.segments.len() >= 2 && p.to_token_stream().to_string().ends_with("ExitCode :: SUCCESS") {
                *e = parse_quote!(0);
                return;
            }
        }
        if let Expr::Call(c) = e {
            let of = c.func.to_token_stream().to_string().replace(' ', "");
            if matches!(of.as_str(), "ExitCode::from" | "BufReader::new" | "BufWriter::new") {
                let inner = c.args[0].clone();
                *e = parse_quote!((#inner));
            } else if of == "std::env::args" {
                *e = parse_quote!(proj_rs::outside::arguments().into_iter());
            }
        }
        syn::visit_mut::visit_expr_mut(self, e);
    }

    fn visit_type_mut(&mut self, t: &mut syn::Type) {
        if matches!(t, syn::Type::Path(p) if p.path.segments.last().is_some_and(|s| s.ident == "ExitCode")) {
            *t = parse_quote!(u8);
        }
        syn::visit_mut::visit_type_mut(self, t);
    }
}

/// `let mut stdout = io::stdout().lock();`: the name is the stream.
struct Renamed(BTreeMap<String, String>);
impl VisitMut for Renamed {
    fn visit_block_mut(&mut self, b: &mut syn::Block) {
        b.stmts.retain(|s| {
            let syn::Stmt::Local(l) = s else { return true };
            let (syn::Pat::Ident(p), Some(i)) = (&l.pat, &l.init) else { return true };
            let to = i.expr.to_token_stream().to_string();
            if STREAMS.contains(&to.as_str()) {
                self.0.insert(p.ident.to_string(), to);
                return false;
            }
            true
        });
        syn::visit_mut::visit_block_mut(self, b);
    }
    fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
        if let Some(to) = p.path.get_ident().and_then(|i| self.0.get(&i.to_string())) {
            let to = syn::Ident::new(to, proc_macro2::Span::call_site());
            *p = parse_quote!(#to);
        }
    }
}

/// The streams a body names, and the functions it calls.
struct Uses<'x> {
    krate: &'x Crate,
    module: &'x [String],
    streams: [bool; 3],
    calls: BTreeSet<Name>,
}

fn called(krate: &Crate, module: &[String], f: &Expr) -> Option<Name> {
    let Expr::Path(p) = f else { return None };
    let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
    if let [owner, name] = segs.as_slice() {
        if owner.starts_with(char::is_uppercase) {
            return Some((module.to_vec(), format!("{owner}::{name}")));
        }
    }
    krate.resolve(module, &segs)
}

impl<'x> Visit<'x> for Uses<'_> {
    fn visit_expr(&mut self, e: &'x Expr) {
        if let Expr::Path(p) = e {
            if let Some(k) = p.path.get_ident().and_then(|i| STREAMS.iter().position(|s| i == s)) {
                self.streams[k] = true;
            }
        }
        if let Expr::Call(c) = e {
            self.calls.extend(called(self.krate, self.module, &c.func));
        }
        syn::visit::visit_expr(self, e);
    }
    fn visit_macro(&mut self, m: &'x syn::Macro) {
        if let Ok(args) = syn::parse2::<Args>(m.tokens.clone()) {
            for a in &args.0 {
                Uses::visit_expr(self, &a.clone());
            }
        }
    }
}

/// The streams given to the functions that take them.
struct Given<'x> {
    krate: &'x Crate,
    module: &'x [String],
    takes: &'x BTreeMap<Name, [bool; 3]>,
}

impl VisitMut for Given<'_> {
    fn visit_expr_call_mut(&mut self, c: &mut syn::ExprCall) {
        syn::visit_mut::visit_expr_call_mut(self, c);
        let Some(takes) = called(self.krate, self.module, &c.func).and_then(|n| self.takes.get(&n)) else { return };
        for (k, _) in takes.iter().enumerate().filter(|(_, t)| **t) {
            let s = syn::Ident::new(STREAMS[k], proc_macro2::Span::call_site());
            c.args.push(parse_quote!(#s));
        }
    }
    fn visit_macro_mut(&mut self, m: &mut syn::Macro) {
        if let Ok(mut args) = syn::parse2::<Args>(m.tokens.clone()) {
            for a in &mut args.0 {
                self.visit_expr_mut(a);
            }
            m.tokens = args.0.to_token_stream();
        }
    }
}

fn functions<'i>(items: &'i mut [Item]) -> Vec<(String, &'i mut syn::Signature, &'i mut syn::Block)> {
    let mut out = Vec::new();
    for i in items {
        match i {
            Item::Fn(f) => out.push((f.sig.ident.to_string(), &mut f.sig, &mut *f.block)),
            Item::Impl(imp) if imp.trait_.is_none() => {
                let t = &imp.self_ty;
                let owner = quote::quote!(#t).to_string().split(' ').next().unwrap().to_owned();
                for i in &mut imp.items {
                    if let syn::ImplItem::Fn(f) = i {
                        out.push((format!("{owner}::{}", f.sig.ident), &mut f.sig, &mut f.block));
                    }
                }
            }
            _ => {}
        }
    }
    out
}

pub fn thread(krate: &mut Crate) {
    let bins: Vec<Vec<String>> = krate.modules.keys().filter(|m| m.first().is_some_and(|m| m == "bin")).cloned().collect();
    let mut takes: BTreeMap<Name, [bool; 3]> = BTreeMap::new();
    let mut calls: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
    for m in &bins {
        let mut items = krate.modules[m].items.clone();
        let mut plain = Plain { text: m.last().is_some_and(|m| m == "serve" || m == "gpu_bench_main") };
        for i in &mut items {
            plain.visit_item_mut(i);
        }
        for (name, _, body) in functions(&mut items) {
            Renamed(BTreeMap::new()).visit_block_mut(body);
            let mut u = Uses { krate, module: m, streams: [false; 3], calls: BTreeSet::new() };
            Visit::visit_block(&mut u, body);
            let id = (m.clone(), name);
            takes.insert(id.clone(), u.streams);
            calls.insert(id, u.calls);
        }
        krate.modules.get_mut(m).unwrap().items = items;
    }
    loop {
        let before = takes.clone();
        for (f, to) in &calls {
            for g in to {
                if let Some(t) = before.get(g) {
                    let mine = takes.get_mut(f).unwrap();
                    (0..3).for_each(|k| mine[k] |= t[k]);
                }
            }
        }
        if takes == before {
            break;
        }
    }
    for m in &bins {
        let mut items = krate.modules[m].items.clone();
        for (name, sig, body) in functions(&mut items) {
            Given { krate, module: m, takes: &takes }.visit_block_mut(body);
            let t = takes[&(m.clone(), name)];
            if t[0] {
                sig.inputs.push(parse_quote!(out_stream: &mut proj_rs::outside::Sink));
            }
            if t[1] {
                sig.inputs.push(parse_quote!(err_stream: &mut proj_rs::outside::Sink));
            }
            if t[2] {
                sig.inputs.push(parse_quote!(in_stream: &mut proj_rs::outside::File));
            }
        }
        krate.modules.get_mut(m).unwrap().items = items;
    }
}
