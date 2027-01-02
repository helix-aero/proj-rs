//! The `macro_rules!` of the crate that write items: one rule, a list of fragments or one repetition of them.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::BTreeMap;
use syn::{ImplItem, Item};

/// Without `#[...]` and `$(#[...])*`.
fn bare(t: TokenStream) -> Vec<TokenTree> {
    let v: Vec<TokenTree> = t.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut i = 0;
    let punct = |t: Option<&TokenTree>, c: char| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c);
    while i < v.len() {
        if punct(v.get(i), '#') && matches!(v.get(i + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Bracket) {
            i += 2;
            continue;
        }
        if punct(v.get(i), '$') {
            if let Some(TokenTree::Group(g)) = v.get(i + 1) {
                if bare(g.stream()).is_empty() {
                    i += 3;
                    continue;
                }
            }
        }
        out.push(match &v[i] {
            TokenTree::Group(g) => {
                TokenTree::Group(proc_macro2::Group::new(g.delimiter(), bare(g.stream()).into_iter().collect()))
            }
            t => t.clone(),
        });
        i += 1;
    }
    out
}

fn split(v: Vec<TokenTree>) -> Vec<TokenStream> {
    let mut out: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for t in v {
        if matches!(&t, TokenTree::Punct(p) if p.as_char() == ',') {
            out.push(Vec::new());
        } else {
            out.last_mut().expect("a list").push(t);
        }
    }
    out.into_iter().filter(|v| !v.is_empty()).map(|v| v.into_iter().collect()).collect()
}

fn vars(v: &[TokenTree]) -> Vec<String> {
    v.windows(2)
        .filter_map(|w| match w {
            [TokenTree::Punct(p), TokenTree::Ident(i)] if p.as_char() == '$' => Some(i.to_string()),
            _ => None,
        })
        .collect()
}

fn put(v: &[TokenTree], m: &BTreeMap<String, TokenStream>) -> TokenStream {
    let mut out = TokenStream::new();
    let mut i = 0;
    while i < v.len() {
        if let (TokenTree::Punct(p), Some(TokenTree::Ident(n))) = (&v[i], v.get(i + 1)) {
            if let (true, Some(t)) = (p.as_char() == '$', m.get(&n.to_string())) {
                out.extend(t.clone());
                i += 2;
                continue;
            }
        }
        out.extend([match &v[i] {
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                TokenTree::Group(proc_macro2::Group::new(g.delimiter(), put(&inner, m)))
            }
            t => t.clone(),
        }]);
        i += 1;
    }
    out
}

fn expand(rule: &TokenStream, call: &TokenStream) -> Option<TokenStream> {
    let rule = bare(rule.clone());
    let groups: Vec<&proc_macro2::Group> = rule.iter().filter_map(|t| if let TokenTree::Group(g) = t { Some(g) } else { None }).collect();
    let [from, to, ..] = groups.as_slice() else { return None };
    let from: Vec<TokenTree> = from.stream().into_iter().collect();
    let to: Vec<TokenTree> = to.stream().into_iter().collect();
    let args = split(bare(call.clone()));
    if let (Some(TokenTree::Punct(p)), Some(TokenTree::Group(g))) = (from.first(), from.get(1)) {
        if p.as_char() == '$' {
            let one = vars(&g.stream().into_iter().collect::<Vec<_>>());
            let ([name], Some(TokenTree::Group(body))) = (one.as_slice(), to.get(1)) else { return None };
            let body: Vec<TokenTree> = body.stream().into_iter().collect();
            return Some(args.into_iter().map(|a| put(&body, &[(name.clone(), a)].into())).collect());
        }
    }
    Some(put(&to, &vars(&from).into_iter().zip(args).collect()))
}

/// Replaces the calls of the macros of a file by what they write.
pub fn items(all: Vec<Item>) -> Vec<Item> {
    let rules: BTreeMap<String, TokenStream> = all
        .iter()
        .filter_map(|i| match i {
            Item::Macro(m) if m.mac.path.is_ident("macro_rules") => Some((m.ident.as_ref()?.to_string(), m.mac.tokens.clone())),
            _ => None,
        })
        .collect();
    let mut out = Vec::new();
    for i in all {
        match i {
            Item::Macro(m) => {
                let text = m.mac.path.get_ident().and_then(|n| rules.get(&n.to_string())).and_then(|r| expand(r, &m.mac.tokens));
                match text.and_then(|t| syn::parse2::<syn::File>(t).ok()) {
                    Some(f) => out.extend(f.items),
                    None => out.push(Item::Macro(m)),
                }
            }
            Item::Impl(mut imp) => {
                let mut kept = Vec::new();
                for i in imp.items {
                    let ImplItem::Macro(m) = &i else {
                        kept.push(i);
                        continue;
                    };
                    let text = m.mac.path.get_ident().and_then(|n| rules.get(&n.to_string())).and_then(|r| expand(r, &m.mac.tokens));
                    if let Some(imp) = text.and_then(|t| syn::parse2::<syn::ItemImpl>(quote::quote!(impl X { #t })).ok()) {
                        kept.extend(imp.items);
                    }
                }
                imp.items = kept;
                out.push(Item::Impl(imp));
            }
            i => out.push(i),
        }
    }
    out
}
