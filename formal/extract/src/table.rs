//! The module tree of the crate and the names its items use.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use syn::{Item, UseTree};

/// One Rust module: the items that are in every build, and its `use` lines.
pub struct Module {
    /// `projections::simple`; empty for the crate root.
    pub path: Vec<String>,
    pub file: String,
    pub items: Vec<Item>,
    pub uses: BTreeMap<String, Vec<String>>,
    pub globs: Vec<Vec<String>>,
}

pub struct Crate {
    pub modules: BTreeMap<Vec<String>, Module>,
    /// What stands in place of the functions of the crate that hold a lock or a flag, by path.
    pub replaced: BTreeMap<String, syn::ItemFn>,
}

/// The names of `model/outside.rs` that differ from the ones of the crates it stands for.
fn outside_name(path: &[String]) -> Option<String> {
    let root = path.first()?;
    if !matches!(root.as_str(), "std" | "rusqlite" | "tiff") {
        return None;
    }
    let last = path.last()?;
    Some(match (root.as_str(), last.as_str()) {
        ("rusqlite", "Error") => "SqlError".into(),
        ("std", "Error") if path.iter().any(|p| p == "io") => "IoError".into(),
        ("std", "Error") => return None,
        _ => last.clone(),
    })
}

/// The statics of a `thread_local!`: the model has one thread, and each keeps its first value.
fn thread_locals(m: &syn::ItemMacro) -> Vec<Item> {
    struct Statics(Vec<Item>);
    impl syn::parse::Parse for Statics {
        fn parse(i: syn::parse::ParseStream) -> syn::Result<Self> {
            let mut out = Vec::new();
            while !i.is_empty() {
                let attrs = i.call(syn::Attribute::parse_outer)?;
                let _: syn::Visibility = i.parse()?;
                i.parse::<syn::Token![static]>()?;
                let name: syn::Ident = i.parse()?;
                i.parse::<syn::Token![:]>()?;
                let t: syn::Type = i.parse()?;
                i.parse::<syn::Token![=]>()?;
                let e: syn::Expr = if i.peek(syn::Token![const]) {
                    i.parse::<syn::Token![const]>()?;
                    let b: syn::Block = i.parse()?;
                    match b.stmts.as_slice() {
                        [syn::Stmt::Expr(e, None)] => e.clone(),
                        _ => return Err(i.error("a const block")),
                    }
                } else {
                    i.parse()?
                };
                let _: Option<syn::Token![;]> = i.parse()?;
                if !excluded(&attrs) {
                    out.push(Item::Const(syn::parse_quote!(const #name: #t = #e;)));
                }
            }
            Ok(Self(out))
        }
    }
    syn::parse2::<Statics>(m.mac.tokens.clone()).map(|s| s.0).unwrap_or_default()
}

/// `#[cfg(...)]` of code the numbers do not go through: tests, GPU, vector lanes.
pub fn excluded(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg") && {
                let text = quote::quote!(#a).to_string();
                !text.contains("not (") && (text.contains("test") || text.contains("feature") || text.contains("simd_lanes"))
            })
    })
}

/// The changes of `model/patches.txt` to a file: the same program in the subset the translation reads. A
/// passage the source no longer has is an error, so a patch never outlives what it stands for.
fn patched(name: &str, mut text: String, base: &Path) -> String {
    let patches = std::fs::read_to_string(base.join("formal/extract/model/patches.txt")).unwrap_or_default();
    for file in patches.split("\n@ ").skip(1) {
        let (at, rest) = file.split_once('\n').expect("a patch names a file");
        if at != name {
            continue;
        }
        for one in rest.split("<<<\n").skip(1) {
            let (from, to) = one.split_once("===\n").expect("===");
            let to = to.split_once(">>>").expect(">>>").0;
            assert_eq!(text.matches(from).count(), 1, "patches.txt: {name} has not this passage once:\n{from}");
            text = text.replacen(from, to, 1);
        }
    }
    text
}

impl Crate {
    pub fn load(src: &Path, base: &Path) -> Self {
        let mut this = Self { modules: BTreeMap::new(), replaced: BTreeMap::new() };
        this.load_file(&src.join("lib.rs"), Vec::new(), src, base);
        let outside = base.join("formal/extract/model/outside.rs");
        this.load_file(&outside, vec!["outside".to_owned()], &outside, base);
        let stand_ins = this.modules.remove(["outside".to_owned(), "replaced".to_owned()].as_slice()).expect("the stand-ins");
        for i in stand_ins.items {
            let Item::Fn(mut f) = i else { panic!("a stand-in is a function") };
            let at = f.attrs.iter().position(|a| a.path().is_ident("replaces")).expect("#[replaces]");
            let a = f.attrs.remove(at);
            let syn::Meta::NameValue(nv) = &a.meta else { panic!("#[replaces = \"...\"]") };
            let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = &nv.value else { panic!("#[replaces]") };
            this.replaced.insert(s.value(), f);
        }
        this
    }

    fn load_file(&mut self, file: &Path, path: Vec<String>, dir: &Path, base: &Path) {
        let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        let name = file.strip_prefix(base).unwrap_or(file).display().to_string();
        let text = patched(&name, text, base);
        let parsed = syn::parse_file(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        self.add(parsed.items, path, dir, file, &name, base);
    }

    fn add(&mut self, items: Vec<Item>, path: Vec<String>, dir: &Path, file: &Path, name: &str, base: &Path) {
        let mut kept = Vec::new();
        let mut uses = BTreeMap::new();
        let mut globs = Vec::new();
        for item in crate::macros::items(items) {
            match item {
                Item::Mod(m) => {
                    if excluded(&m.attrs) {
                        continue;
                    }
                    let mut child = path.clone();
                    child.push(m.ident.to_string());
                    if let Some((_, inner)) = m.content {
                        self.add(inner, child, &dir.join(m.ident.to_string()), file, name, base);
                        continue;
                    }
                    let explicit = m.attrs.iter().find(|a| a.path().is_ident("path")).and_then(|a| match &a.meta {
                        syn::Meta::NameValue(nv) => match &nv.value {
                            syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => Some(s.value()),
                            _ => None,
                        },
                        _ => None,
                    });
                    let id = m.ident.to_string();
                    let (target, sub): (PathBuf, PathBuf) = match explicit {
                        Some(p) => {
                            let f = file.parent().unwrap().join(p);
                            let d = f.parent().unwrap().to_path_buf();
                            (f, d)
                        }
                        None if dir.join(format!("{id}.rs")).exists() => (dir.join(format!("{id}.rs")), dir.join(&id)),
                        None => (dir.join(&id).join("mod.rs"), dir.join(&id)),
                    };
                    self.load_file(&target, child, &sub, base);
                }
                Item::Use(u) => {
                    if !excluded(&u.attrs) {
                        flatten(&u.tree, &mut Vec::new(), &mut uses, &mut globs);
                    }
                }
                Item::Macro(m) if m.mac.path.is_ident("thread_local") => kept.extend(thread_locals(&m)),
                other => kept.push(other),
            }
        }
        // The items written inside a function, when no other of the module has their name.
        let mut inner = Vec::new();
        for i in &kept {
            struct V<'x>(&'x mut Vec<Item>);
            impl<'x> syn::visit::Visit<'x> for V<'x> {
                fn visit_block(&mut self, b: &'x syn::Block) {
                    for s in &b.stmts {
                        if let syn::Stmt::Item(i @ (Item::Fn(_) | Item::Struct(_) | Item::Enum(_) | Item::Impl(_))) = s {
                            self.0.push(i.clone());
                        }
                    }
                    syn::visit::visit_block(self, b);
                }
            }
            if !matches!(i, Item::Fn(f) if excluded(&f.attrs)) && !matches!(i, Item::Mod(_)) {
                let mut found = Vec::new();
                syn::visit::Visit::visit_item(&mut V(&mut found), i);
                inner.extend(found);
            }
        }
        let names: Vec<String> = kept.iter().chain(&inner).filter_map(item_name).collect();
        kept.extend(inner.into_iter().filter(|i| item_name(i).is_none_or(|n| names.iter().filter(|m| **m == n).count() == 1)));
        self.modules.insert(path.clone(), Module { path, file: name.to_owned(), items: kept, uses, globs });
    }

    /// The module and the item a path names, seen from `from`.
    pub fn resolve(&self, from: &[String], path: &[String]) -> Option<(Vec<String>, String)> {
        self.resolve_in(from, path, &mut BTreeSet::new())
    }

    fn outside(&self, path: &[String]) -> Option<(Vec<String>, String)> {
        let name = outside_name(path)?;
        let m = self.modules.get(["outside".to_owned()].as_slice())?;
        m.items.iter().any(|i| item_name(i).as_deref() == Some(&name)).then(|| (m.path.clone(), name))
    }

    fn resolve_in(
        &self,
        from: &[String],
        path: &[String],
        seen: &mut BTreeSet<(Vec<String>, Vec<String>)>,
    ) -> Option<(Vec<String>, String)> {
        if !seen.insert((from.to_vec(), path.to_vec())) {
            return None;
        }
        let (first, rest) = path.split_first()?;
        let absolute = match first.as_str() {
            "crate" => Some(rest.to_vec()),
            "self" => Some([from, rest].concat()),
            "super" => Some([&from[..from.len().checked_sub(1)?], rest].concat()),
            _ => None,
        };
        if let Some(abs) = absolute {
            let (name, parents) = abs.split_last()?;
            // The deepest module on the way, then what it calls the rest.
            for cut in (0..=parents.len()).rev() {
                if self.modules.contains_key(&parents[..cut]) {
                    let left = [&parents[cut..], std::slice::from_ref(name)].concat();
                    return self.resolve_in(&parents[..cut], &left, seen);
                }
            }
            return None;
        }
        if let Some(found) = self.outside(path) {
            return Some(found);
        }
        let module = self.modules.get(from)?;
        if rest.is_empty() && module.items.iter().any(|i| item_name(i).as_deref() == Some(first)) {
            return Some((from.to_vec(), first.clone()));
        }
        if let Some(target) = module.uses.get(first) {
            if target.first() != Some(first) || target.len() > 1 {
                let full = [target.as_slice(), rest].concat();
                if let Some(found) = self.resolve_in(from, &full, seen) {
                    return Some(found);
                }
            }
        }
        let child = [from, std::slice::from_ref(first)].concat();
        if !rest.is_empty() && self.modules.contains_key(&child) {
            return self.resolve_in(&child, rest, seen);
        }
        for glob in &module.globs {
            let full = [glob.as_slice(), path].concat();
            if let Some(found) = self.resolve_in(from, &full, seen) {
                return Some(found);
            }
        }
        None
    }
}

pub fn item_name(item: &Item) -> Option<String> {
    Some(match item {
        Item::Const(i) => i.ident.to_string(),
        Item::Static(i) => i.ident.to_string(),
        Item::Fn(i) => i.sig.ident.to_string(),
        Item::Struct(i) => i.ident.to_string(),
        Item::Enum(i) => i.ident.to_string(),
        Item::Type(i) => i.ident.to_string(),
        Item::Trait(i) => i.ident.to_string(),
        _ => return None,
    })
}

fn flatten(tree: &UseTree, prefix: &mut Vec<String>, uses: &mut BTreeMap<String, Vec<String>>, globs: &mut Vec<Vec<String>>) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            flatten(&p.tree, prefix, uses, globs);
            prefix.pop();
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            if name == "self" {
                if let Some(last) = prefix.last() {
                    uses.insert(last.clone(), prefix.clone());
                }
            } else {
                uses.insert(name.clone(), [prefix.as_slice(), &[name]].concat());
            }
        }
        UseTree::Rename(r) => {
            uses.insert(r.rename.to_string(), [prefix.as_slice(), &[r.ident.to_string()]].concat());
        }
        UseTree::Glob(_) => globs.push(prefix.clone()),
        UseTree::Group(g) => {
            for t in &g.items {
                flatten(t, prefix, uses, globs);
            }
        }
    }
}
