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

impl Crate {
    pub fn load(src: &Path, base: &Path) -> Self {
        let mut this = Self { modules: BTreeMap::new() };
        this.load_file(&src.join("lib.rs"), Vec::new(), src, base);
        this
    }

    fn load_file(&mut self, file: &Path, path: Vec<String>, dir: &Path, base: &Path) {
        let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        let parsed = syn::parse_file(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        let name = file.strip_prefix(base).unwrap_or(file).display().to_string();
        self.add(parsed.items, path, dir, file, &name, base);
    }

    fn add(&mut self, items: Vec<Item>, path: Vec<String>, dir: &Path, file: &Path, name: &str, base: &Path) {
        let mut kept = Vec::new();
        let mut uses = BTreeMap::new();
        let mut globs = Vec::new();
        for item in items {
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
                other => kept.push(other),
            }
        }
        self.modules.insert(path.clone(), Module { path, file: name.to_owned(), items: kept, uses, globs });
    }

    /// The module and the item a path names, seen from `from`.
    pub fn resolve(&self, from: &[String], path: &[String]) -> Option<(Vec<String>, String)> {
        self.resolve_in(from, path, &mut BTreeSet::new())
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
