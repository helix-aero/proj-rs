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
    /// The ones of `replaced` that are the program of the source in other words: `#[same]`.
    pub same: BTreeSet<String>,
    /// `model/notes.txt`: a function, and what the ledger says of it.
    pub said: Vec<(String, String)>,
    /// Every function of the source, the untranslated ones included.
    pub written: Vec<Written>,
    /// The functions that a patch writes into the ones that use them.
    pub inlined: Vec<Written>,
    /// The module of each file, for the binaries that share one.
    files: BTreeMap<PathBuf, Vec<String>>,
}

/// The first word of a path from the root of the crate.
const ROOT: &str = "$root";

/// The names of `model/outside.rs` that differ from the ones of the crates it stands for.
fn outside_name(path: &[String]) -> Option<String> {
    let root = path.first()?;
    if !matches!(root.as_str(), "std" | "rusqlite" | "tiff" | "pulp" | "miniz_oxide" | "geo_types" | "ureq") {
        return None;
    }
    let last = path.last()?;
    Some(match (root.as_str(), last.as_str()) {
        // `geo_types::Geometry::Point` is a variant, not the type `geo_types::Point`.
        ("geo_types", _) if path.len() != 2 => return None,
        ("geo_types", name) => format!("Geo{name}"),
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

/// Code of a test or of a Kani harness, which the ledger does not list.
fn is_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg") && {
                let text = quote::quote!(#a).to_string();
                text.contains("test") || text.contains("kani")
            })
    })
}

/// `#[cfg(...)]` of code the model leaves out: tests, GPU, and the other of two builds.
pub fn excluded(attrs: &[syn::Attribute]) -> bool {
    left_out(attrs)
}

/// The same with the steps of the GPU path kept: they describe an operation, and no record of the model has them.
pub fn left_out(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg") && {
                let text = quote::quote!(#a).to_string();
                ["not (simd_lanes)", "not (unix)", "test", "kani"]
                    .iter()
                    .any(|t| text.contains(t))
            })
    })
}

/// The methods a trait gives to a type that is not of the crate, as functions: `f64_into_f64(this)`.
fn foreign(items: Vec<Item>) -> Vec<Item> {
    struct Own<'x>(&'x syn::Type);
    impl syn::visit_mut::VisitMut for Own<'_> {
        fn visit_type_mut(&mut self, t: &mut syn::Type) {
            if quote::quote!(#t).to_string() == "Self" {
                *t = self.0.clone();
            } else {
                syn::visit_mut::visit_type_mut(self, t);
            }
        }
        fn visit_expr_path_mut(&mut self, p: &mut syn::ExprPath) {
            if let Some(i) = p.path.get_ident().filter(|i| *i == "self") {
                let this = syn::Ident::new("this", i.span());
                *p = syn::parse_quote!(#this);
            }
        }
    }
    let mut out = Vec::new();
    for i in items {
        let Item::Impl(imp) = &i else {
            out.push(i);
            continue;
        };
        let t = &*imp.self_ty;
        let text = quote::quote!(#t).to_string().replace(' ', "");
        let known = match t {
            syn::Type::Path(p) => !matches!(p.path.segments.last().unwrap().ident.to_string().as_str(), "f64" | "f32" | "Arc"),
            _ => false,
        };
        if known || imp.trait_.is_none() || excluded(&imp.attrs) {
            out.push(i);
            continue;
        }
        let short: String = text.replace('&', "ref_").chars().filter(|c| c.is_alphanumeric() || *c == '_').collect();
        for f in &imp.items {
            let syn::ImplItem::Fn(f) = f else { continue };
            let mut sig = f.sig.clone();
            sig.ident = syn::Ident::new(&format!("{short}_{}", sig.ident), sig.ident.span());
            sig.generics.params.extend(imp.generics.params.iter().cloned());
            for a in &mut sig.inputs {
                if let syn::FnArg::Receiver(r) = a {
                    let of = &r.ty;
                    *a = syn::parse_quote!(this: #of);
                }
            }
            let mut f = syn::ItemFn { attrs: f.attrs.clone(), vis: f.vis.clone(), sig, block: Box::new(f.block.clone()) };
            syn::visit_mut::VisitMut::visit_item_fn_mut(&mut Own(t), &mut f);
            out.push(Item::Fn(f));
        }
    }
    out
}

/// Two functions of one name, for two builds: `home_is_writable` and `home_is_writable_without_unix`.
fn both_builds(items: &mut [Item]) {
    let names: Vec<String> = items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f.sig.ident.to_string()) } else { None }).collect();
    for i in items {
        let Item::Fn(f) = i else { continue };
        let name = f.sig.ident.to_string();
        let Some(k) = f.attrs.iter().position(|a| {
            a.path().is_ident("cfg") && matches!(quote::quote!(#a).to_string().as_str(), "# [cfg (not (feature = \"network\"))]" | "# [cfg (not (unix))]" | "# [cfg (not (link_libproj))]")
        }) else {
            continue;
        };
        if names.iter().filter(|n| **n == name).count() < 2 {
            continue;
        }
        let attrs = &mut f.attrs;
        let text = quote::quote!(#(#attrs)*).to_string();
        let what = ["unix", "libproj"].into_iter().find(|w| text.contains(w)).unwrap_or("network");
        attrs.remove(k);
        f.sig.ident = syn::Ident::new(&format!("{name}_without_{what}"), f.sig.ident.span());
    }
}

/// A function with a body, as the files write it: what the ledger must have a line for.
pub struct Written {
    pub file: String,
    pub item: String,
    pub name: String,
    pub lines: (usize, usize),
}

/// The same with the modules written inline.
fn written_below(items: &[Item], file: &str, path: &[String], out: &mut Vec<Written>) {
    written(&crate::macros::items(items.to_vec()), file, path, out);
    for i in items {
        if let Item::Mod(m) = i {
            if let (Some((_, inner)), false) = (&m.content, is_test(&m.attrs)) {
                written_below(inner, file, &[path, &[m.ident.to_string()]].concat(), out);
            }
        }
    }
}

/// The functions of a list of items, tests left out.
fn written(items: &[Item], file: &str, path: &[String], out: &mut Vec<Written>) {
    use syn::spanned::Spanned;
    struct V<'x>(&'x str, Vec<String>, &'x mut Vec<Written>);
    impl V<'_> {
        fn add(&mut self, name: &syn::Ident, span: proc_macro2::Span) {
            let item = [self.1.join("::"), name.to_string()].iter().filter(|s| !s.is_empty()).cloned().collect::<Vec<_>>().join("::");
            let lines = (span.start().line, span.end().line);
            self.2.push(Written { file: self.0.to_owned(), item, name: name.to_string(), lines });
        }
    }
    impl<'x> syn::visit::Visit<'x> for V<'_> {
        fn visit_item_mod(&mut self, _: &'x syn::ItemMod) {}
        fn visit_item_fn(&mut self, f: &'x syn::ItemFn) {
            if !is_test(&f.attrs) {
                self.add(&f.sig.ident, f.span());
                syn::visit::visit_item_fn(self, f);
            }
        }
        fn visit_item_impl(&mut self, i: &'x syn::ItemImpl) {
            if is_test(&i.attrs) {
                return;
            }
            let t = &i.self_ty;
            let of = i.trait_.as_ref().map(|(_, p, _)| format!("{}::", p.segments.last().unwrap().ident)).unwrap_or_default();
            self.1.push(format!("{of}{}", quote::quote!(#t).to_string().replace(' ', "")));
            syn::visit::visit_item_impl(self, i);
            self.1.pop();
        }
        fn visit_impl_item_fn(&mut self, f: &'x syn::ImplItemFn) {
            if !is_test(&f.attrs) {
                self.add(&f.sig.ident, f.span());
                syn::visit::visit_impl_item_fn(self, f);
            }
        }
        fn visit_item_trait(&mut self, t: &'x syn::ItemTrait) {
            self.1.push(t.ident.to_string());
            syn::visit::visit_item_trait(self, t);
            self.1.pop();
        }
        fn visit_trait_item_fn(&mut self, f: &'x syn::TraitItemFn) {
            if f.default.is_some() && !is_test(&f.attrs) {
                self.add(&f.sig.ident, f.span());
            }
        }
    }
    for i in items {
        syn::visit::Visit::visit_item(&mut V(file, path.to_vec(), out), i);
    }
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
        let mut this = Self { modules: BTreeMap::new(), replaced: BTreeMap::new(), same: BTreeSet::new(), said: Vec::new(), written: Vec::new(), inlined: Vec::new(), files: BTreeMap::new() };
        let notes = std::fs::read_to_string(base.join("formal/extract/model/notes.txt")).unwrap_or_default();
        this.said = notes.lines().filter_map(|l| l.split_once('\t')).map(|(f, n)| (f.to_owned(), n.to_owned())).collect();
        this.load_file(&src.join("lib.rs"), Vec::new(), src, base);
        // The command that holds the tools is the root of the binaries; each other one stands beside it.
        let bin = src.join("bin");
        this.load_file(&bin.join("proj-rs.rs"), vec!["bin".to_owned()], &bin, base);
        let mut others: Vec<PathBuf> = std::fs::read_dir(&bin).expect("src/bin").map(|e| e.expect("a file").path()).collect();
        others.retain(|p| p.extension().is_some_and(|e| e == "rs") && !this.files.contains_key(p));
        others.sort();
        for p in others {
            let name = format!("{}_main", p.file_stem().expect("a name").to_string_lossy());
            this.load_file(&p, vec!["bin".to_owned(), name], &bin, base);
        }
        let outside = base.join("formal/extract/model/outside.rs");
        this.load_file(&outside, vec!["outside".to_owned()], &outside, base);
        let stand_ins = this.modules.remove(["outside".to_owned(), "replaced".to_owned()].as_slice()).expect("the stand-ins");
        for i in stand_ins.items {
            let Item::Fn(mut f) = i else { panic!("a stand-in is a function") };
            let at = f.attrs.iter().position(|a| a.path().is_ident("replaces")).expect("#[replaces]");
            let a = f.attrs.remove(at);
            let syn::Meta::NameValue(nv) = &a.meta else { panic!("#[replaces = \"...\"]") };
            let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = &nv.value else { panic!("#[replaces]") };
            if let Some(at) = f.attrs.iter().position(|a| a.path().is_ident("same")) {
                f.attrs.remove(at);
                this.same.insert(s.value());
            }
            this.replaced.insert(s.value(), f);
        }
        this
    }

    fn load_file(&mut self, file: &Path, path: Vec<String>, dir: &Path, base: &Path) {
        self.files.insert(file.to_path_buf(), path.clone());
        let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        let text: String = text.split_inclusive('\n').filter(|l| !l.trim_start().starts_with("// verus-mirror:")).collect();
        let name = file.strip_prefix(base).unwrap_or(file).display().to_string();
        let source = syn::parse_file(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        let text = patched(&name, text, base);
        let parsed = syn::parse_file(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        // A function that a patch writes into the one that uses it.
        let named = |items: &[Item]| {
            let mut all = Vec::new();
            written_below(items, &name, &path, &mut all);
            all
        };
        let mut kept: Vec<String> = named(&parsed.items).into_iter().map(|f| f.name).collect();
        for f in named(&source.items) {
            match kept.iter().position(|n| *n == f.name) {
                Some(k) => drop(kept.swap_remove(k)),
                None if name.starts_with("src/") => self.inlined.push(f),
                None => {}
            }
        }
        self.add(parsed.items, path, dir, file, &name, base);
    }

    fn add(&mut self, items: Vec<Item>, path: Vec<String>, dir: &Path, file: &Path, name: &str, base: &Path) {
        let mut kept = Vec::new();
        let mut uses = BTreeMap::new();
        let mut globs = Vec::new();
        let raw = crate::macros::items(items);
        let mut items = foreign(raw.clone());
        both_builds(&mut items);
        if name.starts_with("src/") {
            written(&raw, name, &path, &mut self.written);
        }
        for item in items {
            match item {
                Item::Mod(m) => {
                    let gpu = quote::quote!(#m).to_string().contains("\"gpu\"") && m.content.is_none();
                    if is_test(&m.attrs) || (excluded(&m.attrs) && !gpu) {
                        let target = file.with_file_name(format!("support/{}.rs", m.ident));
                        if !is_test(&m.attrs) && target.exists() {
                            let text = std::fs::read_to_string(&target).expect("a file of the binaries");
                            let parsed = syn::parse_file(&text).expect("Rust");
                            let file = target.strip_prefix(base).unwrap_or(&target).display().to_string();
                            written(&parsed.items, &file, &[path.clone(), vec![m.ident.to_string()]].concat(), &mut self.written);
                        }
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
                    if let Some(at) = self.files.get(&target) {
                        uses.insert(id, [vec![ROOT.to_owned()], at.clone()].concat());
                        continue;
                    }
                    self.load_file(&target, child, &sub, base);
                }
                Item::Use(u) => {
                    // The library is the one of the build without `network`: its client stands beside it.
                    if !excluded(&u.attrs) && !quote::quote!(#u).to_string().contains("feature = \"network\"") {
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
                        if let syn::Stmt::Item(i @ (Item::Fn(_) | Item::Struct(_) | Item::Enum(_) | Item::Impl(_) | Item::Use(_))) = s {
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
        let mut local = BTreeMap::new();
        for i in &inner {
            if let Item::Use(u) = i {
                flatten(&u.tree, &mut Vec::new(), &mut local, &mut Vec::new());
            }
        }
        inner.retain(|i| !matches!(i, Item::Use(_)));
        for (name, to) in local {
            uses.entry(name).or_insert(to);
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
            ROOT => Some(rest.to_vec()),
            "proj_rs" if !rest.is_empty() && from.first().is_some_and(|m| m == "bin") => Some(rest.to_vec()),
            "crate" if from.first().is_some_and(|m| m == "bin") => Some([&["bin".to_owned()], rest].concat()),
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
