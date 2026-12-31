//! Finds the indices that a test of the length, just before, keeps in their array, and the sums that cannot overflow for the same
//! reason: an array has at most `isize::MAX` places, so an index in it or its length, plus a small number, is a `usize`.
//!
//! A text can also be cut where `find` found a piece of it, or after the beginning that `starts_with` recognised.
//!
//! `cargo run --release --bin guards -- <repository>` prints `file:line:column` of each index, and `file:line:column:line:column`,
//! first and last, of each sum. A place is a variable with fields
//! and indices (`steps[prev].params`). What a test says of the length of a place is forgotten at the first thing that could
//! change it: an assignment, `&mut`, a call that is not known to only read, a move, a macro that does not parse. Loops are
//! read again until nothing more is forgotten.
//!
//! What every caller of a function holds of its arguments is known at its start, when the function is the only one of its name, is not
//! `pub`, is of no trait, and is named nowhere but in calls read here.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use quote::ToTokens;
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{BinOp, Block, Expr, FnArg, Lit, Pat, RangeLimits, Stmt, Token, Type, UnOp};

const READS: &str = "len is_empty iter first last get clone cloned copied to_owned to_string to_vec as_str as_slice as_bytes \
    as_ref as_deref starts_with ends_with contains contains_key eq ne cmp partial_cmp chars bytes char_indices trim split \
    split_whitespace lines find rfind position windows chunks chunks_exact is_some is_none is_ok is_err eq_ignore_ascii_case \
    to_ascii_lowercase to_ascii_uppercase to_lowercase to_uppercase strip_prefix strip_suffix split_once binary_search \
    split_first split_last split_at keys values is_finite is_nan abs min max";
const KEEPS_LENGTH: &str = "swap reverse sort sort_by sort_by_key sort_unstable sort_unstable_by sort_unstable_by_key iter_mut \
    chunks_mut chunks_exact_mut fill copy_from_slice clone_from_slice get_mut first_mut last_mut split_at_mut rotate_left \
    rotate_right";
const CHANGES: &str = "push pop insert remove drain clear truncate retain append extend resize split_off swap_remove dedup take \
    replace extend_from_slice push_str resize_with splice set next";

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Place(Vec<String>);

impl Place {
    fn holds(&self, inner: &Place) -> bool {
        let same = |a: &String, b: &String| a == b || (a.starts_with('[') && b.starts_with('['));
        self.0.len() <= inner.0.len() && self.0.iter().zip(&inner.0).all(|(a, b)| same(a, b))
    }

    fn names(&self, ident: &str) -> bool {
        self.0[0] == ident || self.0[1..].iter().any(|part| part.starts_with('[') && has_word(part, ident))
    }
}

#[derive(Clone, Default, PartialEq, Debug)]
struct State {
    dead: bool,
    least: BTreeMap<Place, usize>,
    /// `i` or `i+k`, below the length of a place.
    below: BTreeSet<(String, Place)>,
    /// Places where a text can be cut, and the number of bytes after which it can be cut again.
    cuts: BTreeMap<(String, Place), usize>,
    /// Beginnings of a place: what `starts_with` was asked, and its length when it is written there.
    heads: BTreeMap<(Place, String), Option<usize>>,
    /// Places of one length.
    same: BTreeSet<(Place, Place)>,
    under: BTreeMap<String, usize>,
    from: BTreeMap<String, usize>,
    length: BTreeMap<String, Place>,
    /// Slices with this many places at most.
    most: BTreeMap<String, usize>,
    shared: BTreeSet<String>,
}

#[derive(Clone, Debug)]
enum Fact {
    Least(Place, usize),
    Below(String, Place),
    Under(String, usize),
    From(String, usize),
    Most(String, usize),
    Cut(String, Place, usize),
    Head(Place, String, Option<usize>),
    Same(Place, Place),
}

fn first_word(term: &str) -> &str {
    term.split('+').next().unwrap_or(term)
}

fn has_word(text: &str, ident: &str) -> bool {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(|w| w == ident)
}

impl State {
    fn learn(&mut self, facts: &[Fact]) {
        for fact in facts {
            match fact.clone() {
                Fact::Least(place, k) => {
                    let others: Vec<_> = self.same.iter().filter(|(p, _)| *p == place).map(|(_, q)| q.clone()).collect();
                    for p in others.into_iter().chain([place]) {
                        let held = self.least.entry(p).or_default();
                        *held = (*held).max(k);
                    }
                }
                Fact::Below(ident, place) => {
                    let (name, more) = ident.split_once('+').map_or((&*ident, 0), |(name, k)| (name, k.parse().unwrap_or(0)));
                    let others: Vec<_> = self.same.iter().filter(|(p, _)| *p == place).map(|(_, q)| q.clone()).collect();
                    for p in others.into_iter().chain([place]) {
                        self.below.insert((name.to_owned(), p.clone()));
                        for k in 1..=more {
                            self.below.insert((format!("{name}+{k}"), p.clone()));
                        }
                    }
                }
                Fact::Cut(ident, place, k) => {
                    self.cuts.insert((ident, place), k);
                }
                Fact::Head(place, text, k) => {
                    self.heads.insert((place, text), k);
                }
                Fact::Same(p, q) => {
                    let least = |p| self.least.get(p).copied().unwrap_or(0);
                    let k = least(&p).max(least(&q));
                    if k > 0 {
                        self.least.insert(p.clone(), k);
                        self.least.insert(q.clone(), k);
                    }
                    self.same.insert((p.clone(), q.clone()));
                    self.same.insert((q, p));
                }
                Fact::Under(ident, k) => {
                    let held = self.under.entry(ident).or_insert(k);
                    *held = (*held).min(k);
                }
                Fact::From(ident, k) => {
                    let held = self.from.entry(ident).or_default();
                    *held = (*held).max(k);
                }
                Fact::Most(ident, k) => {
                    let held = self.most.entry(ident).or_insert(k);
                    *held = (*held).min(k);
                }
            }
        }
    }

    fn meet(self, other: State) -> State {
        if self.dead {
            return other;
        }
        if other.dead {
            return self;
        }
        State {
            dead: false,
            least: self.least.iter().filter_map(|(p, k)| Some((p.clone(), *k.min(other.least.get(p)?)))).collect(),
            below: self.below.intersection(&other.below).cloned().collect(),
            cuts: self.cuts.iter().filter_map(|(c, k)| Some((c.clone(), if other.cuts.get(c)? == k { *k } else { 0 }))).collect(),
            heads: self.heads.into_iter().filter(|(h, _)| other.heads.contains_key(h)).collect(),
            same: self.same.intersection(&other.same).cloned().collect(),
            under: self.under.iter().filter_map(|(i, k)| Some((i.clone(), *k.max(other.under.get(i)?)))).collect(),
            from: self.from.iter().filter_map(|(i, k)| Some((i.clone(), *k.min(other.from.get(i)?)))).collect(),
            length: self.length.into_iter().filter(|(i, p)| other.length.get(i) == Some(p)).collect(),
            most: self.most.iter().filter_map(|(i, k)| Some((i.clone(), *k.max(other.most.get(i)?)))).collect(),
            shared: self.shared.intersection(&other.shared).cloned().collect(),
        }
    }

    fn forget_places(&mut self, gone: impl Fn(&Place) -> bool) {
        self.least.retain(|p, _| !gone(p));
        self.below.retain(|(_, p)| !gone(p));
        self.length.retain(|_, p| !gone(p));
        self.cuts.retain(|(_, p), _| !gone(p));
        self.heads.retain(|(p, _), _| !gone(p));
        self.same.retain(|(p, q)| !gone(p) && !gone(q));
    }

    fn changed(&mut self, place: &Place) {
        self.most.remove(&place.0[0]);
        if !self.shared.contains(&place.0[0]) {
            self.forget_places(|p| place.holds(p));
            self.heads.retain(|(_, text), _| !has_word(text, &place.0[0]));
        }
    }

    fn changed_inside(&mut self, place: &Place) {
        if !self.shared.contains(&place.0[0]) {
            self.forget_places(|p| place.holds(p) && p.0.len() > place.0.len());
        }
    }

    fn renamed(&mut self, ident: &str) {
        self.shared.remove(ident);
        self.under.remove(ident);
        self.from.remove(ident);
        self.length.remove(ident);
        self.most.remove(ident);
        self.below.retain(|(i, _)| first_word(i) != ident);
        self.cuts.retain(|(i, _), _| i != ident);
        self.heads.retain(|(_, text), _| !has_word(text, ident));
        self.forget_places(|p| p.names(ident));
    }

    fn clear(&mut self) {
        let dead = self.dead;
        *self = State { dead, ..State::default() };
    }
}

fn plain(expr: &Expr) -> &Expr {
    match expr {
        Expr::Paren(e) => plain(&e.expr),
        Expr::Group(e) => plain(&e.expr),
        _ => expr,
    }
}

fn ident(expr: &Expr) -> Option<String> {
    match plain(expr) {
        Expr::Path(e) if e.qself.is_none() => e.path.get_ident().map(|i| i.to_string()),
        _ => None,
    }
}

fn literal(expr: &Expr) -> Option<usize> {
    match plain(expr) {
        Expr::Lit(e) => match &e.lit {
            Lit::Int(n) => n.base10_parse().ok(),
            _ => None,
        },
        _ => None,
    }
}

/// `i`, or `i + k` with a small `k`.
fn term(expr: &Expr) -> Option<String> {
    match plain(expr) {
        Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => {
            let (i, k) = (ident(&b.left)?, literal(&b.right)?);
            (0 < k && k < 64).then(|| format!("{i}+{k}"))
        }
        e => ident(e),
    }
}

fn written_text(expr: &Expr) -> Option<String> {
    match plain(expr) {
        Expr::Lit(e) => match &e.lit {
            Lit::Str(text) => Some(text.value()),
            Lit::Char(c) => Some(c.value().to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// A number written as it is, or as the length of a text: `4`, `" to ".len()`.
fn written_length(expr: &Expr) -> Option<usize> {
    match plain(expr) {
        Expr::MethodCall(e) if e.method == "len" => written_text(&e.receiver).map(|text| text.len()),
        e => literal(e),
    }
}

fn place(expr: &Expr) -> Option<Place> {
    match plain(expr) {
        Expr::Path(_) => ident(expr).map(|i| Place(vec![i])),
        Expr::Field(e) => {
            let mut base = place(&e.base)?;
            base.0.push(match &e.member {
                syn::Member::Named(name) => name.to_string(),
                syn::Member::Unnamed(index) => index.index.to_string(),
            });
            Some(base)
        }
        Expr::Unary(e) if matches!(e.op, UnOp::Deref(_)) => place(&e.expr),
        Expr::Reference(e) if e.mutability.is_none() => place(&e.expr),
        Expr::MethodCall(e) if e.args.is_empty() && ["as_slice", "as_bytes"].contains(&e.method.to_string().as_str()) => {
            place(&e.receiver)
        }
        Expr::Index(e) => {
            let mut base = place(&e.expr)?;
            let index = match plain(&e.index) {
                Expr::Binary(b) if matches!(b.op, BinOp::Add(_) | BinOp::Sub(_)) => {
                    let sign = if matches!(b.op, BinOp::Add(_)) { '+' } else { '-' };
                    format!("[{}{sign}{}]", ident(&b.left)?, literal(&b.right)?)
                }
                index => format!("[{}]", ident(index).or_else(|| literal(index).map(|k| k.to_string()))?),
            };
            base.0.push(index);
            Some(base)
        }
        _ => None,
    }
}

struct Reader<'a> {
    reads: &'a BTreeSet<String>,
    lends: &'a BTreeSet<String>,
    consts: &'a BTreeMap<String, usize>,
    state: State,
    sites: BTreeSet<(usize, usize)>,
    silent: usize,
    leaves: Vec<(Vec<State>, Vec<State>)>,
    returns: Vec<State>,
    calls: Calls,
    sums: BTreeSet<Span>,
}

/// First and last line and column.
type Span = ((usize, usize), (usize, usize));

fn span(expr: &Expr) -> Span {
    let span = expr.span();
    ((span.start().line, span.start().column + 1), (span.end().line, span.end().column + 1))
}

/// Of each name called: the arguments' facts that all the calls share, by position, and where the calls are.
#[derive(Default)]
struct Calls(BTreeMap<String, Called>);

#[derive(Default)]
struct Called {
    held: Option<BTreeSet<Held>>,
    places: BTreeSet<(usize, usize)>,
}

/// A fact on an argument, its place written from the position of the argument.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Held {
    Least(usize, Vec<String>, usize),
    Below(usize, usize, Vec<String>),
    Under(usize, usize),
    Most(usize, usize),
}

impl Reader<'_> {
    /// A number written as it is, or by the name of a constant.
    fn number(&self, expr: &Expr) -> Option<usize> {
        literal(expr).or_else(|| self.consts.get(&ident(expr)?).copied())
    }

    /// The length of `&a[..k]`, `&a[j..k]` or `&a[i..i + k]`.
    fn piece(&self, expr: &Expr) -> Option<usize> {
        let Expr::Reference(e) = plain(expr) else { return None };
        let Expr::Index(e) = plain(&e.expr) else { return None };
        let Expr::Range(range) = plain(&e.index) else { return None };
        let (end, RangeLimits::HalfOpen(_)) = (plain(range.end.as_ref()?), &range.limits) else { return None };
        match (&range.start, end) {
            (None, end) => self.number(end),
            (Some(start), Expr::Binary(b)) if matches!(b.op, BinOp::Add(_)) && ident(start).is_some() && ident(start) == ident(&b.left) => {
                self.number(&b.right)
            }
            (Some(start), end) => self.number(end)?.checked_sub(self.number(start)?),
        }
    }

    /// The slices a loop on `chunks` hands out, or on several of them side by side.
    fn chunks(&self, pat: &Pat, over: &Expr) -> Vec<(String, usize)> {
        let Expr::MethodCall(call) = plain(over) else { return vec![] };
        match (call.method.to_string().as_str(), pat) {
            ("chunks" | "chunks_mut" | "chunks_exact" | "chunks_exact_mut", Pat::Ident(name)) => {
                let size = call.args.first().and_then(|n| self.number(n));
                size.map(|k| (name.ident.to_string(), k)).into_iter().collect()
            }
            ("zip", Pat::Tuple(pair)) if pair.elems.len() == 2 => {
                let mut both = self.chunks(&pair.elems[0], &call.receiver);
                both.extend(call.args.first().map(|other| self.chunks(&pair.elems[1], other)).unwrap_or_default());
                both
            }
            _ => vec![],
        }
    }

    /// How many turns a loop makes at most, when it goes through a slice of a known size, alone or beside others.
    fn turns(&self, over: &Expr) -> Option<usize> {
        match plain(over) {
            Expr::MethodCall(call) if call.method == "zip" => self.turns(&call.receiver),
            Expr::MethodCall(call) if call.method == "iter" || call.method == "iter_mut" => {
                self.state.most.get(&ident(&call.receiver)?).copied()
            }
            _ => None,
        }
    }

    fn length_of(&self, expr: &Expr) -> Option<Place> {
        match plain(expr) {
            Expr::MethodCall(e) if e.method == "len" && e.args.is_empty() => place(&e.receiver),
            e => self.state.length.get(&ident(e)?).cloned(),
        }
    }

    fn compare(&self, left: &Expr, op: &BinOp, right: &Expr) -> (Vec<Fact>, Vec<Fact>) {
        let flipped = match op {
            BinOp::Lt(_) => BinOp::Gt(Default::default()),
            BinOp::Gt(_) => BinOp::Lt(Default::default()),
            BinOp::Le(_) => BinOp::Ge(Default::default()),
            BinOp::Ge(_) => BinOp::Le(Default::default()),
            other => *other,
        };
        let (mut yes, mut no) = self.compare_as_written(left, op, right);
        let (more, less) = self.compare_as_written(right, &flipped, left);
        yes.extend(more);
        no.extend(less);
        (yes, no)
    }

    fn compare_as_written(&self, left: &Expr, op: &BinOp, right: &Expr) -> (Vec<Fact>, Vec<Fact>) {
        if let (Some(p), Some(k)) = (self.length_of(left), literal(right)) {
            let at_least = |k: usize| vec![Fact::Least(p.clone(), k)];
            return match op {
                BinOp::Eq(_) if k == 0 => (vec![], at_least(1)),
                BinOp::Ne(_) if k == 0 => (at_least(1), vec![]),
                BinOp::Eq(_) | BinOp::Ge(_) => (at_least(k), vec![]),
                BinOp::Ne(_) | BinOp::Lt(_) => (vec![], at_least(k)),
                BinOp::Gt(_) => (at_least(k + 1), vec![]),
                BinOp::Le(_) => (vec![], at_least(k + 1)),
                _ => (vec![], vec![]),
            };
        }
        if let (Some(p), Some(q)) = (self.length_of(left), self.length_of(right)) {
            return match op {
                BinOp::Eq(_) => (vec![Fact::Same(p, q)], vec![]),
                BinOp::Ne(_) => (vec![], vec![Fact::Same(p, q)]),
                _ => (vec![], vec![]),
            };
        }
        if let (Some(i), Some(p)) = (term(left), self.length_of(right)) {
            return match op {
                BinOp::Lt(_) => (vec![Fact::Below(i, p)], vec![]),
                BinOp::Ge(_) => (vec![], vec![Fact::Below(i, p)]),
                _ => (vec![], vec![]),
            };
        }
        if let (Some(i), Some(k)) = (ident(left), literal(right)) {
            return match op {
                BinOp::Lt(_) => (vec![Fact::Under(i.clone(), k)], vec![Fact::From(i, k)]),
                BinOp::Ge(_) => (vec![Fact::From(i.clone(), k)], vec![Fact::Under(i, k)]),
                BinOp::Le(_) => (vec![Fact::Under(i.clone(), k + 1)], vec![Fact::From(i, k + 1)]),
                BinOp::Gt(_) => (vec![Fact::From(i.clone(), k + 1)], vec![Fact::Under(i, k + 1)]),
                BinOp::Eq(_) => (vec![Fact::Under(i.clone(), k + 1), Fact::From(i, k)], vec![]),
                BinOp::Ne(_) => (vec![], vec![Fact::Under(i.clone(), k + 1), Fact::From(i, k)]),
                _ => (vec![], vec![]),
            };
        }
        (vec![], vec![])
    }

    fn test(&mut self, expr: &Expr) -> (State, State) {
        match plain(expr) {
            Expr::Unary(e) if matches!(e.op, UnOp::Not(_)) => {
                let (yes, no) = self.test(&e.expr);
                (no, yes)
            }
            Expr::Binary(e) if matches!(e.op, BinOp::And(_)) => {
                let (yes, no) = self.test(&e.left);
                self.state = yes;
                let (both, not) = self.test(&e.right);
                (both, no.meet(not))
            }
            Expr::Binary(e) if matches!(e.op, BinOp::Or(_)) => {
                let (yes, no) = self.test(&e.left);
                self.state = no;
                let (or, neither) = self.test(&e.right);
                (yes.meet(or), neither)
            }
            Expr::Let(e) => {
                self.value(&e.expr);
                let no = self.state.clone();
                self.bind(&e.pat);
                self.found(&e.pat, &e.expr);
                (self.state.clone(), no)
            }
            e => {
                self.read(e);
                let (then, or) = match e {
                    Expr::Binary(b) => self.compare(&b.left, &b.op, &b.right),
                    Expr::MethodCall(m) if m.method == "is_empty" && m.args.is_empty() => {
                        (vec![], place(&m.receiver).map(|p| Fact::Least(p, 1)).into_iter().collect())
                    }
                    Expr::MethodCall(m) if m.method == "starts_with" && m.args.len() == 1 => {
                        let text = m.args[0].to_token_stream().to_string();
                        let length = written_text(&m.args[0]).map(|text| text.len());
                        (place(&m.receiver).map(|p| Fact::Head(p, text, length)).into_iter().collect(), vec![])
                    }
                    _ => (vec![], vec![]),
                };
                let (mut yes, mut no) = (self.state.clone(), self.state.clone());
                yes.learn(&then);
                no.learn(&or);
                (yes, no)
            }
        }
    }

    /// `Some(i) = place.iter().position(..)`: `i` is below the length.
    fn found(&mut self, pat: &Pat, expr: &Expr) {
        if let (Pat::Tuple(pats), Expr::Tuple(values)) = (pat, plain(expr)) {
            if pats.elems.len() == values.elems.len() {
                pats.elems.iter().zip(&values.elems).for_each(|(pat, value)| self.found(pat, value));
            }
            return;
        }
        let Pat::TupleStruct(some) = pat else { return };
        let (Some(Pat::Ident(name)), true) = (some.elems.first(), some.path.is_ident("Some")) else { return };
        self.position(&name.ident.to_string(), expr);
        self.kept(&name.ident.to_string(), expr);
    }

    /// `Some(m) = _.filter(|m| m.len() == k)`: `m` has `k` places.
    fn kept(&mut self, name: &str, expr: &Expr) {
        let Expr::MethodCall(call) = plain(expr) else { return };
        let (true, Some(Expr::Closure(asked))) = (call.method == "filter", call.args.first()) else { return };
        let (Some(Pat::Ident(input)), Expr::Binary(e)) = (asked.inputs.first(), plain(&asked.body)) else { return };
        let input = Place(vec![input.ident.to_string()]);
        for fact in self.compare(&e.left, &e.op, &e.right).0 {
            if let Fact::Least(p, k) = fact {
                if p == input {
                    self.state.learn(&[Fact::Least(Place(vec![name.to_owned()]), k)]);
                }
            }
        }
    }

    fn position(&mut self, name: &str, expr: &Expr) {
        if let Expr::MethodCall(call) = plain(expr) {
            if let (true, Some(p)) = (call.method == "find" || call.method == "rfind", place(&call.receiver)) {
                let k = call.args.first().and_then(written_text).map_or(0, |text| text.len());
                if !p.names(name) {
                    self.state.learn(&[Fact::Cut(name.to_owned(), p, k)]);
                }
                return;
            }
            if let (true, Expr::MethodCall(iter)) = (call.method == "position", plain(&call.receiver)) {
                if let (true, Some(p)) = (iter.method == "iter", place(&iter.receiver)) {
                    self.state.learn(&[Fact::Below(name.to_owned(), p)]);
                }
            }
        }
    }

    /// Whether a sum or a difference of a `usize` stays one.
    fn sum(&mut self, expr: &Expr, e: &syn::ExprBinary) {
        let index = |x: &Expr| ident(x).is_some_and(|i| self.state.below.iter().any(|(j, _)| *j == i));
        let small = |x: &Expr| literal(x).is_some_and(|k| k < 1 << 30);
        let fits = match e.op {
            BinOp::Add(_) | BinOp::AddAssign(_) => {
                let bounded = |x: &Expr| index(x) || self.length_of(x).is_some();
                (bounded(&e.left) && small(&e.right)) || (small(&e.left) && bounded(&e.right))
            }
            BinOp::Sub(_) | BinOp::SubAssign(_) => match (self.length_of(&e.left), ident(&e.left)) {
                (Some(p), _) => {
                    let least = self.state.least.get(&p).copied().unwrap_or(0);
                    literal(&e.right).is_some_and(|k| k <= least)
                        || ident(&e.right).is_some_and(|i| self.state.below.contains(&(i, p.clone())))
                }
                (None, Some(i)) => literal(&e.right).is_some_and(|k| self.state.from.get(&i).is_some_and(|from| k <= *from)),
                _ => false,
            },
            BinOp::Div(_) | BinOp::Rem(_) => literal(&e.right).is_some_and(|k| k > 0),
            _ => false,
        };
        if self.silent == 0 && !self.state.dead && fits {
            self.sums.insert(span(expr));
        }
    }

    fn index(&mut self, e: &syn::ExprIndex) {
        if let Expr::Array(list) = plain(&e.expr) {
            let start = e.span().start();
            let inside = term(&e.index).and_then(|i| self.state.under.get(&i)).is_some_and(|k| *k <= list.elems.len());
            if self.silent == 0 && !self.state.dead && inside {
                self.sites.insert((start.line, start.column + 1));
            }
        }
        let Some(p) = place(&e.expr) else { return };
        let least = self.state.least.get(&p).copied().unwrap_or(0);
        let inside = match plain(&e.index) {
            Expr::Binary(b) if matches!(b.op, BinOp::Sub(_)) => literal(&b.right).is_some_and(|k| {
                let before = |i: String| {
                    self.state.below.contains(&(i.clone(), p.clone())) && self.state.from.get(&i).is_some_and(|from| k <= *from)
                };
                (self.length_of(&b.left).as_ref() == Some(&p) && 0 < k && k <= least) || ident(&b.left).is_some_and(before)
            }),
            Expr::Range(range) if self.cut(&p, range) => true,
            Expr::Range(range) if range.start.is_none() && matches!(range.limits, RangeLimits::HalfOpen(_)) => {
                let end = range.end.as_ref().and_then(|end| ident(end));
                end.and_then(|i| self.state.under.get(&i)).is_some_and(|k| *k <= least + 1)
            }
            index => {
                literal(index).is_some_and(|k| k < least)
                    || term(index).is_some_and(|i| {
                        self.state.below.contains(&(i.clone(), p.clone())) || self.state.under.get(&i).is_some_and(|k| *k <= least)
                    })
            }
        };
        let start = e.span().start();
        if self.silent == 0 && !self.state.dead && inside {
            self.sites.insert((start.line, start.column + 1));
        }
    }

    /// Whether a range has one end, where the text can be cut.
    fn cut(&self, p: &Place, range: &syn::ExprRange) -> bool {
        let found = |i: &Expr| self.state.cuts.get(&(ident(i)?, p.clone())).copied();
        let end = |x: &Expr| {
            found(x).is_some()
                || match plain(x) {
                    Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => {
                        let k = written_length(&b.right);
                        k.is_some() && found(&b.left) == k
                    }
                    Expr::MethodCall(m) if m.method == "len" && m.args.is_empty() => {
                        self.state.heads.contains_key(&(p.clone(), m.receiver.to_token_stream().to_string()))
                    }
                    x => literal(x).is_some_and(|k| self.state.heads.iter().any(|((q, _), n)| q == p && *n == Some(k))),
                }
        };
        match (&range.start, &range.end, &range.limits) {
            (Some(x), None, _) | (None, Some(x), RangeLimits::HalfOpen(_)) => end(x),
            (None, Some(x), RangeLimits::Closed(_)) => found(x) == Some(1),
            _ => false,
        }
    }

    /// An expression that is only looked at.
    fn read(&mut self, expr: &Expr) {
        match expr {
            Expr::Paren(e) => self.read(&e.expr),
            Expr::Group(e) => self.read(&e.expr),
            Expr::Path(_) | Expr::Lit(_) | Expr::Infer(_) => {}
            Expr::Field(e) => self.read(&e.base),
            Expr::Index(e) => {
                self.read(&e.expr);
                self.read(&e.index);
                self.index(e);
            }
            Expr::Unary(e) => self.read(&e.expr),
            Expr::Cast(e) => self.read(&e.expr),
            Expr::Reference(e) => {
                self.read(&e.expr);
                if e.mutability.is_some() {
                    self.written(&e.expr);
                }
            }
            Expr::Binary(e) if matches!(e.op, BinOp::And(_) | BinOp::Or(_)) => {
                let (yes, no) = self.test(expr);
                self.state = yes.meet(no);
            }
            Expr::Binary(e) => {
                self.read(&e.left);
                self.read(&e.right);
                self.sum(expr, e);
                if assigns(&e.op) {
                    self.written(&e.left);
                }
            }
            Expr::Let(_) => {
                let (yes, no) = self.test(expr);
                self.state = yes.meet(no);
            }
            Expr::Assign(e) => {
                self.value(&e.right);
                self.read(&e.left);
                self.written(&e.left);
            }
            Expr::Array(e) => e.elems.iter().for_each(|x| self.value(x)),
            Expr::Tuple(e) => e.elems.iter().for_each(|x| self.value(x)),
            Expr::Repeat(e) => {
                self.value(&e.expr);
                self.read(&e.len);
            }
            Expr::Range(e) => [&e.start, &e.end].into_iter().flatten().for_each(|x| self.read(x)),
            Expr::Struct(e) => {
                e.fields.iter().for_each(|f| self.value(&f.expr));
                if let Some(rest) = &e.rest {
                    self.value(rest);
                }
            }
            Expr::Call(e) => {
                self.read(&e.func);
                e.args.iter().for_each(|x| self.read(x));
                if let Expr::Path(path) = plain(&e.func) {
                    let name = &path.path.segments.last().expect("a path has a name").ident;
                    self.called(name, &e.args.iter().collect::<Vec<_>>());
                }
                e.args.iter().for_each(|x| self.handed(x));
            }
            Expr::MethodCall(e) => {
                self.read(&e.receiver);
                let name = e.method.to_string();
                e.args.iter().for_each(|x| self.read(x));
                self.called(&e.method, &std::iter::once(&*e.receiver).chain(&e.args).collect::<Vec<_>>());
                e.args.iter().for_each(|x| self.handed(x));
                if self.reads.contains(&name) {
                    return;
                }
                let Some(p) = place(&e.receiver) else { return };
                if KEEPS_LENGTH.split_whitespace().any(|k| k == name) {
                    self.state.changed_inside(&p);
                } else if name == "push" {
                    let least = self.state.least.get(&p).copied().unwrap_or(0);
                    let below: Vec<_> = self.state.below.iter().filter(|(_, q)| *q == p).cloned().collect();
                    self.state.changed(&p);
                    self.state.least.insert(p, least + 1);
                    self.state.below.extend(below);
                } else {
                    self.state.changed(&p);
                }
            }
            Expr::Try(e) => {
                self.value(&e.expr);
                self.returns.push(self.state.clone());
            }
            Expr::Return(e) => {
                e.expr.iter().for_each(|x| self.value(x));
                self.returns.push(self.state.clone());
                self.state.dead = true;
            }
            Expr::Break(e) => {
                e.expr.iter().for_each(|x| self.value(x));
                let state = self.state.clone();
                self.leaves.iter_mut().for_each(|(breaks, _)| breaks.push(state.clone()));
                self.state.dead = true;
            }
            Expr::Continue(_) => {
                let state = self.state.clone();
                self.leaves.iter_mut().for_each(|(breaks, again)| {
                    breaks.push(state.clone());
                    again.push(state.clone());
                });
                self.state.dead = true;
            }
            Expr::Block(e) => {
                if e.label.is_some() {
                    self.state.clear();
                }
                self.block(&e.block);
                if e.label.is_some() {
                    self.state.clear();
                    self.state.dead = false;
                }
            }
            Expr::If(e) => {
                let (yes, no) = self.test(&e.cond);
                self.state = yes;
                self.block(&e.then_branch);
                let then = std::mem::replace(&mut self.state, no);
                if let Some((_, or)) = &e.else_branch {
                    self.value(or);
                }
                self.state = std::mem::take(&mut self.state).meet(then);
            }
            Expr::Match(e) => self.arms(e),
            Expr::While(e) => self.again(&mut |r| {
                let (yes, no) = r.test(&e.cond);
                r.state = yes;
                r.block(&e.body);
                Some(no)
            }),
            Expr::Loop(e) => self.again(&mut |r| {
                r.block(&e.body);
                None
            }),
            Expr::ForLoop(e) => {
                self.value(&e.expr);
                let known = self.each(&e.pat, &e.expr);
                self.again(&mut |r| {
                    let none = r.state.clone();
                    r.bind(&e.pat);
                    let known: Vec<_> = known.iter().filter(|(name, p, _)| Self::holds_length(name, p, &none)).map(|(_, _, f)| f.clone()).collect();
                    r.state.learn(&known);
                    r.block(&e.body);
                    Some(none)
                });
            }
            Expr::Closure(e) => {
                let before = self.state.clone();
                let leaves = std::mem::take(&mut self.leaves);
                self.again(&mut |r| {
                    let none = r.state.clone();
                    e.inputs.iter().for_each(|p| r.bind(p));
                    let outside = std::mem::take(&mut r.returns);
                    r.value(&e.body);
                    let returned = std::mem::replace(&mut r.returns, outside);
                    r.state = returned.into_iter().fold(std::mem::take(&mut r.state), State::meet);
                    Some(none)
                });
                self.leaves = leaves;
                self.state = std::mem::take(&mut self.state).meet(before);
            }
            Expr::Macro(e) => self.mac(&e.mac),
            _ => self.state.clear(),
        }
    }

    /// The place a loop counts over, which must not have changed since the loop began.
    fn holds_length(name: &str, place: &Option<Place>, now: &State) -> bool {
        place.as_ref().is_none_or(|p| now.shared.contains(&p.0[0]) || now.length.get(&format!("#{name}")) == Some(p))
    }

    fn each(&mut self, pat: &Pat, over: &Expr) -> Vec<(String, Option<Place>, Fact)> {
        let mut over = plain(over);
        while let Expr::MethodCall(call) = over {
            if !["rev", "step_by", "skip", "take"].contains(&call.method.to_string().as_str()) {
                break;
            }
            over = plain(&call.receiver);
        }
        let mut known: Vec<_> = self.chunks(pat, over).into_iter().map(|(name, k)| (name.clone(), None, Fact::Most(name, k))).collect();
        match (pat, over) {
            (Pat::Ident(name), Expr::Range(range)) => {
                let (Some(end), RangeLimits::HalfOpen(_)) = (&range.end, &range.limits) else { return known };
                let end = match plain(end) {
                    Expr::Binary(b) if matches!(b.op, BinOp::Sub(_)) => {
                        let least = self.length_of(&b.left).and_then(|p| self.state.least.get(&p).copied());
                        if literal(&b.right).is_none_or(|k| least.is_none_or(|least| least < k)) {
                            return known;
                        }
                        plain(&b.left)
                    }
                    end => end,
                };
                let name = name.ident.to_string();
                if let Some(k) = range.start.as_ref().and_then(|start| literal(start)) {
                    known.push((name.clone(), None, Fact::From(name.clone(), k)));
                }
                if let Some(p) = self.length_of(end) {
                    let short = match range.end.as_ref().map(|end| plain(end)) {
                        Some(Expr::Binary(b)) => literal(&b.right).unwrap_or(0).min(63),
                        _ => 0,
                    };
                    let term = if short > 0 { format!("{name}+{short}") } else { name.clone() };
                    known.push((name, Some(p.clone()), Fact::Below(term, p)));
                } else if let Some(k) = literal(end) {
                    known.push((name.clone(), None, Fact::Under(name, k)));
                }
            }
            (Pat::Tuple(pair), Expr::MethodCall(call)) if call.method == "enumerate" => {
                if let (Some(Pat::Ident(name)), Expr::MethodCall(iter)) = (pair.elems.first(), plain(&call.receiver)) {
                    if let Some(k) = self.turns(&call.receiver) {
                        let name = name.ident.to_string();
                        known.push((name.clone(), None, Fact::Under(name, k)));
                    }
                    if let (true, Some(p)) = (iter.method == "iter", place(&iter.receiver)) {
                        let name = name.ident.to_string();
                        known.push((name.clone(), Some(p.clone()), Fact::Below(name, p)));
                    }
                }
            }
            _ => {}
        }
        if let Some((name, Some(p), _)) = known.iter().find(|(_, p, _)| p.is_some()) {
            self.state.length.insert(format!("#{name}"), p.clone());
        }
        known
    }

    /// Reads a body until what is known at its start no longer shrinks, then once more to keep the sites.
    fn again(&mut self, body: &mut dyn FnMut(&mut Self) -> Option<State>) {
        let mut start = self.state.clone();
        self.silent += 1;
        loop {
            self.state = start.clone();
            self.leaves.push((vec![], vec![]));
            body(self);
            let (_, again) = self.leaves.pop().expect("pushed above");
            let end = again.into_iter().fold(self.state.clone(), State::meet);
            let next = start.clone().meet(end);
            if next == start {
                break;
            }
            start = next;
        }
        self.silent -= 1;
        self.state = start;
        self.leaves.push((vec![], vec![]));
        let out = body(self);
        let (breaks, _) = self.leaves.pop().expect("pushed above");
        let never = State { dead: true, ..State::default() };
        self.state = breaks.into_iter().fold(out.unwrap_or(never), State::meet);
    }

    fn arms(&mut self, e: &syn::ExprMatch) {
        self.value(&e.expr);
        let length = self.length_of(&e.expr);
        let start = self.state.clone();
        let mut end = State { dead: true, ..State::default() };
        let mut rest = start.clone();
        for arm in &e.arms {
            self.state = rest.clone();
            self.bind(&arm.pat);
            self.found(&arm.pat, &e.expr);
            if let (Some(p), Pat::Lit(k)) = (&length, &arm.pat) {
                if let Lit::Int(k) = &k.lit {
                    self.state.learn(&[Fact::Least(p.clone(), k.base10_parse().unwrap_or(0))]);
                }
            }
            if let Some((_, guard)) = &arm.guard {
                let (yes, no) = self.test(guard);
                self.state = yes;
                rest = rest.meet(no);
            }
            self.value(&arm.body);
            end = end.meet(std::mem::take(&mut self.state));
        }
        self.state = end;
    }

    /// An expression whose value is used: a place given as it is may be a `&mut` handed over.
    fn value(&mut self, expr: &Expr) {
        self.read(expr);
        self.handed(expr);
    }

    fn called(&mut self, name: &syn::Ident, args: &[&Expr]) {
        if self.silent > 0 {
            return;
        }
        let mut held = BTreeSet::new();
        let places: Vec<_> = args
            .iter()
            .map(|a| match plain(a) {
                Expr::Reference(e) => place(&e.expr),
                a => place(a),
            })
            .collect();
        for (at, arg) in args.iter().enumerate() {
            if let Some(p) = &places[at] {
                for (q, k) in self.state.least.iter().filter(|(q, _)| q.0.get(..p.0.len()) == Some(&p.0[..])) {
                    held.insert(Held::Least(at, q.0[p.0.len()..].to_vec(), *k));
                }
            }
            if let Expr::Reference(list) = plain(arg) {
                if let Expr::Array(list) = plain(&list.expr) {
                    held.insert(Held::Least(at, vec![], list.elems.len()));
                }
            }
            if let Some(k) = self.piece(arg) {
                held.insert(Held::Least(at, vec![], k));
            }
            if let Some(k) = literal(arg) {
                held.insert(Held::Under(at, k + 1));
            }
            if let Some(i) = ident(arg) {
                held.extend(self.state.most.get(&i).map(|k| Held::Most(at, *k)));
                held.extend(self.state.under.get(&i).map(|k| Held::Under(at, *k)));
                for (_, q) in self.state.below.iter().filter(|(j, _)| first_word(j) == i) {
                    for (to, p) in places.iter().enumerate() {
                        if let Some(p) = p.as_ref().filter(|p| q.0.get(..p.0.len()) == Some(&p.0[..])) {
                            held.insert(Held::Below(at, to, q.0[p.0.len()..].to_vec()));
                        }
                    }
                }
            }
        }
        let start = name.span().start();
        let called = self.calls.0.entry(name.to_string()).or_default();
        called.places.insert((start.line, start.column));
        if !self.state.dead {
            called.held = Some(match called.held.take() {
                Some(before) => shared(&before, &held),
                None => held,
            });
        }
    }

    fn handed(&mut self, expr: &Expr) {
        if let (Some(p), false) = (place(expr), matches!(plain(expr), Expr::Reference(_))) {
            self.state.changed(&p);
        }
    }

    fn written(&mut self, target: &Expr) {
        match place(target) {
            Some(p) => {
                self.state.changed(&p);
                if let [name] = p.0.as_slice() {
                    let shared = self.state.shared.contains(name);
                    self.state.renamed(name);
                    if shared && matches!(plain(target), Expr::Unary(_)) {
                        self.state.shared.insert(name.clone());
                    }
                }
            }
            None => match plain(target) {
                Expr::Index(e) => match place(&e.expr) {
                    Some(p) => self.state.changed_inside(&p),
                    None => self.state.clear(),
                },
                Expr::Infer(_) => {}
                Expr::Tuple(e) => e.elems.iter().for_each(|x| self.written(x)),
                Expr::Lit(_) | Expr::Array(_) | Expr::Macro(_) | Expr::Struct(_) | Expr::Call(_) => {}
                _ => self.state.clear(),
            },
        }
    }

    fn mac(&mut self, mac: &syn::Macro) {
        let name = mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
        let list = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone());
        match (name.as_str(), list) {
            ("panic" | "unreachable" | "todo" | "unimplemented", _) => self.state.dead = true,
            ("assert", Ok(list)) if !list.is_empty() => {
                let (yes, _) = self.test(&list[0]);
                self.state = yes;
            }
            ("write" | "writeln", Ok(list)) => {
                list.iter().for_each(|x| self.read(x));
                if let Some(out) = list.first() {
                    self.written(out);
                }
            }
            ("vec", Ok(list)) => list.iter().for_each(|x| self.value(x)),
            ("format" | "print" | "println" | "eprint" | "eprintln" | "assert_eq" | "assert_ne" | "debug_assert", Ok(list)) => {
                list.iter().for_each(|x| self.read(x));
            }
            ("matches", _) => {
                let first = |input: syn::parse::ParseStream| {
                    let e = input.parse::<Expr>()?;
                    input.parse::<proc_macro2::TokenStream>()?;
                    Ok(e)
                };
                match first.parse2(mac.tokens.clone()) {
                    Ok(e) => self.read(&e),
                    Err(_) => self.state.clear(),
                }
            }
            _ => self.state.clear(),
        }
    }

    fn bind(&mut self, pat: &Pat) {
        struct Names(Vec<String>, bool);
        impl<'a> Visit<'a> for Names {
            fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
                self.0.push(p.ident.to_string());
                self.1 |= p.by_ref.is_some() && p.mutability.is_some();
                syn::visit::visit_pat_ident(self, p);
            }
            fn visit_field_pat(&mut self, p: &'a syn::FieldPat) {
                syn::visit::visit_field_pat(self, p);
            }
        }
        let mut names = Names(vec![], false);
        names.visit_pat(pat);
        if names.1 {
            self.state.clear();
        }
        names.0.iter().for_each(|name| self.state.renamed(name));
    }

    fn block(&mut self, block: &Block) {
        let mut bound = vec![];
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(local) => {
                    bound.push(&local.pat);
                    self.local(local);
                }
                Stmt::Item(_) => {}
                Stmt::Expr(e, _) => self.value(e),
                Stmt::Macro(m) => self.mac(&m.mac),
            }
        }
        let dead = self.state.dead;
        bound.into_iter().for_each(|pat| self.bind(pat));
        self.state.dead = dead;
    }

    fn local(&mut self, local: &syn::Local) {
        let Some(init) = &local.init else {
            self.bind(&local.pat);
            return;
        };
        let pat = match &local.pat {
            Pat::Type(typed) => &*typed.pat,
            pat => pat,
        };
        let pairs: Vec<(&Pat, &Expr)> = match (pat, plain(&init.expr)) {
            (Pat::Tuple(names), Expr::Tuple(values)) if names.elems.len() == values.elems.len() => {
                names.elems.iter().zip(&values.elems).collect()
            }
            _ => vec![(pat, &*init.expr)],
        };
        let known: Vec<_> = pairs.iter().map(|(_, value)| self.about(value)).collect();
        self.value(&init.expr);
        if let Some((_, or)) = &init.diverge {
            let here = self.state.clone();
            self.value(or);
            self.state = here;
        }
        self.bind(&local.pat);
        self.found(&local.pat, &init.expr);
        for ((pat, value), (held, length)) in pairs.into_iter().zip(known) {
            if let Pat::Ident(name) = pat {
                self.name(name, value, held, length);
            }
        }
    }

    /// What is known of the length of a value and of its parts, and the place whose length it is.
    fn about(&self, value: &Expr) -> (Vec<(Vec<String>, usize)>, Option<Place>) {
        let source = match plain(value) {
            Expr::Reference(e) => place(&e.expr),
            e => place(e),
        };
        let held = source.map(|from| {
            let under = |p: &Place| p.0.get(..from.0.len()) == Some(&from.0[..]);
            let facts = self.state.least.iter().filter(|(p, _)| under(p));
            facts.map(|(p, k)| (p.0[from.0.len()..].to_vec(), *k)).collect()
        });
        (held.unwrap_or_default(), self.length_of(value))
    }

    fn name(&mut self, name: &syn::PatIdent, value: &Expr, held: Vec<(Vec<String>, usize)>, length: Option<Place>) {
        let ident = name.ident.to_string();
        for (rest, k) in held {
            let whole = std::iter::once(ident.clone()).chain(rest).collect();
            self.state.least.insert(Place(whole), k);
        }
        if let Some(k) = self.piece(value) {
            self.state.least.insert(Place(vec![ident.clone()]), k);
        }
        match plain(value) {
            Expr::Array(e) => {
                self.state.least.insert(Place(vec![ident.clone()]), e.elems.len());
            }
            Expr::Repeat(e) => {
                if let Some(k) = self.number(&e.len) {
                    self.state.least.insert(Place(vec![ident.clone()]), k);
                }
            }
            Expr::Macro(e) if e.mac.path.is_ident("vec") => {
                if let Ok(list) = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(e.mac.tokens.clone()) {
                    self.state.least.insert(Place(vec![ident.clone()]), list.len());
                } else if let Ok(Expr::Repeat(e)) = syn::parse_str::<Expr>(&format!("[{}]", e.mac.tokens)) {
                    if let Some(p) = self.length_of(&e.len).filter(|p| !p.names(&ident)) {
                        self.state.learn(&[Fact::Same(Place(vec![ident.clone()]), p)]);
                    }
                }
            }
            _ => {}
        }
        if name.mutability.is_some() {
            return;
        }
        if let Some(k) = length.as_ref().filter(|p| p.0.len() == 1).and_then(|p| self.state.most.get(&p.0[0]).copied()) {
            self.state.under.insert(ident.clone(), k + 1);
        }
        if let Some(p) = length.filter(|p| !p.names(&ident)) {
            self.state.length.insert(ident.clone(), p);
        }
        match plain(value) {
            Expr::Reference(e) if e.mutability.is_none() => {
                self.state.shared.insert(ident);
            }
            Expr::Try(e) => self.position(&ident, &e.expr),
            Expr::MethodCall(e) if self.lends.contains(&e.method.to_string()) => {
                self.state.shared.insert(ident);
            }
            _ => {}
        }
    }
}

/// What two calls both hold: a length at least the smaller, an index under the larger.
fn shared(one: &BTreeSet<Held>, other: &BTreeSet<Held>) -> BTreeSet<Held> {
    let mut both = BTreeSet::new();
    for held in one {
        match held {
            Held::Least(at, rest, k) => both.extend(other.iter().filter_map(|h| match h {
                Held::Least(a, r, l) if a == at && r == rest => Some(Held::Least(*at, rest.clone(), *k.min(l))),
                _ => None,
            })),
            Held::Under(at, k) => both.extend(other.iter().filter_map(|h| match h {
                Held::Under(a, l) if a == at => Some(Held::Under(*at, *k.max(l))),
                _ => None,
            })),
            Held::Most(at, k) => both.extend(other.iter().filter_map(|h| match h {
                Held::Most(a, l) if a == at => Some(Held::Most(*at, *k.max(l))),
                _ => None,
            })),
            Held::Below(..) => both.extend(other.get(held).cloned()),
        }
    }
    both
}

fn assigns(op: &BinOp) -> bool {
    use BinOp::*;
    matches!(
        op,
        AddAssign(_) | SubAssign(_) | MulAssign(_) | DivAssign(_) | RemAssign(_) | BitXorAssign(_) | BitAndAssign(_) | BitOrAssign(_)
            | ShlAssign(_) | ShrAssign(_)
    )
}

fn cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("cfg") && a.meta.require_list().is_ok_and(|l| l.tokens.to_string() == "test"))
}

struct Function {
    sig: syn::Signature,
    block: Block,
    /// Whether only the crate can call it, by its name.
    inner: bool,
}

#[derive(Default)]
struct Functions {
    names: BTreeMap<String, usize>,
    defined: BTreeMap<String, usize>,
    of_trait: bool,
    found: Vec<Function>,
    shared: BTreeSet<String>,
    exclusive: BTreeSet<String>,
    /// Names of the functions whose result holds no `&mut`, and of the others.
    lends: BTreeSet<String>,
    gives: BTreeSet<String>,
    /// The constants, by name; none for a value that is not written as a number.
    consts: BTreeMap<String, BTreeSet<Option<usize>>>,
}

/// The only value of each name.
fn single(consts: &BTreeMap<String, BTreeSet<Option<usize>>>) -> BTreeMap<String, usize> {
    let one = |values: &BTreeSet<Option<usize>>| if values.len() == 1 { *values.first()? } else { None };
    consts.iter().filter_map(|(name, values)| Some((name.clone(), one(values)?))).collect()
}

impl Functions {
    fn add(&mut self, sig: &syn::Signature, block: Option<&Block>, vis: Option<&syn::Visibility>) {
        *self.defined.entry(sig.ident.to_string()).or_default() += 1;
        let inner = !self.of_trait && vis.is_some_and(|vis| !matches!(vis, syn::Visibility::Public(_)));
        if let Some(FnArg::Receiver(this)) = sig.inputs.first() {
            let shared = this.reference.is_some() && this.mutability.is_none();
            let names = if shared { &mut self.shared } else { &mut self.exclusive };
            names.insert(sig.ident.to_string());
        }
        let lends = match &sig.output {
            syn::ReturnType::Default => true,
            syn::ReturnType::Type(_, kind) => {
                let text = kind.to_token_stream().to_string();
                let unknown = |word: &str| ["mut", "impl", "dyn", "Self"].contains(&word) || word.len() == 1;
                !text.split(|c: char| !(c.is_alphanumeric() || c == '_')).any(unknown)
            }
        };
        if lends { &mut self.lends } else { &mut self.gives }.insert(sig.ident.to_string());
        self.found.extend(block.map(|b| Function { sig: sig.clone(), block: b.clone(), inner }));
    }
}

impl<'a> Visit<'a> for Functions {
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if !cfg_test(&m.attrs) {
            syn::visit::visit_item_mod(self, m);
        }
    }
    fn visit_item_const(&mut self, c: &'a syn::ItemConst) {
        self.consts.entry(c.ident.to_string()).or_default().insert(literal(&c.expr));
        syn::visit::visit_item_const(self, c);
    }
    fn visit_const_param(&mut self, c: &'a syn::ConstParam) {
        self.consts.entry(c.ident.to_string()).or_default().insert(None);
        syn::visit::visit_const_param(self, c);
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        if !cfg_test(&f.attrs) {
            let of_trait = std::mem::replace(&mut self.of_trait, false);
            self.add(&f.sig, Some(&f.block), Some(&f.vis));
            syn::visit::visit_item_fn(self, f);
            self.of_trait = of_trait;
        }
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.add(&f.sig, Some(&f.block), Some(&f.vis));
        syn::visit::visit_impl_item_fn(self, f);
    }
    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        let of_trait = std::mem::replace(&mut self.of_trait, i.trait_.is_some());
        syn::visit::visit_item_impl(self, i);
        self.of_trait = of_trait;
    }
    fn visit_item_use(&mut self, _: &'a syn::ItemUse) {}
    fn visit_ident(&mut self, i: &'a syn::Ident) {
        *self.names.entry(i.to_string()).or_default() += 1;
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        fn count(tokens: proc_macro2::TokenStream, names: &mut BTreeMap<String, usize>) {
            for token in tokens {
                match token {
                    proc_macro2::TokenTree::Ident(i) => *names.entry(i.to_string()).or_default() += 1,
                    proc_macro2::TokenTree::Group(g) => count(g.stream(), names),
                    _ => {}
                }
            }
        }
        count(m.tokens.clone(), &mut self.names);
        syn::visit::visit_macro(self, m);
    }
    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        self.add(&f.sig, f.default.as_ref(), None);
        syn::visit::visit_trait_item_fn(self, f);
    }
}

/// The state at the start of a function: what its signature says, and what all its callers hold.
fn start(function: &Function, held: Option<&BTreeSet<Held>>) -> State {
    let mut state = State::default();
    let mut names = vec![];
    for input in &function.sig.inputs {
        let mut name = None;
        match input {
            FnArg::Receiver(this) => {
                name = Some("self".to_owned());
                if this.reference.is_some() && this.mutability.is_none() {
                    state.shared.insert("self".to_owned());
                }
            }
            FnArg::Typed(typed) => {
                if let Pat::Ident(ident) = &*typed.pat {
                    name = Some(ident.ident.to_string());
                    if let Type::Reference(kind) = &*typed.ty {
                        if kind.mutability.is_none() && ident.mutability.is_none() {
                            state.shared.insert(ident.ident.to_string());
                        }
                    }
                }
            }
        }
        names.push(name);
    }
    let whole = |at: &usize, rest: &[String]| {
        let name = names.get(*at).cloned().flatten()?;
        Some(Place(std::iter::once(name).chain(rest.iter().cloned()).collect()))
    };
    for held in held.into_iter().flatten() {
        // A name of the caller in an index means nothing here.
        let fact = match held {
            Held::Least(_, rest, _) | Held::Below(_, _, rest) if rest.iter().any(|part| part.starts_with('[')) => None,
            Held::Least(at, rest, k) => whole(at, rest).map(|p| Fact::Least(p, *k)),
            Held::Below(i, at, rest) => names.get(*i).cloned().flatten().zip(whole(at, rest)).map(|(i, p)| Fact::Below(i, p)),
            Held::Under(i, k) => names.get(*i).cloned().flatten().map(|i| Fact::Under(i, *k)),
            Held::Most(i, k) => names.get(*i).cloned().flatten().map(|i| Fact::Most(i, *k)),
        };
        state.learn(fact.as_slice());
    }
    state
}

/// The indices kept in their arrays, and the sums that fit with everything they hold.
#[derive(Default)]
struct Sites {
    indices: BTreeSet<(usize, usize)>,
    sums: BTreeSet<Span>,
}

/// The arithmetic of a function, floating point included.
#[derive(Default)]
struct Sums(Vec<Span>);

impl<'a> Visit<'a> for Sums {
    fn visit_expr(&mut self, expr: &'a Expr) {
        use BinOp::*;
        let counted = match expr {
            Expr::Binary(e) => {
                assigns(&e.op) || matches!(e.op, Add(_) | Sub(_) | Mul(_) | Div(_) | Rem(_) | Shl(_) | Shr(_))
            }
            Expr::Unary(e) => matches!(e.op, UnOp::Neg(_)),
            Expr::Macro(_) => true,
            _ => false,
        };
        if counted {
            self.0.push(span(expr));
        }
        syn::visit::visit_expr(self, expr);
    }
}

fn whole_sums(block: &Block, fit: &BTreeSet<Span>) -> Vec<Span> {
    let mut all = Sums::default();
    all.visit_block(block);
    let inside = |inner: &Span, outer: &Span| outer.0 <= inner.0 && inner.1 <= outer.1;
    fit.iter().filter(|outer| all.0.iter().filter(|s| inside(s, outer)).all(|s| fit.contains(s))).copied().collect()
}

/// The sites of each file, each function read again with what its callers held at the last reading.
/// Methods whose every definition here gives back a value without `&mut`: under a name that is not `mut`, it keeps its length. Those of the standard library that
/// give back a `&mut` are left out by their names.
fn lenders(all: &[Functions]) -> BTreeSet<String> {
    let given = |name: &String| all.iter().any(|f| f.gives.contains(name));
    let known = |name: &str| name == "insert" || name == "by_ref" || name.contains("mut") || name.starts_with("or_") || name.starts_with("get_or");
    all.iter().flat_map(|f| f.lends.iter().cloned()).filter(|name| !given(name) && !known(name)).collect()
}

fn sites(all: &[Functions], reads: &BTreeSet<String>) -> Vec<Sites> {
    let lends = lenders(all);
    let sum = |of: fn(&Functions) -> &BTreeMap<String, usize>, name: &str| -> usize {
        all.iter().map(|f| of(f).get(name).copied().unwrap_or(0)).sum()
    };
    let mut everywhere: BTreeMap<String, BTreeSet<Option<usize>>> = BTreeMap::new();
    for (name, values) in all.iter().flat_map(|f| &f.consts) {
        everywhere.entry(name.clone()).or_default().extend(values);
    }
    let mut known: BTreeMap<String, BTreeSet<Held>> = BTreeMap::new();
    let mut files = vec![];
    for _ in 0..4 {
        files.clear();
        let mut calls: BTreeMap<String, (usize, Option<BTreeSet<Held>>)> = BTreeMap::new();
        for functions in all {
            let mut kept = Sites::default();
            let mut consts = everywhere.clone();
            consts.extend(functions.consts.clone());
            let consts = single(&consts);
            let mut here = Calls::default();
            for function in &functions.found {
                let held = known.get(&function.sig.ident.to_string()).filter(|_| function.inner);
                let state = start(function, held);
                let calls = std::mem::take(&mut here);
                let mut reader = Reader { reads, lends: &lends, consts: &consts, state, sites: BTreeSet::new(), silent: 0, leaves: vec![], returns: vec![], calls, sums: BTreeSet::new() };
                reader.block(&function.block);
                kept.indices.extend(reader.sites);
                kept.sums.extend(whole_sums(&function.block, &reader.sums));
                here = reader.calls;
            }
            files.push(kept);
            for (name, called) in here.0 {
                let total = calls.entry(name).or_default();
                total.0 += called.places.len();
                total.1 = match (total.1.take(), called.held) {
                    (Some(one), Some(other)) => Some(shared(&one, &other)),
                    (one, other) => one.or(other),
                };
            }
        }
        known = calls
            .into_iter()
            .filter(|(name, (count, _))| sum(|f| &f.defined, name) == 1 && sum(|f| &f.names, name) == count + 1)
            .filter_map(|(name, (_, held))| Some((name, held?)))
            .collect();
    }
    files
}

fn walk(folder: &Path, files: &mut Vec<std::path::PathBuf>) {
    for entry in std::fs::read_dir(folder).expect("a folder of src/").flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, files);
        } else if path.ends_with("tests.rs") {
        } else if path.extension().is_some_and(|e| e == "rs") {
            files.push(path);
        }
    }
}

fn known_reads(all: &[Functions]) -> BTreeSet<String> {
    let mut reads: BTreeSet<String> = all.iter().flat_map(|f| f.shared.iter().cloned()).collect();
    for name in all.iter().flat_map(|f| f.exclusive.iter().map(String::as_str)).chain(CHANGES.split_whitespace()) {
        reads.remove(name);
    }
    reads.extend(READS.split_whitespace().map(str::to_owned));
    reads
}

fn parse(text: &str) -> Functions {
    let mut functions = Functions::default();
    functions.visit_file(&syn::parse_file(text).expect("Rust that compiles"));
    functions
}

fn main() {
    let work = || {
        let root = std::path::PathBuf::from(std::env::args().nth(1).unwrap_or(".".into()));
        let mut files = vec![];
        walk(&root.join("src"), &mut files);
        files.sort();
        let all: Vec<_> = files.iter().map(|f| parse(&std::fs::read_to_string(f).expect("a text"))).collect();
        let reads = known_reads(&all);
        for (file, kept) in files.iter().zip(sites(&all, &reads)) {
            let file = file.strip_prefix(&root).unwrap_or(file).display();
            for (line, column) in kept.indices {
                println!("{file}:{line}:{column}");
            }
            for (first, last) in kept.sums {
                println!("{file}:{}:{}:{}:{}", first.0, first.1, last.0, last.1);
            }
        }
    };
    std::thread::Builder::new().stack_size(256 << 20).spawn(work).expect("a thread").join().expect("no panic");
}

#[cfg(test)]
mod tests;
