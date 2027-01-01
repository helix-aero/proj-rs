//! Finds the indices that a test of the length, just before, keeps in their array, and the sums that cannot overflow for the same
//! reason: an array has at most `isize::MAX` places, so two indices or lengths, or one and a small number, add up to a `usize`.
//!
//! A text can also be cut where `find` found a piece of it, or after the beginning that `starts_with` recognised.
//!
//! `cargo run --release --bin guards -- <repository>` prints `file:index:line:column:line:column`, first and last, of each index, and
//! `file:sum:line:column:line:column` of each sum. A place is a variable with fields
//! and indices (`steps[prev].params`). What a test says of the length of a place is forgotten at the first thing that could
//! change it: an assignment, `&mut`, a call that is not known to only read, a move, a macro that does not parse. Loops are
//! read again until nothing more is forgotten.
//!
//! What every caller of a function holds of its arguments is known at its start, when the function is the only one of its name, is not
//! `pub`, is of no trait, and is named nowhere but in calls read here.
//!
//! A length also comes from a type: an array of a known size, a slice that is lent and cannot be given another length, a constant, a
//! field whose name has one type in the whole crate. A field of that name in a type of another crate would be taken for it.
//! What `position`, `get` or `find` gives in an `Option` is followed to where the `Option` is opened, and what an iterator counts to the
//! closure that reads it. An addition of `usize` is taken to stop the program when it overflows; those that can are counted apart.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use quote::ToTokens;
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{BinOp, Block, Expr, FnArg, Lit, Pat, RangeLimits, Stmt, Token, Type, UnOp};

mod shapes;

use shapes::{constant, only, Shape, Table};

const READS: &str = "len is_empty iter first last get clone cloned copied to_owned to_string to_vec as_str as_slice as_bytes \
    as_ref as_deref starts_with ends_with contains contains_key eq ne cmp partial_cmp chars bytes char_indices trim split \
    split_whitespace lines find rfind position windows chunks chunks_exact is_some is_none is_ok is_err eq_ignore_ascii_case \
    to_ascii_lowercase to_ascii_uppercase to_lowercase to_uppercase strip_prefix strip_suffix split_once binary_search \
    split_first split_last split_at keys values is_finite is_nan abs min max";
const KEEPS_LENGTH: &str = "swap reverse sort sort_by sort_by_key sort_unstable sort_unstable_by sort_unstable_by_key iter_mut \
    chunks_mut chunks_exact_mut fill copy_from_slice clone_from_slice get_mut first_mut last_mut split_at_mut rotate_left \
    rotate_right";
/// What changes a list and puts nothing new in it.
const FEWER: &str = "into_iter pop remove drain truncate retain clear sort sort_unstable reverse dedup swap swap_remove";
/// What changes a list and never makes it shorter.
const GROWS: &str = "insert extend extend_from_slice";
/// What an `Option` of a number does without changing it.
const COPIES: &str = "map and_then filter is_some_and is_none_or map_or map_or_else unwrap_or unwrap_or_else ok_or ok_or_else or copied expect \
    unwrap";
const CHANGES: &str = "push pop insert remove drain clear truncate retain append extend resize split_off swap_remove dedup take \
    replace extend_from_slice push_str resize_with splice set next clone_from as_mut entry read read_exact read_to_end \
    read_to_string read_line read_until write write_all write_str write_char write_fmt flush dedup_by dedup_by_key extend_from_within \
    retain_mut extract_if pop_if pop_front pop_back push_front push_back pop_first pop_last insert_str insert_many as_mut_slice \
    as_deref_mut get_or_insert get_or_insert_with take_if nth advance by_ref next_back next_if next_if_eq make_ascii_lowercase \
    make_ascii_uppercase fill_with split_first_mut split_last_mut values_mut borrow_mut select_nth_unstable sort_by_cached_key \
    split_off_first split_off_last shrink_to shrink_to_fit reserve consume seek";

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
    /// Places where a text can be cut, and the piece of it that is there, written there or empty.
    cuts: BTreeMap<(String, Place), String>,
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
    /// The type of a name, as it is written, and the names that are never given another list.
    shapes: BTreeMap<String, Shape>,
    steady: BTreeSet<String>,
    /// Names that hold a number, and those of a reference to one.
    numbers: BTreeSet<String>,
    views: BTreeSet<String>,
    /// The value of a name, when the compiler knows it.
    values: BTreeMap<String, usize>,
    /// Every length a place can have.
    among: BTreeMap<Place, BTreeSet<usize>>,
    /// At most the length of a place.
    upto: BTreeSet<(String, Place)>,
    /// The last index of a place.
    last: BTreeMap<String, Place>,
    /// Not less than the length of a place.
    over: BTreeSet<(String, Place)>,
    /// Numbers that count what is in memory.
    counted: BTreeSet<String>,
    /// Beginnings of a range not after its end.
    order: BTreeSet<(String, String)>,
    /// What an `Option` holds when it holds something; `None` when it holds nothing yet.
    options: BTreeMap<String, Option<BTreeSet<Inner>>>,
    /// The lists that each number of a list is an index of; `None` while it is empty.
    elements: BTreeMap<String, Option<BTreeSet<Inner>>>,
    /// The places looked at since a promise was made on them: the one that changes is taken out.
    watches: BTreeSet<(usize, Place)>,
    /// What a `bool` says when it is true, and when it is false.
    flags: BTreeMap<String, (Vec<Fact>, Vec<Fact>)>,
    /// A text that ends with a letter.
    tails: BTreeSet<(Place, char)>,
    /// The names bound in the function that are written like a constant.
    capitals: BTreeSet<String>,
}

/// What the number in an `Option` is.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Inner {
    /// With this much added, below the length of a place.
    Below(usize, Place),
    /// Where a text can be cut: the beginning of a piece of it, written there or empty.
    Cut(Place, String),
    /// Under a number.
    Under(usize),
    /// A number minus this much.
    Back(String, usize),
}

impl Inner {
    fn place(&self) -> Option<&Place> {
        match self {
            Inner::Below(_, p) | Inner::Cut(p, _) => Some(p),
            Inner::Under(_) | Inner::Back(..) => None,
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
enum Fact {
    Least(Place, usize),
    Below(String, Place),
    Under(String, usize),
    From(String, usize),
    Most(String, usize),
    Cut(String, Place, String),
    Head(Place, String, Option<usize>),
    Same(Place, Place),
    Among(Place, BTreeSet<usize>),
    Not(Place, usize),
    Unlike(String, usize),
    Before(String, Place),
    Upto(String, Place),
    Over(String, Place),
    Counted(String),
    Tail(Place, char),
}

impl Fact {
    fn places(&self) -> Vec<&Place> {
        match self {
            Fact::Least(p, _) | Fact::Below(_, p) | Fact::Cut(_, p, _) | Fact::Head(p, ..) | Fact::Among(p, _) | Fact::Not(p, _) => vec![p],
            Fact::Before(_, p) | Fact::Upto(_, p) | Fact::Over(_, p) | Fact::Tail(p, _) => vec![p],
            Fact::Same(p, q) => vec![p, q],
            Fact::Under(..) | Fact::From(..) | Fact::Most(..) | Fact::Unlike(..) | Fact::Counted(_) => vec![],
        }
    }

    /// The names, apart from its places, that a fact is about.
    fn words(&self) -> Vec<String> {
        match self {
            Fact::Below(i, _) | Fact::Under(i, _) | Fact::From(i, _) | Fact::Most(i, _) | Fact::Cut(i, ..) => vec![first_word(i).to_owned()],
            Fact::Unlike(i, _) | Fact::Before(i, _) | Fact::Upto(i, _) | Fact::Over(i, _) | Fact::Counted(i) => vec![first_word(i).to_owned()],
            Fact::Head(_, text, _) => {
                let words = text.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty());
                words.map(str::to_owned).collect()
            }
            _ => vec![],
        }
    }

    fn names(&self, ident: &str) -> bool {
        let named = match self {
            Fact::Below(i, _) | Fact::Under(i, _) | Fact::From(i, _) | Fact::Most(i, _) | Fact::Cut(i, ..) => first_word(i) == ident,
            Fact::Unlike(i, _) | Fact::Before(i, _) | Fact::Upto(i, _) | Fact::Over(i, _) | Fact::Counted(i) => first_word(i) == ident,
            Fact::Head(_, text, _) => has_word(text, ident),
            Fact::Least(..) | Fact::Same(..) | Fact::Among(..) | Fact::Not(..) | Fact::Tail(..) => false,
        };
        named || self.places().iter().any(|p| p.names(ident))
    }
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
                Fact::Among(place, lengths) => {
                    let held = self.among.entry(place.clone()).or_insert_with(|| lengths.clone());
                    held.retain(|n| lengths.contains(n));
                    let k = held.first().copied().unwrap_or(0);
                    self.learn(&[Fact::Least(place, k)]);
                }
                Fact::Not(place, k) => {
                    if let Some(held) = self.among.get_mut(&place) {
                        held.remove(&k);
                        let k = held.first().copied().unwrap_or(0);
                        self.learn(&[Fact::Least(place, k)]);
                    }
                }
                // `i < k` and `i != k - 1`, or `i >= k` and `i != k`. Only an index, or a number with a beginning, is not negative.
                Fact::Unlike(ident, k) => {
                    if let Some(held) = self.under.get_mut(&ident) {
                        *held = if *held == k + 1 { k } else { *held };
                    }
                    let index = self.numbers.contains(&ident) || self.below.iter().any(|(i, _)| *i == ident);
                    let from = self.from.get(&ident).copied().or(index.then_some(0));
                    if from == Some(k) {
                        self.from.insert(ident, k + 1);
                    }
                }
                Fact::Before(ident, place) => {
                    if self.below.contains(&(ident.clone(), place.clone())) {
                        self.learn(&[Fact::Below(format!("{ident}+1"), place)]);
                    }
                }
                Fact::Upto(ident, place) => {
                    match ident.split_once('+').and_then(|(i, k)| Some((i, k.parse::<usize>().ok()?))) {
                        Some((i, 1)) => self.learn(&[Fact::Below(i.to_owned(), place.clone())]),
                        Some((i, k)) if k > 1 => self.learn(&[Fact::Below(format!("{i}+{}", k - 1), place.clone())]),
                        _ => {}
                    }
                    self.upto.insert((ident, place));
                }
                Fact::Over(ident, place) => {
                    self.over.insert((ident, place));
                }
                Fact::Counted(ident) => {
                    self.counted.insert(ident);
                }
                Fact::Tail(place, letter) => {
                    self.tails.insert((place, letter));
                }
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
                    if let Some(k) = k {
                        self.heads.insert((place.clone(), format!("#{k}")), Some(k));
                        self.learn(&[Fact::Least(place.clone(), k)]);
                    }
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
            cuts: self.cuts.iter().filter_map(|(c, k)| Some((c.clone(), if other.cuts.get(c)? == k { k.clone() } else { String::new() }))).collect(),
            heads: self.heads.into_iter().filter(|(h, _)| other.heads.contains_key(h)).collect(),
            same: self.same.intersection(&other.same).cloned().collect(),
            under: self.under.iter().filter_map(|(i, k)| Some((i.clone(), *k.max(other.under.get(i)?)))).collect(),
            from: self.from.iter().filter_map(|(i, k)| Some((i.clone(), *k.min(other.from.get(i)?)))).collect(),
            length: self.length.into_iter().filter(|(i, p)| other.length.get(i) == Some(p)).collect(),
            most: self.most.iter().filter_map(|(i, k)| Some((i.clone(), *k.max(other.most.get(i)?)))).collect(),
            shared: self.shared.intersection(&other.shared).cloned().collect(),
            shapes: self.shapes.into_iter().filter(|(i, s)| other.shapes.get(i) == Some(s)).collect(),
            steady: self.steady.intersection(&other.steady).cloned().collect(),
            numbers: self.numbers.intersection(&other.numbers).cloned().collect(),
            views: self.views.intersection(&other.views).cloned().collect(),
            values: self.values.into_iter().filter(|(i, k)| other.values.get(i) == Some(k)).collect(),
            among: self.among.iter().filter_map(|(p, n)| Some((p.clone(), n.union(other.among.get(p)?).copied().collect()))).collect(),
            upto: self.upto.intersection(&other.upto).cloned().collect(),
            last: self.last.into_iter().filter(|(i, p)| other.last.get(i) == Some(p)).collect(),
            over: self.over.intersection(&other.over).cloned().collect(),
            counted: self.counted.intersection(&other.counted).cloned().collect(),
            order: self.order.intersection(&other.order).cloned().collect(),
            options: self.options.into_iter().filter_map(|(i, held)| Some((i.clone(), either(held, other.options.get(&i)?)))).collect(),
            elements: self.elements.into_iter().filter_map(|(i, held)| Some((i.clone(), either(held, other.elements.get(&i)?)))).collect(),
            watches: self.watches.intersection(&other.watches).cloned().collect(),
            flags: self.flags.into_iter().filter(|(i, f)| other.flags.get(i) == Some(f)).collect(),
            tails: self.tails.intersection(&other.tails).cloned().collect(),
            capitals: self.capitals,
        }
    }

    fn forget_places(&mut self, gone: impl Fn(&Place) -> bool) {
        self.least.retain(|p, _| !gone(p));
        self.below.retain(|(_, p)| !gone(p));
        self.length.retain(|_, p| !gone(p));
        self.cuts.retain(|(_, p), _| !gone(p));
        self.heads.retain(|(p, _), _| !gone(p));
        self.same.retain(|(p, q)| !gone(p) && !gone(q));
        self.among.retain(|p, _| !gone(p));
        self.upto.retain(|(_, p)| !gone(p));
        self.over.retain(|(_, p)| !gone(p));
        self.last.retain(|_, p| !gone(p));
        self.tails.retain(|(p, _)| !gone(p));
        self.watches.retain(|(_, p)| !gone(p));
        let of = |inner: &Inner| inner.place().is_some_and(&gone);
        self.options.values_mut().chain(self.elements.values_mut()).flatten().for_each(|held| held.retain(|inner| !of(inner)));
        self.flags.retain(|_, (yes, no)| !yes.iter().chain(no.iter()).flat_map(Fact::places).any(&gone));
    }

    fn changed(&mut self, place: &Place) {
        if place.0[0].starts_with(char::is_uppercase) && !place.0[0].contains(char::is_lowercase) && !self.capitals.contains(&place.0[0]) {
            // The name of a constant.
            return;
        }
        if place.0.len() == 1 && self.numbers.contains(&place.0[0]) {
            // A number is copied; `&mut` and `=` are read elsewhere.
            return;
        }
        if place.0.len() == 1 && self.steady.contains(&place.0[0]) {
            self.changed_inside(place);
            return;
        }
        self.most.remove(&place.0[0]);
        self.options.remove(&place.0[0]);
        self.elements.remove(&place.0[0]);
        self.flags.remove(&place.0[0]);
        if !self.shared.contains(&place.0[0]) {
            self.forget_places(|p| place.holds(p));
            self.heads.retain(|(_, text), _| !has_word(text, &place.0[0]));
            self.forget_pieces(&place.0[0]);
            self.flags.retain(|_, (yes, no)| !yes.iter().chain(no.iter()).any(|f| matches!(f, Fact::Head(_, text, _) if has_word(text, &place.0[0]))));
        }
    }

    /// A piece known by the name of a text that changes is no longer known.
    fn forget_pieces(&mut self, ident: &str) {
        let gone = |piece: &String| piece.starts_with('\0') && has_word(piece, ident);
        self.cuts.values_mut().filter(|piece| gone(piece)).for_each(String::clear);
        for held in self.options.values_mut().flatten() {
            *held = std::mem::take(held).into_iter().map(|i| match i {
                Inner::Cut(p, piece) if gone(&piece) => Inner::Cut(p, String::new()),
                i => i,
            }).collect();
        }
    }

    fn changed_inside(&mut self, place: &Place) {
        self.elements.remove(&place.0[0]);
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
        self.shapes.remove(ident);
        self.steady.remove(ident);
        self.numbers.remove(ident);
        self.views.remove(ident);
        self.values.remove(ident);
        self.last.remove(ident);
        self.options.remove(ident);
        self.elements.remove(ident);
        self.flags.remove(ident);
        let back = |inner: &Inner| matches!(inner, Inner::Back(i, _) if i == ident);
        self.options.values_mut().chain(self.elements.values_mut()).flatten().for_each(|held| held.retain(|inner| !back(inner)));
        self.flags.retain(|_, (yes, no)| !yes.iter().chain(no.iter()).any(|f| f.names(ident)));
        self.upto.retain(|(i, _)| first_word(i) != ident);
        self.over.retain(|(i, _)| i != ident);
        self.counted.remove(ident);
        self.order.retain(|(i, j)| first_word(i) != ident && j != ident);
        self.below.retain(|(i, _)| first_word(i) != ident);
        self.cuts.retain(|(i, _), _| i != ident);
        self.heads.retain(|(_, text), _| !has_word(text, ident));
        self.forget_pieces(ident);
        self.forget_places(|p| p.names(ident));
    }

    fn clear(&mut self) {
        let capitals = std::mem::take(&mut self.capitals);
        *self = State { dead: self.dead, capitals, ..State::default() };
    }
}

/// What two `Option`s both hold.
fn either(one: Option<BTreeSet<Inner>>, other: &Option<BTreeSet<Inner>>) -> Option<BTreeSet<Inner>> {
    match (one, other) {
        (None, other) => other.clone(),
        (one, None) => one,
        (Some(one), Some(other)) => Some(one.intersection(other).cloned().collect()),
    }
}

fn plain(expr: &Expr) -> &Expr {
    match expr {
        Expr::Paren(e) => plain(&e.expr),
        Expr::Group(e) => plain(&e.expr),
        _ => expr,
    }
}

fn plain_ref(expr: &Expr) -> &Expr {
    match plain(expr) {
        Expr::Reference(e) => plain_ref(&e.expr),
        e => e,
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

/// The lengths a pattern names, each written as it is.
fn lengths(pat: &Pat) -> Option<BTreeSet<usize>> {
    let number = |e: &Lit| match e {
        Lit::Int(n) => n.base10_parse::<usize>().ok(),
        _ => None,
    };
    match pat {
        Pat::Lit(k) => number(&k.lit).map(|k| BTreeSet::from([k])),
        Pat::Paren(p) => lengths(&p.pat),
        Pat::Ident(p) => lengths(&p.subpat.as_ref()?.1),
        Pat::Or(all) => all.cases.iter().map(lengths).try_fold(BTreeSet::new(), |mut all, one| {
            all.extend(one?);
            Some(all)
        }),
        Pat::Range(range) => match (range.start.as_deref().and_then(literal), range.end.as_deref().and_then(literal), &range.limits) {
            (Some(a), Some(b), RangeLimits::Closed(_)) if b < 64 => Some((a..=b).collect()),
            _ => None,
        },
        _ => None,
    }
}

/// `['a', 'b']`: one of these letters, each of one byte.
fn ascii_letters(expr: &Expr) -> bool {
    matches!(plain(expr), Expr::Array(e) if !e.elems.is_empty() && e.elems.iter().all(|e| written_text(e).is_some_and(|c| c.len() == 1)))
}

/// The text of `text.to_ascii_lowercase()`.
fn in_lower_case(expr: &Expr) -> Option<Place> {
    let Expr::MethodCall(e) = plain(expr) else { return None };
    place(&e.receiver).filter(|_| e.method == "to_ascii_lowercase" || e.method == "to_ascii_uppercase")
}

/// The text whose first letter `text.chars().next()` is.
fn first_letter(expr: &Expr) -> Option<Place> {
    let Expr::MethodCall(next) = plain(expr) else { return None };
    let Expr::MethodCall(chars) = plain(&next.receiver) else { return None };
    place(&chars.receiver).filter(|_| next.method == "next" && chars.method == "chars")
}

/// The bytes of the letter a pattern names, when each that it names has as many.
fn letter_size(pat: &Pat) -> Option<usize> {
    match pat {
        Pat::Lit(c) => match &c.lit {
            Lit::Char(c) => Some(c.value().len_utf8()),
            _ => None,
        },
        Pat::Or(all) => {
            let sizes = all.cases.iter().map(letter_size).collect::<Option<BTreeSet<_>>>()?;
            sizes.first().copied().filter(|_| sizes.len() == 1)
        }
        _ => None,
    }
}

/// The name a pattern gives to the whole value, or to what it refers to.
fn only_name(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(p) if p.subpat.is_none() => Some(p.ident.to_string()),
        Pat::Reference(p) => only_name(&p.pat),
        Pat::Type(p) => only_name(&p.pat),
        Pat::Paren(p) => only_name(&p.pat),
        _ => None,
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
    table: &'a Table,
    /// The functions that look for a place in one of their arguments, and which.
    finders: &'a BTreeMap<String, usize>,
    /// The arguments that every function of a name takes as a slice.
    slices: &'a BTreeMap<String, BTreeSet<usize>>,
    /// The functions that give one of a few numbers, and a number they are all under.
    choices: &'a BTreeMap<String, usize>,
    /// The function read, where the calls of a closure are counted.
    body: &'a Block,
    sig: &'a syn::Signature,
    /// The names that the function binds anywhere, and those that its file takes from outside the crate.
    bound: BTreeSet<String>,
    foreign: &'a BTreeSet<String>,
    /// Methods that look at a list, and that a type of the crate has too, with `&mut self`.
    of_lists: &'a BTreeSet<String>,
    /// Whether every `len` of the crate is a `usize`.
    counts: bool,
    /// Whether `find` is only that of the standard library.
    finds: bool,
    /// Whether the function has a `#[cfg]`.
    cfgs: bool,
    state: State,
    /// What the closure read next knows of its input.
    given: Option<Given>,
    sites: BTreeSet<Span>,
    silent: usize,
    leaves: Vec<(Vec<State>, Vec<State>)>,
    returns: Vec<State>,
    calls: Calls,
    sums: BTreeSet<Span>,
    /// The last name given to a watch.
    watching: usize,
}

/// What an `Option` says when it holds something: of what it holds, and besides.
#[derive(Clone, Default, Debug)]
struct Promise {
    /// What its places are watched under.
    id: usize,
    inner: Option<BTreeSet<Inner>>,
    besides: Vec<Fact>,
    /// What a `filter` asked of the value, named `_`.
    own: Vec<Fact>,
    /// Whether the value is lent, or given, without `&mut`.
    lent: bool,
}

/// What a closure knows of its input: what an `Option` promised, what an iterator counts, and the names of references to numbers.
#[derive(Clone, Default)]
struct Given {
    promise: Promise,
    known: Vec<(String, Option<(usize, Place)>, Fact)>,
    views: Vec<String>,
}

/// What is known of a value for the name it is given to.
struct Hint {
    /// What its places are watched under.
    id: usize,
    /// Of `value?`.
    tried: Option<Promise>,
    promise: Promise,
    copied: Vec<Fact>,
    /// Of a list of numbers.
    elements: Option<Option<BTreeSet<Inner>>>,
    order: Option<String>,
    /// The list whose last index it is, and whether that list is known to have one.
    last: Option<(bool, Place)>,
    flag: (Vec<Fact>, Vec<Fact>),
    value: Option<usize>,
}

/// What is known of the length of a value.
struct About {
    /// What its places are watched under.
    id: usize,
    /// The least length of each of its parts.
    held: Vec<(Vec<String>, usize)>,
    /// A place of the same length.
    same: Option<Place>,
    /// The place whose length the value is.
    length: Option<Place>,
}

/// The name in `[i]` or `[i+1]`.
fn index_name(part: &str) -> Option<String> {
    let name = part.strip_prefix('[')?.split(['+', '-', ']']).next()?;
    name.starts_with(|c: char| !c.is_ascii_digit()).then(|| name.to_owned())
}

/// Whether an expression gives a name another value, and whether it may change one in any way.
struct Changes<'a> {
    reads: &'a BTreeSet<String>,
    assigns: bool,
    any: bool,
}

impl<'a> Visit<'a> for Changes<'_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        self.assigns |= matches!(e, Expr::Assign(_)) || matches!(e, Expr::Binary(b) if assigns(&b.op));
        self.any |= match e {
            Expr::Reference(e) => e.mutability.is_some(),
            Expr::MethodCall(e) => {
                let name = e.method.to_string();
                !self.reads.contains(&name) && !["checked_", "saturating_", "wrapping_"].iter().any(|of_number| name.starts_with(of_number))
            }
            Expr::Macro(_) | Expr::Unsafe(_) => true,
            _ => false,
        };
        syn::visit::visit_expr(self, e);
    }
}

/// Where a closure is named in a function, and the numbers it is called with.
struct Uses<'a> {
    name: &'a str,
    calls: Vec<Vec<Option<usize>>>,
    named: usize,
}

impl<'a> Visit<'a> for Uses<'_> {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if ident(&e.func).is_some_and(|f| f == self.name) {
            self.calls.push(e.args.iter().map(literal).collect());
        }
        syn::visit::visit_expr_call(self, e);
    }
    fn visit_ident(&mut self, i: &'a syn::Ident) {
        self.named += usize::from(i == self.name);
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.named += m.tokens.to_string().matches(self.name).count();
    }
}

/// The names bound in a function, and the types that the closures among them give back.
struct Lets<'a> {
    name: &'a str,
    all: usize,
    closures: Vec<syn::ReturnType>,
}

impl<'a> Visit<'a> for Lets<'_> {
    fn visit_local(&mut self, local: &'a syn::Local) {
        if let (Pat::Ident(name), Some(Expr::Closure(closure))) = (&local.pat, local.init.as_ref().map(|init| plain(&init.expr))) {
            if name.ident == self.name {
                self.closures.push(closure.output.clone());
            }
        }
        syn::visit::visit_local(self, local);
    }
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.all += usize::from(p.ident == self.name);
        syn::visit::visit_pat_ident(self, p);
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.all += usize::from(f.sig.ident == self.name);
        syn::visit::visit_item_fn(self, f);
    }
}

/// The text whose beginning `text.chars().take_while(_).collect()` is.
fn beginning(expr: &Expr) -> Option<Place> {
    let called = |expr: &Expr, name: &str| match plain(expr) {
        Expr::MethodCall(e) if e.method == name => Some((*e.receiver).clone()),
        _ => None,
    };
    place(&called(&called(&called(expr, "collect")?, "take_while")?, "chars")?)
}

/// The names that a pattern binds, and whether it lends one with `ref mut`.
struct Names(Vec<String>, bool);

impl<'a> Visit<'a> for Names {
    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        self.0.push(p.ident.to_string());
        self.1 |= p.by_ref.is_some() && p.mutability.is_some();
        syn::visit::visit_pat_ident(self, p);
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.0.push(f.sig.ident.to_string());
        syn::visit::visit_item_fn(self, f);
    }
}

fn names_in(pat: &Pat) -> Names {
    let mut names = Names(vec![], false);
    names.visit_pat(pat);
    names
}

fn bound_in(visit: impl FnOnce(&mut Names)) -> Vec<String> {
    let mut names = Names(vec![], false);
    visit(&mut names);
    names.0.sort();
    names.0.dedup();
    names.0
}

fn bound(pat: &Pat) -> Vec<String> {
    names_in(pat).0
}

/// The name of each place of a list that a loop goes through without changing it: what it is lent keeps its length.
fn lent_by(pat: &Pat, over: &Expr) -> Option<String> {
    let steady = |pat: &Pat| match pat {
        Pat::Ident(p) if p.mutability.is_none() && p.by_ref.is_none() && p.subpat.is_none() => Some(p.ident.to_string()),
        _ => None,
    };
    let list = |e: &Expr| match plain(e) {
        Expr::Reference(e) => e.mutability.is_none() && place(&e.expr).is_some(),
        Expr::MethodCall(e) => e.method == "iter" && e.args.is_empty() && place(&e.receiver).is_some(),
        _ => false,
    };
    match (pat, plain(over)) {
        (pat, over) if list(over) => steady(pat),
        (Pat::Tuple(pair), Expr::MethodCall(e)) if pair.elems.len() == 2 && e.method == "enumerate" && list(&e.receiver) => steady(&pair.elems[1]),
        _ => None,
    }
}

/// Whether an iterator goes through what is in memory, and gives no more than it finds there.
fn in_memory(iter: &Expr) -> bool {
    let Expr::MethodCall(e) = plain(iter) else { return false };
    match e.method.to_string().as_str() {
        "iter" | "iter_mut" | "chars" | "bytes" | "char_indices" | "lines" | "split_whitespace" => e.args.is_empty(),
        "windows" | "chunks" | "chunks_exact" | "split" => e.args.len() == 1,
        "map" | "filter" | "filter_map" | "skip" | "take" | "rev" | "copied" | "cloned" | "inspect" | "zip" | "step_by" => in_memory(&e.receiver),
        _ => false,
    }
}

/// The list that `p.iter().map(_).collect()` has one value for each place of, and whether it is still there.
fn same_length(expr: &Expr) -> Option<(Place, bool)> {
    let Expr::MethodCall(e) = plain(expr) else { return None };
    let mut iter = plain(&e.receiver);
    if e.method != "collect" {
        return None;
    }
    loop {
        let Expr::MethodCall(e) = iter else { return None };
        match e.method.to_string().as_str() {
            "map" | "copied" | "cloned" | "rev" | "enumerate" | "inspect" => iter = plain(&e.receiver),
            "iter" | "into_iter" => return place(&e.receiver).map(|p| (p, e.method == "iter")),
            _ => return None,
        }
    }
}

fn empty_list(call: &syn::ExprCall) -> bool {
    let name = call.func.to_token_stream().to_string();
    name == "Vec :: new" || name == "Vec :: with_capacity"
}

/// `x` of `usize::try_from(x)`.
fn tried_from(call: &syn::ExprCall) -> Option<&Expr> {
    let named = call.func.to_token_stream().to_string() == "usize :: try_from";
    call.args.first().filter(|_| named && call.args.len() == 1)
}

/// What is in a `Result` or an `Option`.
fn within(ty: &Type) -> Option<&Type> {
    let Type::Path(path) = ty else { return None };
    let last = path.path.segments.last().filter(|last| last.ident == "Result" || last.ident == "Option")?;
    let syn::PathArguments::AngleBracketed(list) = &last.arguments else { return None };
    match list.args.first()? {
        syn::GenericArgument::Type(ty) => Some(ty),
        _ => None,
    }
}

fn is_count(ty: &Type) -> bool {
    matches!(ty, Type::Path(t) if t.path.is_ident("usize"))
}

/// First and last line and column.
type Span = ((usize, usize), (usize, usize));

fn span(expr: &Expr) -> Span {
    whole(expr.span())
}

fn whole(span: proc_macro2::Span) -> Span {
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
    /// What an `Option` holds is below the length of a part of another.
    Inside(usize, usize, Vec<String>),
    /// An argument with so much added is below the length of a part of another.
    Below(usize, usize, usize, Vec<String>),
    Under(usize, usize),
    From(usize, usize),
    Most(usize, usize),
}

impl Reader<'_> {
    /// A number written as it is, or by the name of a constant.
    fn number(&self, expr: &Expr) -> Option<usize> {
        constant(expr, &|name| {
            let global = || self.table.numbers.get(name).filter(|_| !name.contains(char::is_lowercase) && !self.bound.contains(name));
            self.state.values.get(name).or_else(global).copied()
        })
    }

    fn is_number(&self, name: &str) -> bool {
        let state = &self.state;
        state.numbers.contains(name) || state.under.contains_key(name) || state.below.iter().any(|(i, _)| i == name)
    }

    fn shape(&self, place: &Place) -> Option<Shape> {
        let index = |part: &&String| part.starts_with('[');
        let bare = |part: &String| part[1..part.len() - 1].to_owned();
        let counted = |name: &str| name.contains(['+', '-']) || name.parse::<usize>().is_ok() || self.is_number(name);
        let first = &place.0[0];
        let known = first.contains(char::is_lowercase) || self.state.shapes.contains_key(first) || !self.bound.contains(first);
        (known && place.0.iter().filter(index).all(|part| counted(&bare(part)))).then(|| self.table.shape(&self.state.shapes, place)).flatten()
    }

    /// The shape of the value of an expression, when it is a place, or a text seen as bytes.
    fn shape_of(&self, expr: &Expr) -> Option<Shape> {
        match plain(expr) {
            Expr::Reference(e) if e.mutability.is_some() && matches!(plain(&e.expr), Expr::Path(_) | Expr::Field(_) | Expr::Index(_)) => {
                self.shape_of(&e.expr).map(Shape::lent)
            }
            Expr::Reference(e) => self.shape_of(&e.expr),
            Expr::MethodCall(e) if e.method == "as_bytes" && e.args.is_empty() => Some(Shape::Slice(Box::new(Shape::Other))),
            Expr::MethodCall(e) if e.method == "as_slice" && e.args.is_empty() => self.shape_of(&e.receiver),
            Expr::Array(e) => Some(Shape::Array(e.elems.len(), Box::new(Shape::Other))),
            Expr::Repeat(e) => Some(match self.number(&e.len) {
                Some(n) => Shape::Array(n, Box::new(Shape::Other)),
                None => Shape::Slice(Box::new(Shape::Other)),
            }),
            Expr::Call(e) if empty_list(e) => Some(Shape::Vector(Box::new(Shape::Other))),
            Expr::Call(e) => self.output(&ident(&e.func)?).map(|(shape, _)| shape),
            Expr::Try(e) => match plain(&e.expr) {
                Expr::Call(e) => self.output(&ident(&e.func)?)?.1,
                _ => None,
            },
            Expr::Macro(e) if e.mac.path.is_ident("vec") => Some(Shape::Vector(Box::new(Shape::Other))),
            e => self.shape(&place(e)?),
        }
    }

    /// The type a function gives back, and the type in the `Result` or `Option` it gives back: a closure named here, or the only
    /// function of the crate of that name.
    fn output(&self, name: &str) -> Option<(Shape, Option<Shape>)> {
        let mut named = Lets { name, all: 0, closures: vec![] };
        self.sig.inputs.iter().for_each(|input| named.visit_fn_arg(input));
        named.visit_block(self.body);
        match (named.all, named.closures.as_slice()) {
            (0, _) => self.table.outputs.get(name).filter(|_| self.is_of_crate(name)).cloned(),
            (1, [syn::ReturnType::Type(_, ty)]) => {
                let of = |ty: &Type| Shape::of(ty, &|n| self.number(n));
                Some((of(ty), within(ty).map(of)))
            }
            _ => None,
        }
    }

    /// Whether an expression assigns, and whether it may change something.
    fn changes(&self, expr: &Expr) -> (bool, bool) {
        let mut seen = Changes { reads: self.reads, assigns: false, any: false };
        seen.visit_expr(expr);
        (seen.assigns, seen.assigns || seen.any)
    }

    /// Whether a function called by its name alone is one of the crate.
    fn is_of_crate(&self, name: &str) -> bool {
        !self.bound.contains(name) && !self.foreign.contains(name)
    }

    fn is_list(&self, expr: &Expr) -> bool {
        self.shape_of(expr).is_some_and(|shape| shape.is_list())
    }

    /// Whether the bytes of a text are seen under the place of the text: what begins them may end inside a letter.
    fn is_cut_as_bytes(&self, expr: &Expr) -> bool {
        self.is_list(expr) && !place(expr).and_then(|p| self.shape(&p)).is_some_and(|shape| shape.is_list())
    }

    /// The places a place has at least, by what is known of it or by its type.
    fn least(&self, place: &Place) -> usize {
        let typed = match self.shape(place) {
            Some(Shape::Array(n, _)) => n,
            _ => 0,
        };
        self.state.least.get(place).copied().unwrap_or(0).max(typed)
    }

    /// `i`, for `*i` too when `i` is a reference to a number that nobody can change.
    fn seen<'e>(&self, expr: &'e Expr) -> &'e Expr {
        match plain(expr) {
            Expr::Unary(e) if matches!(e.op, UnOp::Deref(_)) && ident(&e.expr).is_some_and(|i| self.state.views.contains(&i)) => plain(&e.expr),
            e => e,
        }
    }

    /// A number that an index is always under.
    fn upper(&self, expr: &Expr) -> Option<usize> {
        if let Some(k) = self.number(expr) {
            return k.checked_add(1);
        }
        match self.seen(expr) {
            Expr::Binary(e) => match e.op {
                BinOp::Add(_) => self.upper(&e.left)?.checked_add(self.number(&e.right)?),
                BinOp::BitAnd(_) => [&e.right, &e.left].into_iter().find_map(|k| self.number(k))?.checked_add(1),
                BinOp::Rem(_) => self.number(&e.right).filter(|k| *k > 0),
                BinOp::Sub(_) => {
                    let (i, k) = (ident(&e.left)?, self.number(&e.right)?);
                    self.state.from.get(&i).filter(|from| **from >= k)?;
                    self.state.under.get(&i)?.checked_sub(k)
                }
                _ => None,
            },
            // `i as usize`, or `(i + k) as usize`, of a number that is not negative.
            Expr::Cast(e) if e.ty.to_token_stream().to_string() == "usize" => {
                let (i, k) = match plain(&e.expr) {
                    Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => (ident(&b.left)?, self.number(&b.right)?),
                    e => (ident(e)?, 0),
                };
                self.state.from.get(&i)?;
                self.state.under.get(&i)?.checked_add(k)
            }
            // Counted from a signed number, or 0.
            Expr::MethodCall(e) if e.method == "unwrap_or" && e.args.len() == 1 => {
                let Expr::Call(from) = plain(&e.receiver) else { return None };
                Some(self.upper(tried_from(from)?)?.max(self.number(&e.args[0])?.checked_add(1)?))
            }
            Expr::Try(e) => {
                let Expr::MethodCall(e) = plain(&e.expr) else { return None };
                let Expr::Call(from) = plain(&e.receiver).clone() else { return None };
                if e.method == "ok" && e.args.is_empty() { self.upper(tried_from(&from)?) } else { None }
            }
            e => {
                let i = ident(e)?;
                let lists = self.state.below.iter().filter(|(j, _)| *j == i).map(|(_, p)| p);
                let sizes = lists.filter_map(|p| match (self.state.among.get(p).and_then(|n| n.last()), self.shape(p)) {
                    (Some(n), _) => Some(*n),
                    (None, Some(Shape::Array(n, _))) => Some(n),
                    _ => None,
                });
                sizes.chain(self.state.under.get(&i).copied()).min()
            }
        }
    }

    /// A number under which both ends of an `if` stay, each with what its side says.
    fn upper_of_either(&mut self, e: &syn::ExprIf) -> Option<usize> {
        let alone = |block: &Block| match block.stmts.as_slice() {
            [Stmt::Expr(e, None)] => Some(e.clone()),
            _ => None,
        };
        let Expr::Block(or) = plain(&e.else_branch.as_ref()?.1) else { return None };
        let (then, or) = (alone(&e.then_branch)?, alone(&or.block)?);
        let (before, returns, leaves) = (self.state.clone(), self.returns.len(), std::mem::take(&mut self.leaves));
        self.silent += 1;
        let (yes, no) = self.test(&e.cond);
        self.silent -= 1;
        self.state = yes;
        let then = self.upper(&then);
        self.state = no;
        let or = self.upper(&or);
        self.state = before;
        self.returns.truncate(returns);
        self.leaves = leaves;
        Some(then?.max(or?))
    }

    /// Whether a number is at most the length of a list.
    fn reaches(&self, expr: &Expr, list: &Place) -> bool {
        let least = self.least(list);
        if self.upper(expr).is_some_and(|k| k <= least + 1) || self.length_of(expr).as_ref() == Some(list) {
            return true;
        }
        let known = |i: String| {
            let before = match i.split_once('+').and_then(|(i, k)| Some((i, k.parse::<usize>().ok()?))) {
                Some((i, 1)) => i.to_owned(),
                Some((i, k)) => format!("{i}+{}", k - 1),
                None => i.clone(),
            };
            self.state.below.contains(&(before, list.clone())) || self.state.upto.contains(&(i, list.clone()))
        };
        match self.seen(expr) {
            Expr::MethodCall(e) if e.method == "min" && e.args.len() == 1 => self.reaches(&e.receiver, list) || self.reaches(&e.args[0], list),
            Expr::MethodCall(e) if e.method == "saturating_sub" => self.reaches(&e.receiver, list),
            Expr::Binary(e) if matches!(e.op, BinOp::Sub(_)) && self.length_of(&e.left).as_ref() == Some(list) => {
                self.number(&e.right).is_some_and(|k| k <= least) || self.reaches(&e.right, list)
            }
            e => term(e).is_some_and(known),
        }
    }

    /// Whether one end of a range is not after the other, both in the list, or in the text when it can be cut at both.
    fn ordered(&self, start: &Expr, end: &Expr, list: &Place) -> bool {
        if let (Some(a), Some(b)) = (self.number(start), self.number(end)) {
            return a <= b;
        }
        if self.number(start) == Some(0) {
            return true;
        }
        let (first, next) = (term(start), term(end));
        if let (Some(a), Some(b)) = (&first, &next) {
            let parts = |t: &String| t.split_once('+').map_or((t.clone(), 0), |(i, k)| (i.to_owned(), k.parse::<usize>().unwrap_or(0)));
            let ((i, j), (k, l)) = (parts(a), parts(b));
            return (i == k && j <= l) || self.state.order.contains(&(a.clone(), b.clone()));
        }
        if self.length_of(end).as_ref() == Some(list) {
            return true;
        }
        let Expr::Binary(e) = plain(end) else { return false };
        let back = self.number(&e.right).filter(|_| matches!(e.op, BinOp::Sub(_)) && self.length_of(&e.left).as_ref() == Some(list));
        back.zip(self.number(start)).is_some_and(|(back, k)| back.checked_add(k).is_some_and(|n| n <= self.least(list)))
    }

    /// Whether a range of a list stays in it.
    fn slice(&self, list: &Place, range: &syn::ExprRange) -> bool {
        match (&range.start, &range.end, &range.limits) {
            (None, None, _) => true,
            (Some(start), None, _) => self.reaches(start, list),
            (None, Some(end), RangeLimits::HalfOpen(_)) => self.reaches(end, list),
            (Some(start), Some(end), RangeLimits::HalfOpen(_)) => {
                self.reaches(start, list) && self.reaches(end, list) && self.ordered(start, end, list)
            }
            _ => false,
        }
    }

    /// The facts on what `Some` of an expression says. Each place in them is watched: what is read next forgets it if it changes.
    fn promise(&mut self, expr: &Expr) -> Promise {
        let lent = matches!(plain(expr), Expr::MethodCall(e) if self.lends.contains(&e.method.to_string()));
        let promise = Promise { id: self.fresh(), inner: self.inner(expr), besides: self.besides(expr), own: self.own(expr), lent };
        let id = promise.id;
        self.watch_all(id, &promise.besides);
        for inner in promise.inner.iter().flatten() {
            inner.place().into_iter().for_each(|p| self.watch(id, p));
            if let Inner::Back(i, _) = inner {
                self.watch(id, &Place(vec![i.clone()]));
            }
        }
        promise
    }

    /// A name for what is watched from here on.
    fn fresh(&mut self) -> usize {
        self.watching += 1;
        self.watching
    }

    fn watch(&mut self, id: usize, place: &Place) {
        self.state.watches.insert((id, place.clone()));
    }

    fn watch_all(&mut self, id: usize, facts: &[Fact]) {
        for fact in facts {
            fact.places().into_iter().for_each(|p| self.watch(id, p));
            fact.words().iter().for_each(|w| self.watch(id, &Place(vec![w.clone()])));
        }
    }

    /// The facts whose places and names are as they were when they were watched.
    fn still(&self, id: usize, facts: Vec<Fact>) -> Vec<Fact> {
        let named = |i: &String| self.watched(id, &Place(vec![i.clone()]));
        facts.into_iter().filter(|f| f.words().iter().all(named) && f.places().into_iter().all(|p| self.watched(id, p))).collect()
    }

    fn watched(&self, id: usize, place: &Place) -> bool {
        self.state.watches.contains(&(id, place.clone()))
    }

    fn done(&mut self, id: usize) {
        self.state.watches.retain(|(watch, _)| *watch != id);
    }

    /// What is left of a promise once its expression is read.
    fn settle(&self, promise: Promise) -> Promise {
        let holds = |inner: &Inner| match inner {
            Inner::Back(i, _) => self.watched(promise.id, &Place(vec![i.clone()])),
            inner => inner.place().is_none_or(|p| self.watched(promise.id, p)),
        };
        Promise {
            id: promise.id,
            besides: self.still(promise.id, promise.besides),
            own: promise.own,
            lent: promise.lent,
            inner: promise.inner.map(|held| held.into_iter().filter(holds).collect()),
        }
    }

    /// What the number in an `Option` is; `None` for the `Option` that holds nothing.
    fn inner(&self, expr: &Expr) -> Option<BTreeSet<Inner>> {
        let nothing = || Some(BTreeSet::new());
        match plain(expr) {
            Expr::Path(e) if e.path.is_ident("None") => None,
            Expr::Path(_) => match ident(expr).and_then(|i| self.state.options.get(&i)) {
                Some(held) => held.clone(),
                None => nothing(),
            },
            Expr::Call(e) if e.args.len() == 1 && ident(&e.func).is_some_and(|f| f == "Some") => self.inner_of(&e.args[0]),
            Expr::MethodCall(e) if ["copied", "cloned"].contains(&e.method.to_string().as_str()) => match plain(&e.receiver) {
                Expr::MethodCall(one) if ["first", "last", "get"].contains(&one.method.to_string().as_str()) => self.element(&one.receiver),
                _ => self.inner(&e.receiver),
            },
            Expr::Call(e) if ident(&e.func).is_some_and(|f| self.choices.contains_key(&f) && self.is_of_crate(&f)) => {
                Some(BTreeSet::from([Inner::Under(self.choices[&ident(&e.func).unwrap_or_default()])]))
            }
            Expr::Call(e) => {
                let finder = ident(&e.func).filter(|f| self.is_of_crate(f)).and_then(|f| self.finders.get(&f).copied());
                let list = finder.and_then(|at| e.args.get(at)).and_then(|list| match plain(list) {
                    Expr::Reference(list) => place(&list.expr),
                    list => place(list),
                });
                Some(list.map(|p| Inner::Below(0, p)).into_iter().collect())
            }
            Expr::MethodCall(e) => match e.method.to_string().as_str() {
                "filter" | "copied" | "cloned" | "inspect" => self.inner(&e.receiver),
                "or" if e.args.len() == 1 => either(self.inner(&e.receiver), &self.inner(&e.args[0])),
                "find" | "rfind" => {
                    let text = |e: &Expr| matches!(plain(e), Expr::MethodCall(m) if m.method == "as_str" && place(&m.receiver).is_some());
                    let named = |e: &Expr| place(e).map(|_| ()).or(text(e).then_some(())).map(|_| format!("\0{}", plain_ref(e).to_token_stream()));
                    let piece = e.args.first().and_then(|e| written_text(e).or_else(|| named(e))).unwrap_or_default();
                    Some(place(&e.receiver).map(|p| Inner::Cut(p, piece)).into_iter().collect())
                }
                "position" | "rposition" => Some(self.source(&e.receiver).into_iter().collect()),
                "checked_sub" if e.args.len() == 1 => {
                    let (Some(i), Some(k)) = (ident(&e.receiver), literal(&e.args[0])) else { return nothing() };
                    Some(BTreeSet::from([Inner::Back(i, k)]).into_iter().filter(|_| k < 64).collect())
                }
                _ => nothing(),
            },
            _ => nothing(),
        }
    }

    /// What a number is.
    fn inner_of(&self, number: &Expr) -> Option<BTreeSet<Inner>> {
        let Some(name) = ident(self.seen(number)) else { return self.element_at(number) };
        let below = self.state.below.iter().filter(|(i, _)| first_word(i) == name);
        let more = |i: &str| i.split_once('+').map_or(0, |(_, k)| k.parse().unwrap_or(0));
        let below = below.map(|(i, p)| Inner::Below(more(i), p.clone()));
        let cuts = self.state.cuts.iter().filter(|((i, _), _)| *i == name).map(|((_, p), piece)| Inner::Cut(p.clone(), piece.clone()));
        Some(below.chain(cuts).chain(self.upper(number).map(Inner::Under)).collect())
    }

    /// What a place of a list of numbers is, each of its numbers being that.
    fn element(&self, list: &Expr) -> Option<BTreeSet<Inner>> {
        let held = ident(list).and_then(|i| self.state.elements.get(&i));
        held.cloned().unwrap_or_else(|| Some(BTreeSet::new()))
    }

    fn element_at(&self, number: &Expr) -> Option<BTreeSet<Inner>> {
        match plain(number) {
            Expr::Index(e) if !matches!(plain(&e.index), Expr::Range(_)) => self.element(&e.expr),
            _ => Some(self.upper(number).map(Inner::Under).into_iter().collect()),
        }
    }

    /// The list whose places an iterator counts, one by one from the first.
    fn source(&self, iter: &Expr) -> Option<Inner> {
        let Expr::MethodCall(e) = plain(iter) else { return None };
        match e.method.to_string().as_str() {
            "iter" | "iter_mut" if e.args.is_empty() => place(&e.receiver).map(|p| Inner::Below(0, p)),
            "enumerate" => self.source(&e.receiver),
            "windows" if e.args.len() == 1 => {
                let size = self.number(&e.args[0]).filter(|n| (1..64).contains(n))?;
                place(&e.receiver).map(|p| Inner::Below(size - 1, p))
            }
            _ => None,
        }
    }

    /// What holds besides when an `Option` holds something.
    fn besides(&self, expr: &Expr) -> Vec<Fact> {
        let Expr::MethodCall(e) = plain(expr) else { return vec![] };
        let (name, of) = (e.method.to_string(), place(&e.receiver));
        match (name.as_str(), of) {
            ("first" | "last" | "split_first" | "split_last" | "first_mut" | "last_mut", Some(p)) if e.args.is_empty() => vec![Fact::Least(p, 1)],
            ("get" | "get_mut", Some(p)) if e.args.len() == 1 => match plain(&e.args[0]) {
                Expr::Range(range) if self.is_cut_as_bytes(&e.receiver) => {
                    let end = range.end.as_deref().and_then(literal).filter(|_| range.start.is_none() && matches!(range.limits, RangeLimits::HalfOpen(_)));
                    end.map(|k| Fact::Least(p, k)).into_iter().collect()
                }
                // A text begins with the piece that is cut from its beginning.
                Expr::Range(range) if range.start.is_none() && matches!(range.limits, RangeLimits::HalfOpen(_)) => match range.end.as_deref().map(plain) {
                    Some(Expr::MethodCall(m)) if m.method == "len" && m.args.is_empty() => {
                        vec![Fact::Head(p, m.receiver.to_token_stream().to_string(), None)]
                    }
                    Some(end) => literal(end).map(|k| Fact::Head(p, format!("#{k}"), Some(k))).into_iter().collect(),
                    None => vec![],
                },
                index if self.is_list(&e.receiver) => match (literal(index), term(index)) {
                    (Some(k), _) if k < usize::MAX => vec![Fact::Least(p, k + 1)],
                    (_, Some(i)) if self.is_number(first_word(&i)) => vec![Fact::Below(i, p)],
                    _ => vec![],
                },
                _ => vec![],
            },
            ("strip_prefix", Some(p)) if e.args.len() == 1 => self.says(&Expr::MethodCall(syn::ExprMethodCall {
                method: syn::Ident::new("starts_with", e.method.span()),
                ..e.clone()
            })).0.into_iter().filter(|fact| matches!(fact, Fact::Head(q, ..) if *q == p)).collect(),
            ("checked_sub", _) if e.args.len() == 1 => match (ident(&e.receiver), literal(&e.args[0])) {
                // A signed number can be negative and have this much taken from it.
                (Some(i), Some(k)) if self.state.numbers.contains(&i) || self.state.below.iter().any(|(j, _)| *j == i) => vec![Fact::From(i, k)],
                _ => vec![],
            },
            ("filter" | "copied" | "cloned" | "map" | "and_then" | "inspect" | "as_ref" | "as_deref", None) => self.besides(&e.receiver),
            _ => vec![],
        }
    }

    /// What each `filter` on the way asked of a value, which has the name `_`.
    fn own(&self, expr: &Expr) -> Vec<Fact> {
        let Expr::MethodCall(e) = plain(expr) else { return vec![] };
        let mut facts = match e.method.to_string().as_str() {
            "filter" | "copied" | "cloned" | "inspect" => self.own(&e.receiver),
            _ => return vec![],
        };
        let (true, Some(Expr::Closure(asked))) = (e.method == "filter", e.args.first()) else { return facts };
        let Some(name) = asked.inputs.first().and_then(only_name) else { return facts };
        let asked = self.says(&asked.body).0.into_iter();
        facts.extend(asked.filter_map(|fact| {
            let of = |p: &Place| (p.0[0] == name).then(|| Place(std::iter::once("_".to_owned()).chain(p.0[1..].iter().cloned()).collect()));
            match fact {
                Fact::Least(p, k) => Some(Fact::Least(of(&p)?, k)),
                Fact::Among(p, n) => Some(Fact::Among(of(&p)?, n)),
                _ => None,
            }
        }));
        facts
    }

    /// Gives a name what was promised of it.
    fn given(&mut self, name: &str, promise: &Promise) {
        let me = Place(vec![name.to_owned()]);
        for fact in &promise.own {
            let of = |p: &Place| Place(std::iter::once(name.to_owned()).chain(p.0[1..].iter().cloned()).collect());
            match fact {
                Fact::Least(p, k) => self.state.learn(&[Fact::Least(of(p), *k)]),
                Fact::Among(p, n) => self.state.learn(&[Fact::Among(of(p), n.clone())]),
                _ => {}
            }
        }
        for inner in promise.inner.iter().flatten() {
            let fact = match inner {
                Inner::Below(0, p) => Fact::Below(name.to_owned(), p.clone()),
                Inner::Below(k, p) => Fact::Below(format!("{name}+{k}"), p.clone()),
                Inner::Cut(p, piece) => {
                    // `find` of an iterator gives a value of any type: only a text is asked for a text, or is found where nobody can
                    // change it.
                    let written = !piece.is_empty() && (!piece.starts_with('\0') || piece.ends_with(". as_str ()"));
                    if self.finds && (written || self.state.shared.contains(&p.0[0])) {
                        self.state.learn(&[Fact::Counted(name.to_owned())]);
                    }
                    Fact::Cut(name.to_owned(), p.clone(), piece.clone())
                }
                Inner::Under(k) => Fact::Under(name.to_owned(), *k),
                Inner::Back(i, k) => {
                    let term = if *k > 0 { format!("{name}+{k}") } else { name.to_owned() };
                    let below = self.state.below.iter().filter(|(j, p)| j == i && i != name && !p.names(name));
                    let below: Vec<_> = below.map(|(_, p)| Fact::Below(term.clone(), p.clone())).collect();
                    self.state.learn(&below);
                    continue;
                }
            };
            if !fact.places().iter().any(|p| p.names(name) || **p == me) {
                self.state.learn(&[fact]);
            }
        }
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
        let only = |k: usize, p: &Place| Fact::Among(p.clone(), BTreeSet::from([k]));
        if let (Some(p), Some(k)) = (self.length_of(left), self.number(right)) {
            let at_least = |k: usize| vec![Fact::Least(p.clone(), k)];
            return match op {
                BinOp::Eq(_) if k == 0 => (vec![], at_least(1)),
                BinOp::Ne(_) if k == 0 => (at_least(1), vec![]),
                BinOp::Eq(_) => (vec![only(k, &p)], vec![Fact::Not(p.clone(), k)]),
                BinOp::Ne(_) => (vec![Fact::Not(p.clone(), k)], vec![only(k, &p)]),
                BinOp::Ge(_) => (at_least(k), vec![]),
                BinOp::Lt(_) => (vec![], at_least(k)),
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
                BinOp::Lt(_) => (vec![Fact::Below(i.clone(), p.clone())], vec![Fact::Over(i, p)]),
                BinOp::Ge(_) => (vec![Fact::Over(i.clone(), p.clone())], vec![Fact::Below(i, p)]),
                BinOp::Le(_) => (vec![Fact::Upto(i.clone(), p.clone())], vec![Fact::Over(i, p)]),
                BinOp::Gt(_) => (vec![Fact::Over(i.clone(), p.clone())], vec![Fact::Upto(i, p)]),
                BinOp::Eq(_) => (vec![Fact::Upto(i, p)], vec![]),
                BinOp::Ne(_) => (vec![], vec![Fact::Upto(i, p)]),
                _ => (vec![], vec![]),
            };
        }
        if let (Some(i), Some(p)) = (ident(left), ident(right).and_then(|j| self.state.last.get(&j))) {
            match op {
                BinOp::Ne(_) => return (vec![Fact::Before(i, p.clone())], vec![]),
                BinOp::Eq(_) => return (vec![], vec![Fact::Before(i, p.clone())]),
                _ => {}
            }
        }
        let some = |e: &Expr| matches!(plain(e), Expr::Call(c) if ident(&c.func).is_some_and(|f| f == "Some"));
        let quiet = |e: &Expr| matches!(plain(e), Expr::Call(c) if !c.args.to_token_stream().to_string().contains(['(', '{', '!']));
        if matches!(op, BinOp::Eq(_)) && some(right) && quiet(right) {
            return (self.besides(left), vec![]);
        }
        if let (Some(i), Some(k)) = (ident(self.seen(left)), self.number(right)) {
            return match op {
                BinOp::Lt(_) => (vec![Fact::Under(i.clone(), k)], vec![Fact::From(i, k)]),
                BinOp::Ge(_) => (vec![Fact::From(i.clone(), k)], vec![Fact::Under(i, k)]),
                BinOp::Le(_) => (vec![Fact::Under(i.clone(), k + 1)], vec![Fact::From(i, k + 1)]),
                BinOp::Gt(_) => (vec![Fact::From(i.clone(), k + 1)], vec![Fact::Under(i, k + 1)]),
                BinOp::Eq(_) => (vec![Fact::Under(i.clone(), k + 1), Fact::From(i.clone(), k)], vec![Fact::Unlike(i, k)]),
                BinOp::Ne(_) => (vec![Fact::Unlike(i.clone(), k)], vec![Fact::Under(i.clone(), k + 1), Fact::From(i, k)]),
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
                let openings = self.openings(&e.pat, &e.expr);
                self.value(&e.expr);
                let no = self.state.clone();
                self.bind(&e.pat);
                self.opened(openings);
                (self.state.clone(), no)
            }
            e => {
                let (then, or) = self.says(e);
                let id = self.fresh();
                self.watch_all(id, &then);
                self.watch_all(id, &or);
                self.read(e);
                let (then, or) = (self.still(id, then), self.still(id, or));
                self.done(id);
                let (mut yes, mut no) = (self.state.clone(), self.state.clone());
                yes.learn(&then);
                no.learn(&or);
                (yes, no)
            }
        }
    }

    /// What holds when a test is true, and when it is false.
    fn says(&self, expr: &Expr) -> (Vec<Fact>, Vec<Fact>) {
        let nothing = || (vec![], vec![]);
        match plain(expr) {
            Expr::Block(e) if e.label.is_none() => match e.block.stmts.as_slice() {
                [Stmt::Expr(e, None)] => self.says(e),
                _ => nothing(),
            },
            Expr::Unary(e) if matches!(e.op, UnOp::Not(_)) => {
                let (yes, no) = self.says(&e.expr);
                (no, yes)
            }
            Expr::Binary(e) if matches!(e.op, BinOp::And(_)) => {
                let (mut yes, more) = (self.says(&e.left).0, self.says(&e.right).0);
                yes.extend(more);
                (yes, vec![])
            }
            Expr::Binary(e) if matches!(e.op, BinOp::Or(_)) => {
                let (mut no, more) = (self.says(&e.left).1, self.says(&e.right).1);
                no.extend(more);
                (vec![], no)
            }
            Expr::Binary(b) => self.compare(&b.left, &b.op, &b.right),
            Expr::Path(_) => ident(expr).and_then(|i| self.state.flags.get(&i).cloned()).unwrap_or_default(),
            Expr::Macro(m) if m.mac.path.is_ident("matches") => {
                let asked = |input: syn::parse::ParseStream| {
                    let e = input.parse::<Expr>()?;
                    input.parse::<Token![,]>()?;
                    let pat = Pat::parse_multi_with_leading_vert(input)?;
                    input.parse::<proc_macro2::TokenStream>()?;
                    Ok((e, pat))
                };
                let Ok((e, pat)) = asked.parse2(m.mac.tokens.clone()) else { return nothing() };
                (self.length_of(&e).zip(lengths(&pat)).map(|(p, n)| Fact::Among(p, n)).into_iter().collect(), vec![])
            }
            Expr::MethodCall(m) => {
                let of = place(&m.receiver);
                match (m.method.to_string().as_str(), m.args.first()) {
                    ("is_empty", None) => (vec![], of.map(|p| Fact::Least(p, 1)).into_iter().collect()),
                    ("starts_with", Some(head)) if in_lower_case(&m.receiver).is_some() => {
                        // A letter keeps its bytes when only the ASCII letters change.
                        let length = written_text(head).filter(|text| text.is_ascii()).map(|text| text.len());
                        let head = in_lower_case(&m.receiver).zip(length).map(|(p, k)| Fact::Head(p, format!("#{k}"), Some(k)));
                        (head.into_iter().collect(), vec![])
                    }
                    ("starts_with", Some(_)) if self.is_cut_as_bytes(&m.receiver) => nothing(),
                    ("starts_with", Some(head)) => {
                        let text = head.to_token_stream().to_string();
                        let length = written_text(head).map(|text| text.len()).or(ascii_letters(head).then_some(1));
                        (of.map(|p| Fact::Head(p, text, length)).into_iter().collect(), vec![])
                    }
                    ("ends_with", Some(tail)) => {
                        let letter = written_text(tail).and_then(|text| text.chars().last());
                        (of.zip(letter).map(|(p, c)| Fact::Tail(p, c)).into_iter().collect(), vec![])
                    }
                    ("is_some" | "is_some_and", _) => (self.besides(&m.receiver), vec![]),
                    ("is_none", _) => (vec![], self.besides(&m.receiver)),
                    ("contains", Some(held)) => match (plain(&m.receiver), plain(held)) {
                        (Expr::Range(range), Expr::Reference(x)) => (self.in_range(range, &x.expr), vec![]),
                        _ => nothing(),
                    },
                    _ => nothing(),
                }
            }
            _ => nothing(),
        }
    }

    /// `(a..b).contains(&x)`, of a number or of a length.
    fn in_range(&self, range: &syn::ExprRange, x: &Expr) -> Vec<Fact> {
        let from = range.start.as_ref().and_then(|start| self.number(start));
        if let Some(p) = self.length_of(x) {
            return from.map(|k| Fact::Least(p, k)).into_iter().collect();
        }
        let Some(i) = ident(x) else { return vec![] };
        let end = range.end.as_ref().and_then(|end| self.number(end));
        let under = match range.limits {
            RangeLimits::HalfOpen(_) => end,
            RangeLimits::Closed(_) => end.and_then(|k| k.checked_add(1)),
        };
        from.map(|k| Fact::From(i.clone(), k)).into_iter().chain(under.map(|k| Fact::Under(i, k))).collect()
    }

    /// What each part of a pattern opens, before the value is read: an `Option`, or a list of at least so many places.
    fn openings<'p>(&mut self, pat: &'p Pat, expr: &Expr) -> Vec<(&'p Pat, Promise)> {
        match (pat, plain(expr)) {
            (Pat::Tuple(pats), Expr::Tuple(values)) if pats.elems.len() == values.elems.len() => {
                // What one value changes, the next ones do not find as it is now.
                let as_now = values.elems.iter().position(|value| self.changes(value).1).map_or(values.elems.len(), |at| at + 1);
                pats.elems.iter().zip(&values.elems).take(as_now).flat_map(|(pat, value)| self.openings(pat, value)).collect()
            }
            (Pat::TupleStruct(some), _) if some.path.is_ident("Some") && some.elems.len() == 1 => {
                let mut promise = self.promise(expr);
                let first = first_letter(expr).zip(letter_size(&some.elems[0]));
                let first: Vec<_> = first.map(|(p, k)| Fact::Head(p, format!("#{k}"), Some(k))).into_iter().collect();
                self.watch_all(promise.id, &first);
                promise.besides.extend(first);
                vec![(&some.elems[0], promise)]
            }
            (Pat::Reference(pat), _) => self.openings(&pat.pat, expr),
            (Pat::Paren(pat), _) => self.openings(&pat.pat, expr),
            (Pat::Slice(slice), _) => {
                let rest = |pat: &&Pat| matches!(pat, Pat::Rest(_)) || matches!(pat, Pat::Ident(i) if i.subpat.as_ref().is_some_and(|(_, p)| matches!(**p, Pat::Rest(_))));
                let least = slice.elems.iter().filter(|pat| !rest(pat)).count();
                let besides: Vec<_> = place(expr).map(|p| Fact::Least(p, least)).into_iter().collect();
                let id = self.fresh();
                self.watch_all(id, &besides);
                vec![(pat, Promise { id, inner: Some(BTreeSet::new()), besides, ..Promise::default() })]
            }
            _ => vec![],
        }
    }

    /// Once the pattern is bound: what its names hide is forgotten, so what is still watched is what it was.
    fn opened(&mut self, openings: Vec<(&Pat, Promise)>) {
        let settled: Vec<_> = openings.into_iter().map(|(pat, promise)| (pat, self.settle(promise))).collect();
        for (_, promise) in &settled {
            self.state.learn(&promise.besides);
            self.done(promise.id);
        }
        for (pat, promise) in settled {
            if let Some(name) = only_name(pat) {
                self.given(&name, &promise);
            }
            if let (true, Pat::Ident(name)) = (promise.lent, pat) {
                if name.mutability.is_none() && name.by_ref.is_none() && name.subpat.is_none() {
                    self.state.shared.insert(name.ident.to_string());
                }
            }
        }
    }

    /// `i + x.len()`, after `i` was found by `find(x)`: what has a length is a text, and not a test of what an iterator gives.
    fn ends_piece(&self, left: &Expr, right: &Expr) -> bool {
        let (Some(i), Expr::MethodCall(m)) = (ident(left), plain(right)) else { return false };
        let name = format!("\0{}", m.receiver.to_token_stream());
        m.method == "len" && self.state.cuts.iter().any(|((j, _), piece)| *j == i && *piece == name)
    }

    /// Whether a sum or a difference of a `usize` stays one.
    fn sum(&mut self, expr: &Expr, e: &syn::ExprBinary) {
        let fits = match e.op {
            BinOp::Add(_) | BinOp::AddAssign(_) | BinOp::Mul(_) | BinOp::MulAssign(_) => {
                let (a, b) = (self.size(&e.left), self.size(&e.right));
                let times = matches!(e.op, BinOp::Mul(_) | BinOp::MulAssign(_));
                let all = a.zip(b).and_then(|((a, p), (b, q))| {
                    let all = if times { a.checked_mul(b)? } else { a.checked_add(b)? };
                    (p || q).then_some(all)
                });
                let end = self.counts && self.finds && matches!(e.op, BinOp::Add(_)) && self.ends_piece(&e.left, &e.right);
                all.is_some_and(|all| all <= usize::MAX as u128) || self.after(expr).is_some() || end
            }
            BinOp::Sub(_) | BinOp::SubAssign(_) => match (self.length_of(&e.left), ident(&e.left)) {
                (Some(p), _) => {
                    self.number(&e.right).is_some_and(|k| k <= self.least(&p)) || self.within(&e.right, &p)
                }
                (None, Some(i)) => {
                    self.number(&e.right).is_some_and(|k| self.state.from.get(&i).is_some_and(|from| k <= *from))
                        || self.length_of(&e.right).is_some_and(|p| self.state.over.contains(&(i, p)))
                }
                _ => false,
            },
            BinOp::Div(_) | BinOp::Rem(_) => literal(&e.right).is_some_and(|k| k > 0),
            _ => false,
        };
        if self.silent == 0 && !self.state.dead && fits && !self.changes(&e.right).0 {
            self.sums.insert(span(expr));
        }
    }

    /// A number that an expression never passes, and whether it is a `usize` for sure. A list has at most `isize::MAX` places.
    fn size(&self, expr: &Expr) -> Option<(u128, bool)> {
        const LIST: u128 = isize::MAX as u128;
        if let Some(k) = self.number(expr).or_else(|| written_length(expr)) {
            return Some((k as u128, false));
        }
        if self.counts && self.length_of(expr).is_some() {
            return Some((LIST, true));
        }
        match plain(expr) {
            Expr::Binary(e) => {
                let ((a, p), (b, q)) = (self.size(&e.left)?, self.size(&e.right)?);
                match e.op {
                    BinOp::Add(_) => Some((a.checked_add(b)?, p || q)),
                    BinOp::Mul(_) => Some((a.checked_mul(b)?, p || q)),
                    _ => None,
                }
            }
            Expr::MethodCall(e) if e.method == "min" && e.args.len() == 1 => match (self.size(&e.receiver), self.size(&e.args[0])) {
                (Some((a, p)), Some((b, q))) => Some((a.min(b), p || q)),
                (one, other) => one.or(other),
            },
            // From a `bool`, a `u8` or a `u16`.
            Expr::Call(e) if e.func.to_token_stream().to_string() == "usize :: from" => Some((u128::from(u16::MAX), true)),
            e => {
                let i = ident(e)?;
                let counted = self.state.counted.contains(&i)
                    || self.state.below.iter().any(|(j, _)| *j == i)
                    || self.state.upto.iter().any(|(j, _)| first_word(j) == i);
                let under = self.state.under.get(&i).map(|k| (k.saturating_sub(1) as u128, self.state.numbers.contains(&i)));
                let signed = !counted && !self.state.numbers.contains(&i) && !self.state.from.contains_key(&i);
                under.filter(|_| !signed).or(counted.then_some((LIST, true)))
            }
        }
    }

    fn index(&mut self, e: &syn::ExprIndex) {
        if self.changes(&e.index).0 {
            return;
        }
        if let Expr::Array(list) = plain(&e.expr) {
            let inside = self.upper(&e.index).is_some_and(|k| k <= list.elems.len());
            if self.silent == 0 && !self.state.dead && inside {
                self.sites.insert(whole(e.span()));
            }
        }
        let Some(p) = place(&e.expr) else { return };
        let least = self.least(&p);
        let index = self.seen(&e.index);
        let inside = match index {
            Expr::Binary(b) if matches!(b.op, BinOp::Sub(_)) => self.number(&b.right).is_some_and(|k| {
                let before = |i: String| {
                    self.state.below.contains(&(i.clone(), p.clone())) && self.state.from.get(&i).is_some_and(|from| k <= *from)
                };
                (self.length_of(&b.left).as_ref() == Some(&p) && 0 < k && k <= least) || ident(&b.left).is_some_and(before)
            }),
            Expr::Range(range) => if self.is_list(&e.expr) { self.slice(&p, range) } else { self.cut(&p, range) },
            index => term(index).is_some_and(|i| self.state.below.contains(&(i, p.clone()))),
        };
        let element = matches!(index, Expr::Index(_)) && self.element_at(index).is_some_and(|held| held.contains(&Inner::Below(0, p.clone())));
        let inside = inside || element || self.upper(index).is_some_and(|k| k <= least);
        if self.silent == 0 && !self.state.dead && inside {
            self.sites.insert(whole(e.span()));
        }
    }

    /// Whether a number is under the length of a list or of a text, or is that length.
    fn within(&self, number: &Expr, p: &Place) -> bool {
        let known = |i: String| self.state.cuts.contains_key(&(i.clone(), p.clone())) || self.state.upto.contains(&(i, p.clone()));
        term(number).is_some_and(|i| self.state.below.contains(&(i.clone(), p.clone())) || known(i))
    }

    /// Whether the text can be cut at the ends of a range, one not after the other.
    fn cut(&self, p: &Place, range: &syn::ExprRange) -> bool {
        match (&range.start, &range.end, &range.limits) {
            (Some(x), None, _) | (None, Some(x), RangeLimits::HalfOpen(_)) => self.cuts(x, p),
            (None, Some(x), RangeLimits::Closed(_)) => {
                let piece = ident(x).and_then(|i| self.state.cuts.get(&(i, p.clone())));
                piece.is_some_and(|piece| !piece.starts_with('\0') && piece.len() >= 1 && piece.is_char_boundary(1))
            }
            (Some(x), Some(y), RangeLimits::HalfOpen(_)) => {
                self.cuts(x, p) && self.cuts(y, p) && (self.ordered(x, y, p) || self.apart(x, y, p))
            }
            _ => false,
        }
    }

    /// Whether a text can be cut at a place.
    fn cuts(&self, at: &Expr, p: &Place) -> bool {
        let heads = |text: String| self.state.heads.contains_key(&(p.clone(), text));
        let piece = |i: &Expr| self.state.cuts.get(&(ident(i)?, p.clone()));
        let text = |e: &Expr| place(e).is_some() && !self.is_list(e);
        if piece(at).is_some() || self.length_of(at).as_ref() == Some(p) {
            return true;
        }
        match plain(at) {
            Expr::Binary(b) if matches!(b.op, BinOp::Add(_)) => piece(&b.left).is_some_and(|piece| match (piece.strip_prefix('\0'), plain(&b.right)) {
                (Some(name), Expr::MethodCall(m)) => m.method == "len" && text(&m.receiver) && m.receiver.to_token_stream().to_string() == name,
                (None, k) => written_length(k).is_some_and(|k| piece.is_char_boundary(k)),
                _ => false,
            }),
            Expr::Binary(b) if matches!(b.op, BinOp::Sub(_)) && self.length_of(&b.left).as_ref() == Some(p) => {
                let size = literal(&b.right);
                self.state.tails.iter().any(|(q, c)| q == p && Some(c.len_utf8()) == size)
            }
            Expr::MethodCall(m) if m.method == "len" && m.args.is_empty() && written_text(&m.receiver).is_none() => text(&m.receiver) && heads(m.receiver.to_token_stream().to_string()),
            x => written_length(x).is_some_and(|k| self.state.heads.iter().any(|((q, _), n)| q == p && *n == Some(k))),
        }
    }

    /// `i + k` after a piece written there, and `len - 1` before the last letter, which the piece does not have.
    fn apart(&self, start: &Expr, end: &Expr, p: &Place) -> bool {
        let (Expr::Binary(a), Expr::Binary(b)) = (plain(start), plain(end)) else { return false };
        let piece = ident(&a.left).and_then(|i| self.state.cuts.get(&(i, p.clone())));
        let Some(piece) = piece.filter(|piece| matches!(a.op, BinOp::Add(_)) && !piece.starts_with('\0')) else { return false };
        let inside = written_length(&a.right).is_some_and(|k| k <= piece.len());
        let size = literal(&b.right).filter(|_| matches!(b.op, BinOp::Sub(_)) && self.length_of(&b.left).as_ref() == Some(p));
        inside && self.state.tails.iter().any(|(q, c)| q == p && Some(c.len_utf8()) == size && !piece.contains(*c))
    }

    /// `p.find(x)? + x.len()`, the end of a piece, and `p[s..].find(_)? + s`, a place not before `s`: where `p` can be cut.
    fn after(&self, expr: &Expr) -> Option<(Place, Option<String>)> {
        let Expr::Binary(sum) = plain(expr) else { return None };
        let (BinOp::Add(_), Expr::Try(found)) = (&sum.op, plain(&sum.left)) else { return None };
        let Expr::MethodCall(found) = plain(&found.expr) else { return None };
        if !["find", "rfind"].contains(&found.method.to_string().as_str()) || found.args.len() != 1 {
            return None;
        }
        if let Some(p) = place(&found.receiver) {
            let asked = plain_ref(&found.args[0]);
            let same = match plain(&sum.right) {
                Expr::MethodCall(m) if m.method == "len" && place(asked).is_some() && !self.is_list(asked) => {
                    m.receiver.to_token_stream().to_string() == asked.to_token_stream().to_string()
                }
                k => written_text(asked).is_some_and(|text| written_length(k) == Some(text.len())),
            };
            return same.then_some((p, None));
        }
        let Expr::Index(rest) = plain(&found.receiver) else { return None };
        let Expr::Range(range) = plain(&rest.index) else { return None };
        let start = ident(range.start.as_ref()?).filter(|_| range.end.is_none())?;
        (ident(&sum.right)? == start).then_some((place(&rest.expr)?, Some(start)))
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
                if assigns(&e.op) {
                    self.both_ways(&e.left, &e.right);
                } else {
                    self.read(&e.left);
                    self.read(&e.right);
                }
                self.sum(expr, e);
                if assigns(&e.op) {
                    let moved = self.moved(e);
                    self.written(&e.left);
                    self.state.learn(&moved);
                }
            }
            Expr::Let(_) => {
                let (yes, no) = self.test(expr);
                self.state = yes.meet(no);
            }
            Expr::Assign(e) => {
                let (promise, copied) = (self.promise(&e.right), self.copied(&e.right));
                let id = self.fresh();
                self.watch_all(id, &copied);
                self.value(&e.right);
                self.read(&e.left);
                let (promise, copied) = (self.settle(promise), self.still(id, copied));
                self.done(promise.id);
                self.done(id);
                self.written(&e.left);
                if let Expr::Path(_) = plain(&e.left) {
                    if let Some(name) = ident(&e.left) {
                        self.named_as(&name, &promise, &copied);
                    }
                }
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
                e.args.iter().for_each(|x| self.lent(x));
                if let Expr::Path(path) = plain(&e.func) {
                    let name = &path.path.segments.last().expect("a path has a name").ident;
                    self.called(name, &e.args.iter().collect::<Vec<_>>());
                }
                let slices = match plain(&e.func) {
                    Expr::Path(path) => {
                        let (first, last) = (&path.path.segments[0].ident, &path.path.segments[path.path.segments.len() - 1].ident);
                        let inside = ["crate", "self", "super", "Self"].iter().any(|krate| first == krate);
                        let named = path.path.segments.len() == 1 && self.is_of_crate(&last.to_string());
                        self.slices.get(&last.to_string()).filter(|_| inside || named)
                    }
                    _ => None,
                };
                for (at, x) in e.args.iter().enumerate() {
                    match plain(x) {
                        // A function that is lent a slice cannot change its length.
                        Expr::Reference(list) if list.mutability.is_some() && slices.is_some_and(|all| all.contains(&at)) => {
                            match place(&list.expr).filter(|_| self.is_list(&list.expr)) {
                                Some(p) => self.state.changed_inside(&p),
                                None => self.handed(x),
                            }
                        }
                        _ => self.handed(x),
                    }
                }
            }
            Expr::MethodCall(e) => {
                let name = e.method.to_string();
                if let ("then", [Expr::Closure(then)]) = (name.as_str(), &e.args.iter().cloned().collect::<Vec<_>>()[..]) {
                    let (yes, no) = self.test(&e.receiver);
                    self.state = yes;
                    self.read(&Expr::Closure(then.clone()));
                    self.state = std::mem::take(&mut self.state).meet(no);
                    self.called(&e.method, &std::iter::once(&*e.receiver).chain(&e.args).collect::<Vec<_>>());
                    return;
                }
                let promise = self.promise(&e.receiver);
                self.read(&e.receiver);
                for x in &e.args {
                    if let Expr::Closure(asked) = plain(x) {
                        self.ask(&name, asked, &e.receiver, &promise);
                    }
                    self.lent(x);
                    self.given = None;
                }
                self.done(promise.id);
                let kept = ident(&e.receiver).filter(|_| COPIES.split_whitespace().any(|k| k == name));
                let kept = kept.and_then(|i| Some((i.clone(), self.state.options.get(&i)?.clone())));
                self.called(&e.method, &std::iter::once(&*e.receiver).chain(&e.args).collect::<Vec<_>>());
                e.args.iter().for_each(|x| self.handed(x));
                if self.reads.contains(&name) || (self.of_lists.contains(&name) && self.is_list(&e.receiver)) {
                    return;
                }
                let Some(p) = place(&e.receiver) else { return };
                let elements = self.state.elements.get(&p.0[0]).filter(|_| p.0.len() == 1).cloned().and_then(|held| match name.as_str() {
                    "push" => Some(either(held, &self.inner_of(&e.args[0]))),
                    _ => FEWER.split_whitespace().any(|k| k == name).then_some(held),
                });
                let elements = elements.map(|held| (p.0[0].clone(), held));
                if let Some((i, held)) = kept {
                    self.state.changed(&p);
                    self.state.options.insert(i, held);
                    return;
                }
                if KEEPS_LENGTH.split_whitespace().any(|k| k == name) {
                    self.state.changed_inside(&p);
                } else if name == "push" {
                    let least = self.state.least.get(&p).copied().unwrap_or(0);
                    let below: Vec<_> = self.state.below.iter().filter(|(_, q)| *q == p).cloned().collect();
                    self.state.changed(&p);
                    self.state.least.insert(p, least + 1);
                    self.state.below.extend(below);
                } else if GROWS.split_whitespace().any(|k| k == name) && self.is_list(&e.receiver) {
                    let least = self.state.least.get(&p).copied();
                    let below: Vec<_> = self.state.below.iter().filter(|(_, q)| *q == p).cloned().collect();
                    self.state.changed(&p);
                    self.state.least.extend(least.map(|k| (p, k)));
                    self.state.below.extend(below);
                } else {
                    self.state.changed(&p);
                }
                self.state.elements.extend(elements);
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
                self.leave(&bound_in(|names| names.visit_expr(&e.cond)));
                let then = std::mem::replace(&mut self.state, no);
                if let Some((_, or)) = &e.else_branch {
                    self.value(or);
                }
                self.state = std::mem::take(&mut self.state).meet(then);
            }
            Expr::Match(e) => self.arms(e),
            Expr::While(e) => self.again(&bound_in(|names| names.visit_expr_while(e)), &mut |r| {
                let (yes, no) = r.test(&e.cond);
                r.state = yes;
                r.block(&e.body);
                Some(no)
            }),
            Expr::Loop(e) => self.again(&bound_in(|names| names.visit_block(&e.body)), &mut |r| {
                r.block(&e.body);
                None
            }),
            Expr::ForLoop(e) => {
                self.value(&e.expr);
                let known = self.each(&e.pat, &e.expr);
                let lent = lent_by(&e.pat, &e.expr);
                self.again(&bound_in(|names| names.visit_expr_for_loop(e)), &mut |r| {
                    let none = r.state.clone();
                    let known = r.counted(&known, &[&e.pat]);
                    r.bind(&e.pat);
                    r.state.learn(&known);
                    r.state.shared.extend(lent.clone());
                    r.block(&e.body);
                    Some(none)
                });
            }
            Expr::Closure(e) => {
                let given = self.given.take().unwrap_or_default();
                let before = self.state.clone();
                let leaves = std::mem::take(&mut self.leaves);
                self.again(&bound_in(|names| names.visit_expr_closure(e)), &mut |r| {
                    let none = r.state.clone();
                    let known = r.counted(&given.known, &e.inputs.iter().collect::<Vec<_>>());
                    e.inputs.iter().for_each(|p| r.bind(p));
                    e.inputs.iter().for_each(|p| r.typed(p));
                    let names: Vec<_> = e.inputs.iter().flat_map(|p| bound(p)).collect();
                    let hidden = |fact: &&Fact| !names.iter().any(|name| fact.names(name));
                    let besides: Vec<_> = given.promise.besides.iter().filter(hidden).cloned().collect();
                    r.state.learn(&besides);
                    if let Some(name) = e.inputs.first().and_then(only_name) {
                        r.given(&name, &given.promise);
                    }
                    r.state.learn(&known);
                    r.state.views.extend(given.views.iter().cloned());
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
            _ => self.unknown(),
        }
    }

    /// The two sides of `a += b`: the right one is read first for numbers, the left one for other types. What is kept on the left is
    /// kept in both orders.
    fn both_ways(&mut self, left: &Expr, right: &Expr) {
        let before = self.state.clone();
        let outside = (std::mem::take(&mut self.sites), std::mem::take(&mut self.sums));
        self.read(left);
        let first = (std::mem::take(&mut self.sites), std::mem::take(&mut self.sums));
        self.state = std::mem::take(&mut self.state).meet(before);
        self.read(right);
        let second = (std::mem::take(&mut self.sites), std::mem::take(&mut self.sums));
        self.read(left);
        self.sites = self.sites.intersection(&first.0).copied().chain(outside.0).chain(second.0).collect();
        self.sums = self.sums.intersection(&first.1).copied().chain(outside.1).chain(second.1).collect();
    }

    /// What is not understood: it may change everything, and leave by any way.
    fn unknown(&mut self) {
        self.state.clear();
        let state = self.state.clone();
        self.returns.push(state.clone());
        for (breaks, again) in &mut self.leaves {
            breaks.push(state.clone());
            again.push(state.clone());
        }
    }

    /// What an iterator counts, for the places that the names of its pattern do not hide, and for those of the same length.
    fn counted(&self, known: &[(String, Option<(usize, Place)>, Fact)], pats: &[&Pat]) -> Vec<Fact> {
        let bound: Vec<_> = pats.iter().flat_map(|pat| bound(pat)).collect();
        let hidden = |p: &Place| bound.iter().any(|name| p.names(name));
        let mut facts = vec![];
        let holds = |place: &Option<(usize, Place)>| place.as_ref().is_none_or(|(id, p)| self.watched(*id, p));
        for (_, place, fact) in known.iter().filter(|(_, place, _)| holds(place)) {
            match (place, fact) {
                (Some((_, p)), Fact::Below(i, _)) => {
                    let same = self.state.same.iter().filter(|(q, _)| q == p).map(|(_, q)| q);
                    facts.extend(same.chain([p]).filter(|q| !hidden(q)).map(|q| Fact::Below(i.clone(), q.clone())));
                }
                (Some((_, p)), _) if hidden(p) => {}
                _ => facts.push(fact.clone()),
            }
        }
        facts
    }

    /// What an iterator gives to each name of a pattern; the lists it counts over are watched.
    fn each(&mut self, pat: &Pat, over: &Expr) -> Vec<(String, Option<(usize, Place)>, Fact)> {
        let mut over = plain(over);
        while let Expr::MethodCall(call) = over {
            if !["rev", "step_by", "skip", "take", "filter", "inspect"].contains(&call.method.to_string().as_str()) {
                break;
            }
            over = plain(&call.receiver);
        }
        let id = self.fresh();
        let mut known: Vec<_> = self.chunks(pat, over).into_iter().map(|(name, k)| (name.clone(), None, Fact::Most(name, k))).collect();
        let size = |list: &Expr| match plain(list) {
            Expr::MethodCall(e) if e.args.len() == 1 && ["windows", "chunks_exact"].contains(&e.method.to_string().as_str()) => self.number(&e.args[0]),
            _ => None,
        };
        let piece = |pat: &Pat, list: &Expr| {
            let (name, k) = (only_name(pat)?, size(list)?);
            Some((name.clone(), None, Fact::Least(Place(vec![name]), k)))
        };
        known.extend(piece(pat, over));
        match (pat, over) {
            (Pat::Ident(name), Expr::Range(range)) => {
                let name = name.ident.to_string();
                if let Some(k) = range.start.as_ref().and_then(|start| self.number(start)) {
                    known.push((name.clone(), None, Fact::From(name.clone(), k)));
                }
                let Some(end) = &range.end else { return known };
                if let RangeLimits::Closed(_) = range.limits {
                    let under = self.number(end).and_then(|k| k.checked_add(1));
                    known.extend(under.map(|k| (name.clone(), None, Fact::Under(name, k))));
                    return known;
                }
                if let Expr::MethodCall(m) = plain(end) {
                    // `i < len - k` or nothing: `i + k < len`.
                    let back = m.args.first().and_then(|k| literal(k)).filter(|k| m.method == "saturating_sub" && *k < 64);
                    if let (Some(p), Some(k)) = (self.length_of(&m.receiver), back) {
                        let term = if k > 0 { format!("{name}+{k}") } else { name.clone() };
                        self.watch(id, &p);
                        known.push((name, Some((id, p.clone())), Fact::Below(term, p)));
                        return known;
                    }
                }
                if let Some(k) = self.number(end) {
                    known.push((name.clone(), None, Fact::Under(name, k)));
                    return known;
                }
                let end = match plain(end) {
                    Expr::Binary(b) if matches!(b.op, BinOp::Sub(_)) => {
                        let least = self.length_of(&b.left).map(|p| self.least(&p));
                        if literal(&b.right).is_none_or(|k| least.is_none_or(|least| least < k)) {
                            return known;
                        }
                        plain(&b.left)
                    }
                    end => end,
                };
                if let Some(p) = self.length_of(end) {
                    let short = match range.end.as_ref().map(|end| plain(end)) {
                        Some(Expr::Binary(b)) => literal(&b.right).unwrap_or(0).min(63),
                        _ => 0,
                    };
                    let term = if short > 0 { format!("{name}+{short}") } else { name.clone() };
                    known.push((name, Some((id, p.clone())), Fact::Below(term, p)));
                }
            }
            (Pat::Ident(name), list) => {
                let list = match list {
                    Expr::MethodCall(e) if e.method == "into_iter" && e.args.is_empty() => &e.receiver,
                    list => list,
                };
                let name = name.ident.to_string();
                for inner in self.element(list).into_iter().flatten() {
                    if let Inner::Below(0, p) = inner {
                        known.push((name.clone(), Some((id, p.clone())), Fact::Below(name.clone(), p)));
                    }
                }
            }
            (Pat::Tuple(pair), Expr::MethodCall(call)) if call.method == "enumerate" => {
                if let Some(Pat::Ident(name)) = pair.elems.first() {
                    known.extend(in_memory(&call.receiver).then(|| (name.ident.to_string(), None, Fact::Counted(name.ident.to_string()))));
                }
                known.extend(pair.elems.last().and_then(|pat| piece(pat, &call.receiver)));
                if let (Some(Pat::Ident(name)), Expr::MethodCall(iter)) = (pair.elems.first(), plain(&call.receiver)) {
                    let given = iter.method == "iter" || iter.method == "into_iter";
                    if let (true, Expr::Array(list)) = (given, plain(&iter.receiver)) {
                        let name = name.ident.to_string();
                        known.push((name.clone(), None, Fact::Under(name, list.elems.len())));
                    }
                }
                if let (Some(Pat::Ident(name)), Expr::MethodCall(iter)) = (pair.elems.first(), plain(&call.receiver)) {
                    if let Some(k) = self.turns(&call.receiver) {
                        let name = name.ident.to_string();
                        known.push((name.clone(), None, Fact::Under(name, k)));
                    }
                    if let (true, Some(p)) = (iter.method == "iter" || iter.method == "iter_mut", place(&iter.receiver)) {
                        if let Some(Shape::Array(k, _)) = self.shape(&p) {
                            let name = name.ident.to_string();
                            known.push((name.clone(), None, Fact::Under(name, k)));
                        }
                        let name = name.ident.to_string();
                        known.push((name.clone(), Some((id, p.clone())), Fact::Below(name, p)));
                    }
                }
            }
            _ => {}
        }
        for (id, p) in known.iter().filter_map(|(_, watched, _)| watched.as_ref()) {
            self.watch(*id, p);
        }
        known
    }

    /// Reads a body until what is known at its start no longer shrinks, then once more to keep the sites.
    /// The end of a scope: what is known of its names is not about the names outside.
    fn leave(&mut self, names: &[String]) {
        names.iter().for_each(|name| self.state.renamed(name));
    }

    fn again(&mut self, names: &[String], body: &mut dyn FnMut(&mut Self) -> Option<State>) {
        let mut start = self.state.clone();
        self.silent += 1;
        for round in 0.. {
            self.state = start.clone();
            self.leaves.push((vec![], vec![]));
            body(self);
            let (_, again) = self.leaves.pop().expect("pushed above");
            self.state = again.into_iter().fold(std::mem::take(&mut self.state), State::meet);
            self.leave(names);
            let end = std::mem::take(&mut self.state);
            let mut next = start.clone().meet(end);
            // A number that grows at each turn has no end that a loop would find.
            if round > 6 {
                next.under.retain(|i, k| start.under.get(i) == Some(k));
                next.most.retain(|i, k| start.most.get(i) == Some(k));
            }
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
        self.state = breaks.into_iter().fold(never, State::meet);
        self.leave(names);
        self.state = std::mem::take(&mut self.state).meet(out.unwrap_or(State { dead: true, ..State::default() }));
    }

    fn arms(&mut self, e: &syn::ExprMatch) {
        let opens: Vec<_> = e.arms.iter().map(|arm| self.openings(&arm.pat, &e.expr)).collect();
        self.value(&e.expr);
        let length = self.length_of(&e.expr);
        let start = self.state.clone();
        let mut end = State { dead: true, ..State::default() };
        let mut rest = start.clone();
        for (arm, openings) in e.arms.iter().zip(opens) {
            self.state = rest.clone();
            self.bind(&arm.pat);
            self.opened(openings);
            if let (Some(p), Some(n)) = (&length, lengths(&arm.pat)) {
                self.state.learn(&[Fact::Among(p.clone(), n)]);
            }
            if let Some((_, guard)) = &arm.guard {
                let (yes, no) = self.test(guard);
                self.state = yes;
                rest = rest.meet(no);
            }
            self.value(&arm.body);
            self.leave(&bound(&arm.pat));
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
        // An argument read before another one that assigns keeps its old value.
        let args = if args.iter().any(|a| self.changes(a).0) { &[] } else { args };
        let places: Vec<_> = args
            .iter()
            .map(|a| match plain(a) {
                Expr::Reference(e) => place(&e.expr),
                a => place(a),
            })
            .collect();
        let numbers: Vec<_> = args.iter().map(|a| self.upper(a)).collect();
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
            held.extend(numbers[at].map(|k| Held::Under(at, k)));
            held.extend(self.number(arg).map(|k| Held::From(at, k)));
            for inner in ident(arg).and_then(|i| self.state.options.get(&i).cloned()).flatten().into_iter().flatten() {
                if let Inner::Below(_, q) = inner {
                    for (to, p) in places.iter().enumerate() {
                        if let Some(p) = p.as_ref().filter(|p| q.0.get(..p.0.len()) == Some(&p.0[..])) {
                            held.insert(Held::Inside(at, to, q.0[p.0.len()..].to_vec()));
                        }
                    }
                }
            }
            if let Some(i) = ident(arg) {
                held.extend(self.state.most.get(&i).map(|k| Held::Most(at, *k)));
                held.extend(self.state.from.get(&i).map(|k| Held::From(at, *k)));
                for (j, q) in self.state.below.iter().filter(|(j, _)| first_word(j) == i) {
                    for (to, p) in places.iter().enumerate() {
                        if let Some(p) = p.as_ref().filter(|p| q.0.get(..p.0.len()) == Some(&p.0[..])) {
                            let more = j.split_once('+').map_or(0, |(_, k)| k.parse().unwrap_or(0));
                            held.insert(Held::Below(at, more, to, q.0[p.0.len()..].to_vec()));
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
        if let Expr::Reference(e) = plain(expr) {
            if e.mutability.is_some() {
                self.written(&e.expr);
            }
        } else if matches!(plain(expr), Expr::MethodCall(e) if self.reads.contains(&e.method.to_string())) {
            // `a.as_bytes()` lends `a`, and does not give it away.
        } else if let Some(p) = place(expr) {
            // An `Option` of a number and a `bool` are copied.
            let (held, flag) = (self.state.options.get(&p.0[0]).cloned(), self.state.flags.get(&p.0[0]).cloned());
            let elements = self.state.elements.get(&p.0[0]).filter(|_| p.0.len() == 1).cloned();
            self.state.changed(&p);
            // A list given away is gone, with its name.
            self.state.elements.extend(elements.map(|held| (p.0[0].clone(), held)));
            self.state.options.extend(held.map(|held| (p.0[0].clone(), held)));
            self.state.flags.extend(flag.map(|flag| (p.0[0].clone(), flag)));
        }
    }

    /// An argument: what is lent by `&mut` changes in the call, after its facts are read.
    fn lent(&mut self, expr: &Expr) {
        match plain(expr) {
            Expr::Reference(e) if e.mutability.is_some() => self.read(&e.expr),
            _ => self.read(expr),
        }
    }

    /// What a closure of one input knows of it, when it is given to `name` of `receiver`.
    fn ask(&mut self, name: &str, asked: &syn::ExprClosure, receiver: &Expr, promise: &Promise) {
        let Some(input) = asked.inputs.first().filter(|_| asked.inputs.len() == 1) else { return };
        let mut given = Given::default();
        if "map and_then is_some_and is_none_or map_or map_or_else filter inspect".split_whitespace().any(|k| k == name) {
            given.promise = self.settle(promise.clone());
        }
        let each = "any all map filter for_each position rposition filter_map flat_map find find_map skip_while take_while map_while inspect";
        let mut pat = input;
        while let Pat::Type(syn::PatType { pat: inner, .. }) | Pat::Reference(syn::PatReference { pat: inner, .. }) = pat {
            pat = inner;
        }
        if each.split_whitespace().any(|k| k == name) {
            given.known = self.each(pat, receiver);
        }
        if "filter find skip_while take_while inspect".split_whitespace().any(|k| k == name) && !matches!(input, Pat::Reference(_)) {
            let names = given.known.iter().map(|(name, ..)| name.clone());
            given.views = names.chain(only_name(input).filter(|_| given.promise.inner.as_ref().is_none_or(|held| !held.is_empty()))).collect();
        }
        self.given = Some(given);
    }

    /// What an input of a closure is, when its type is written.
    fn typed(&mut self, pat: &Pat) {
        let Pat::Type(typed) = pat else { return };
        let Pat::Ident(name) = &*typed.pat else { return };
        let shape = Shape::of(&typed.ty, &|n| self.number(n));
        self.of_type(name, &typed.ty, shape);
    }

    fn of_type(&mut self, name: &syn::PatIdent, ty: &Type, shape: Shape) {
        let ident = name.ident.to_string();
        if is_count(ty) {
            self.state.numbers.insert(ident.clone());
        }
        self.shaped(name, Some(shape));
    }

    fn shaped(&mut self, name: &syn::PatIdent, shape: Option<Shape>) {
        let ident = name.ident.to_string();
        let Some(shape) = shape.filter(Shape::is_list) else { return };
        let fixed = matches!(shape, Shape::Array(..)) || (name.mutability.is_none() && matches!(shape, Shape::Slice(_)));
        if fixed && name.by_ref.is_none() {
            self.state.steady.insert(ident.clone());
        }
        self.state.shapes.insert(ident, shape);
    }

    /// What is left of `i + j < len` after `i += k`.
    fn moved(&self, e: &syn::ExprBinary) -> Vec<Fact> {
        let (Expr::Path(_), BinOp::AddAssign(_), Some(i), Some(k)) = (plain(&e.left), &e.op, ident(&e.left), self.number(&e.right)) else {
            return vec![];
        };
        let more = |term: &str| term.split_once('+').map_or(0, |(_, j)| j.parse::<usize>().unwrap_or(0));
        let below = self.state.below.iter().filter(|(term, p)| first_word(term) == i && more(term) + 1 >= k && !p.names(&i) && k > 0);
        below
            .map(|(term, p)| match more(term) + 1 - k {
                0 => Fact::Upto(i.clone(), p.clone()),
                1 => Fact::Below(i.clone(), p.clone()),
                j => Fact::Below(format!("{i}+{}", j - 1), p.clone()),
            })
            .collect()
    }

    /// What is known of a number, for the name it is given to next.
    fn copied(&self, value: &Expr) -> Vec<Fact> {
        let me = || "_".to_owned();
        let mut facts: Vec<_> = self.upper(value).map(|k| Fact::Under(me(), k)).into_iter().collect();
        facts.extend(self.number(value).map(|k| Fact::From(me(), k)));
        if let Some(i) = term(value).filter(|i| i.contains('+')) {
            facts.extend(self.state.below.iter().filter(|(j, _)| *j == i).map(|(_, p)| Fact::Below(me(), p.clone())));
            facts.extend(self.state.upto.iter().filter(|(j, _)| *j == i).map(|(_, p)| Fact::Upto(me(), p.clone())));
        }
        if let Some(i) = ident(self.seen(value)) {
            facts.extend(self.state.from.get(&i).map(|k| Fact::From(me(), *k)));
            facts.extend(self.state.below.iter().filter(|(j, _)| *j == i).map(|(_, p)| Fact::Below(me(), p.clone())));
            facts.extend(self.state.upto.iter().filter(|(j, _)| *j == i).map(|(_, p)| Fact::Upto(me(), p.clone())));
        }
        facts
    }

    /// Gives a name what was copied, and what an `Option` holds.
    fn named_as(&mut self, name: &str, promise: &Promise, copied: &[Fact]) {
        let named: Vec<_> = copied
            .iter()
            .filter(|fact| !fact.places().iter().any(|p| p.names(name)))
            .filter_map(|fact| match fact.clone() {
                Fact::Under(_, k) => Some(Fact::Under(name.to_owned(), k)),
                Fact::From(_, k) => Some(Fact::From(name.to_owned(), k)),
                Fact::Below(_, p) => Some(Fact::Below(name.to_owned(), p)),
                Fact::Upto(_, p) => Some(Fact::Upto(name.to_owned(), p)),
                _ => None,
            })
            .collect();
        self.state.learn(&named);
        if promise.inner.as_ref().is_none_or(|held| !held.is_empty()) {
            self.state.options.insert(name.to_owned(), promise.inner.clone());
        }
    }

    fn written(&mut self, target: &Expr) {
        match place(target) {
            Some(p) => {
                self.state.changed(&p);
                if let [name] = p.0.as_slice() {
                    let shared = self.state.shared.contains(name);
                    let (shape, steady) = (self.state.shapes.get(name).cloned(), self.state.steady.contains(name));
                    let number = self.state.numbers.contains(name);
                    self.state.renamed(name);
                    self.state.shapes.extend(shape.map(|shape| (name.clone(), shape)));
                    self.state.steady.extend(steady.then(|| name.clone()));
                    self.state.numbers.extend(number.then(|| name.clone()));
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
                // What a method lends is a part of what it is asked of.
                Expr::Unary(e) if matches!(e.op, UnOp::Deref(_)) => match plain(&e.expr) {
                    Expr::MethodCall(m) if m.args.is_empty() && place(&m.receiver).is_some() => {
                        place(&m.receiver).into_iter().for_each(|p| self.state.changed(&p));
                    }
                    _ => self.state.clear(),
                },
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
            ("vec", Err(_)) => match syn::parse_str::<Expr>(&format!("[{}]", mac.tokens)) {
                Ok(Expr::Repeat(e)) => {
                    // Its places are not those of the file.
                    self.silent += 1;
                    self.value(&e.expr);
                    self.read(&e.len);
                    self.silent -= 1;
                }
                _ => self.unknown(),
            },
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
                    Err(_) => self.unknown(),
                }
            }
            _ => self.unknown(),
        }
    }

    fn bind(&mut self, pat: &Pat) {
        let names = names_in(pat);
        if names.1 {
            self.state.clear();
        }
        names.0.iter().for_each(|name| self.state.renamed(name));
    }

    fn block(&mut self, block: &Block) {
        let mut bound = vec![];
        for stmt in &block.stmts {
            let without = (self.cfgs && is_conditional(stmt)).then(|| self.state.clone());
            match stmt {
                Stmt::Local(local) => {
                    bound.push(&local.pat);
                    self.local(local);
                }
                Stmt::Item(_) => {}
                Stmt::Expr(e, _) => self.value(e),
                Stmt::Macro(m) => self.mac(&m.mac),
            }
            if let Some(without) = without {
                self.state = std::mem::take(&mut self.state).meet(without);
            }
        }
        let dead = self.state.dead;
        bound.into_iter().for_each(|pat| self.bind(pat));
        self.state.dead = dead;
    }

    fn local(&mut self, local: &syn::Local) {
        let vector = |ty: &Type| ty.to_token_stream().to_string().starts_with("Vec <");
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
        let typed = matches!(&local.pat, Pat::Type(typed) if vector(&typed.ty));
        let openings = if init.diverge.is_some() { self.openings(pat, &init.expr) } else { vec![] };
        if let (Pat::Ident(name), Expr::Closure(asked)) = (pat, plain(&init.expr)) {
            self.given = self.handed_to(&name.ident.to_string(), asked);
        }
        let mut known = vec![];
        for (_, value) in &pairs {
            known.push((self.about(value), self.shape_of(value), self.hint(value, typed)));
            self.value(value);
        }
        if let Some((_, or)) = &init.diverge {
            let here = self.state.clone();
            self.value(or);
            self.state = here;
        }
        self.bind(&local.pat);
        self.opened(openings);
        for ((pat, value), (about, shape, hint)) in pairs.into_iter().zip(known) {
            let (id, other) = (about.id, hint.id);
            if let Pat::Ident(name) = pat {
                self.name(name, value, about);
                self.shaped(name, shape);
                self.hinted(name, hint);
            }
            self.done(id);
            self.done(other);
        }
        if let (Pat::Type(syn::PatType { ty, .. }), Pat::Tuple(names)) = (&local.pat, pat) {
            if let Type::Tuple(types) = &**ty {
                for (pat, ty) in names.elems.iter().zip(&types.elems).filter(|_| names.elems.len() == types.elems.len()) {
                    if let Pat::Ident(name) = pat {
                        let shape = Shape::of(ty, &|n| self.number(n));
                        self.of_type(name, ty, shape);
                    }
                }
            }
        }
        if let (Pat::Type(typed), Pat::Ident(name)) = (&local.pat, pat) {
            let shape = Shape::of(&typed.ty, &|n| self.number(n));
            self.of_type(name, &typed.ty, shape);
            if let (None, "String", Some(p)) = (&name.mutability, &*typed.ty.to_token_stream().to_string(), beginning(&init.expr)) {
                if !p.names(&name.ident.to_string()) {
                    self.state.learn(&[Fact::Head(p, name.ident.to_string(), None)]);
                }
            }
        }
    }

    /// What is known of a value before it is read, for its name.
    fn hint(&mut self, value: &Expr, vector: bool) -> Hint {
        let tried = match plain(value) {
            Expr::Try(e) => Some(self.promise(&e.expr)),
            _ => None,
        };
        let promise = self.promise(value);
        let mut copied = self.copied(value);
        if let Expr::If(e) = plain(value) {
            copied.extend(self.upper_of_either(e).map(|k| Fact::Under("_".to_owned(), k)));
        }
        let me = || "_".to_owned();
        if let Expr::MethodCall(e) = plain(value) {
            let of = |e: &Expr| self.length_of(e);
            match (e.method.to_string().as_str(), e.args.first()) {
                ("min", Some(other)) => copied.extend([of(&e.receiver), of(other)].into_iter().flatten().map(|p| Fact::Upto(me(), p))),
                // The place of a piece, or the end.
                ("unwrap_or", Some(end)) => {
                    let end = of(end);
                    copied.extend(self.inner(&e.receiver).into_iter().flatten().filter_map(|inner| match inner {
                        Inner::Below(_, p) if Some(&p) == end.as_ref() => Some(Fact::Upto(me(), p)),
                        Inner::Cut(p, _) if Some(&p) == end.as_ref() => Some(Fact::Cut(me(), p, String::new())),
                        _ => None,
                    }));
                    if self.counts && end.is_some() {
                        copied.push(Fact::Counted(me()));
                    }
                }
                _ => {}
            }
        }
        if let Some((p, kept)) = same_length(value).filter(|_| vector) {
            copied.extend(self.state.least.get(&p).map(|k| Fact::Least(Place(vec![me()]), *k)));
            copied.extend(self.state.among.get(&p).map(|n| Fact::Among(Place(vec![me()]), n.clone())));
            copied.extend(kept.then(|| Fact::Same(Place(vec![me()]), p)));
        }
        let elements = self.elements(value);
        let id = self.fresh();
        for p in elements.iter().flatten().flatten().filter_map(Inner::place) {
            self.watch(id, p);
        }
        let mut order = None;
        if let Some((p, start)) = self.after(value) {
            copied.extend([Fact::Cut(me(), p, String::new()), Fact::Counted(me())]);
            start.iter().for_each(|i| self.watch(id, &Place(vec![i.clone()])));
            order = start;
        }
        let last = match plain(value) {
            Expr::Binary(e) if matches!(e.op, BinOp::Sub(_)) && literal(&e.right) == Some(1) => self.length_of(&e.left),
            _ => None,
        };
        let last = last.map(|p| (self.least(&p) > 0, p));
        let (yes, no) = match plain(value) {
            Expr::Unary(_) | Expr::Binary(_) | Expr::Macro(_) | Expr::MethodCall(_) => self.says(value),
            _ => (vec![], vec![]),
        };
        let places: Vec<_> = last.iter().map(|(_, p)| Fact::Least(p.clone(), 0)).collect();
        [&copied, &yes, &no, &places].into_iter().for_each(|facts| self.watch_all(id, facts));
        Hint { id, tried, promise, copied, elements, order, last, flag: (yes, no), value: self.number(value) }
    }

    /// What each number of a list is, when the list begins empty, or with the places of another one.
    fn elements(&self, value: &Expr) -> Option<Option<BTreeSet<Inner>>> {
        match plain(value) {
            Expr::Call(e) => empty_list(e).then_some(None),
            Expr::Macro(e) => (e.mac.path.is_ident("vec") && e.mac.tokens.is_empty()).then_some(None),
            Expr::MethodCall(e) if e.method == "collect" => {
                let mut iter = plain(&e.receiver);
                while let Expr::MethodCall(e) = iter {
                    if !["rev", "filter", "skip", "take", "step_by"].contains(&e.method.to_string().as_str()) {
                        return None;
                    }
                    iter = plain(&e.receiver);
                }
                let Expr::Range(range) = iter else { return None };
                let end = range.end.as_ref().filter(|_| matches!(range.limits, RangeLimits::HalfOpen(_)))?;
                Some(Some(BTreeSet::from([Inner::Below(0, self.length_of(end)?)])))
            }
            _ => None,
        }
    }

    fn hinted(&mut self, name: &syn::PatIdent, hint: Hint) {
        let (ident, fixed) = (name.ident.to_string(), name.mutability.is_none() && name.by_ref.is_none());
        if name.by_ref.is_some() {
            return;
        }
        if let Some(tried) = hint.tried {
            let tried = self.settle(tried);
            self.state.learn(&tried.besides);
            self.given(&ident, &tried);
        }
        let (promise, copied) = (self.settle(hint.promise), self.still(hint.id, hint.copied));
        let me = || Place(vec![ident.clone()]);
        for fact in &copied {
            let fact = match fact.clone() {
                Fact::Cut(_, p, piece) if !p.names(&ident) => Fact::Cut(ident.clone(), p, piece),
                Fact::Same(_, p) if !p.names(&ident) => Fact::Same(me(), p),
                Fact::Least(_, k) => Fact::Least(me(), k),
                Fact::Among(_, n) => Fact::Among(me(), n),
                Fact::Counted(_) => Fact::Counted(ident.clone()),
                _ => continue,
            };
            self.state.learn(&[fact]);
        }
        self.named_as(&ident, &promise, &copied);
        if let Some(held) = hint.elements {
            let still = |inner: &Inner| inner.place().is_none_or(|p| self.watched(hint.id, p) && !p.names(&ident));
            self.state.elements.insert(ident.clone(), held.map(|held| held.into_iter().filter(still).collect()));
        }
        if let Some(start) = hint.order.filter(|start| *start != ident && self.watched(hint.id, &Place(vec![start.clone()]))) {
            self.state.order.insert((start, ident.clone()));
        }
        if !fixed {
            return;
        }
        self.state.values.extend(hint.value.map(|k| (ident.clone(), k)));
        if let Some((some, p)) = hint.last.filter(|(_, p)| !p.names(&ident) && self.watched(hint.id, p)) {
            if some {
                self.state.learn(&[Fact::Below(ident.clone(), p.clone())]);
            }
            self.state.last.insert(ident.clone(), p);
        }
        let known = (hint.flag.0.len(), hint.flag.1.len());
        let (yes, no) = (self.still(hint.id, hint.flag.0), self.still(hint.id, hint.flag.1));
        let named = yes.iter().chain(&no).any(|fact| fact.names(&ident));
        if known == (yes.len(), no.len()) && known != (0, 0) && !named {
            self.state.flags.insert(ident, (yes, no));
        }
    }

    /// The numbers that a closure is called with, when it is only called, and each time with a number written there.
    fn handed_to(&self, name: &str, asked: &syn::ExprClosure) -> Option<Given> {
        let mut seen = Uses { name, calls: vec![], named: 0 };
        seen.visit_block(self.body);
        if seen.named != seen.calls.len() + 1 {
            return None;
        }
        let mut given = Given::default();
        for (at, input) in asked.inputs.iter().enumerate() {
            let all = seen.calls.iter().map(|args| args.get(at).copied().flatten());
            let most = all.collect::<Option<Vec<_>>>().and_then(|all| all.into_iter().max());
            if let (Some(input), Some(k)) = (only_name(input).filter(|_| !matches!(input, Pat::Reference(_))), most) {
                given.known.push((input.clone(), None, Fact::Under(input, k + 1)));
            }
        }
        Some(given)
    }

    /// What is known of the length of a value and of its parts, before it is read. Its places are watched until it has its name.
    fn about(&mut self, value: &Expr) -> About {
        let id = self.fresh();
        let source = match plain(value) {
            Expr::Reference(e) => place(&e.expr),
            e => place(e),
        };
        let mut held: Vec<(Vec<String>, usize)> = vec![];
        if let Some(from) = source {
            let under = |p: &Place| p.0.get(..from.0.len()) == Some(&from.0[..]);
            held.extend(self.state.least.iter().filter(|(p, _)| under(p)).map(|(p, k)| (p.0[from.0.len()..].to_vec(), *k)));
        }
        let of_list = |list: &Expr| match list {
            Expr::Array(e) => (Some(e.elems.len()), None),
            Expr::Repeat(e) => (self.number(&e.len), self.length_of(&e.len)),
            _ => (None, None),
        };
        let (written, same) = match plain(value) {
            e @ (Expr::Array(_) | Expr::Repeat(_)) => (of_list(e).0, None),
            Expr::Macro(e) if e.mac.path.is_ident("vec") => {
                syn::parse_str::<Expr>(&format!("[{}]", e.mac.tokens)).map_or((None, None), |list| match &list {
                    Expr::Array(_) => of_list(&list),
                    list => (None, of_list(list).1),
                })
            }
            // The bytes of a text are as many as its length.
            Expr::MethodCall(e) if e.method == "as_bytes" => (None, place(&e.receiver)),
            _ => (None, None),
        };
        held.extend(self.piece(value).or(written).map(|k| (vec![], k)));
        let length = self.length_of(value);
        same.iter().chain(&length).for_each(|p| self.watch(id, p));
        for (rest, _) in &held {
            rest.iter().filter_map(|part| index_name(part)).for_each(|i| self.watch(id, &Place(vec![i])));
        }
        About { id, held, same, length }
    }

    fn name(&mut self, name: &syn::PatIdent, value: &Expr, about: About) {
        let ident = name.ident.to_string();
        let still = |p: &Place| self.watched(about.id, p) && !p.names(&ident);
        let (length, same) = (about.length.filter(still), about.same.filter(still));
        let known = |rest: &[String]| rest.iter().filter_map(|part| index_name(part)).all(|i| still(&Place(vec![i])));
        let held: Vec<_> = about.held.into_iter().filter(|(rest, _)| known(rest)).collect();
        for (rest, k) in held {
            let whole = std::iter::once(ident.clone()).chain(rest).collect();
            self.state.least.insert(Place(whole), k);
        }
        let bytes = matches!(plain(value), Expr::MethodCall(_));
        if let Some(p) = same.filter(|_| !bytes || name.mutability.is_none()) {
            self.state.learn(&[Fact::Same(Place(vec![ident.clone()]), p)]);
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
            Held::From(at, k) => both.extend(other.iter().filter_map(|h| match h {
                Held::From(a, l) if a == at => Some(Held::From(*at, *k.min(l))),
                _ => None,
            })),
            Held::Most(at, k) => both.extend(other.iter().filter_map(|h| match h {
                Held::Most(a, l) if a == at => Some(Held::Most(*at, *k.max(l))),
                _ => None,
            })),
            Held::Below(..) | Held::Inside(..) => both.extend(other.get(held).cloned()),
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

fn words_of(tokens: &impl ToTokens) -> BTreeSet<String> {
    let text = tokens.to_token_stream().to_string();
    text.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).map(str::to_owned).collect()
}

fn cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("cfg") && a.meta.require_list().is_ok_and(|l| l.tokens.to_string() == "test"))
}

/// Whether a statement begins with a `#[cfg]`, so that it may not be there.
fn is_conditional(stmt: &Stmt) -> bool {
    let text = stmt.to_token_stream().to_string();
    !matches!(stmt, Stmt::Item(_)) && text.starts_with('#') && text.contains("# [cfg")
}

/// Whether a function has a `#[cfg]` somewhere.
struct Cfgs(bool);

impl<'a> Visit<'a> for Cfgs {
    fn visit_attribute(&mut self, a: &'a syn::Attribute) {
        self.0 |= a.path().is_ident("cfg") || a.path().is_ident("cfg_attr");
    }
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
    /// The constants, by name, with their types; none for the input of a type.
    consts: Vec<(String, Option<(Expr, Type)>)>,
    /// The fields of the types, by name; none for one that a macro may write.
    fields: Vec<(String, Option<Type>)>,
    /// What the functions give back, those called without a value before them, and all of them.
    outputs: Vec<(String, Option<Type>)>,
    results: Vec<(String, Option<Type>)>,
    /// The names that the file takes from elsewhere, `*` for all.
    used: BTreeSet<String>,
    /// Those of them that do not come from the crate for sure.
    foreign: BTreeSet<String>,
    /// The types, by name, with the words of their definitions.
    types: Vec<(String, BTreeSet<String>)>,
    /// Methods that take `&mut self`.
    mutating: BTreeSet<String>,
    /// Whether it has a method called as the `find` of a text.
    finds: bool,
    /// The arguments of each function that are slices.
    slices: Vec<(String, BTreeSet<usize>)>,
}

/// What the names of the crate stand for, seen from each file.
fn tables(all: &[Functions]) -> Vec<Table> {
    let mut tables = vec![Table::default(); all.len()];
    // A constant made from another one is known at the next turn.
    for _ in 0..4 {
        let mut crate_numbers: BTreeMap<String, BTreeSet<Option<usize>>> = BTreeMap::new();
        let mut crate_shapes: BTreeMap<String, BTreeSet<Option<Shape>>> = BTreeMap::new();
        let mut fields: BTreeMap<String, BTreeSet<Option<Shape>>> = BTreeMap::new();
        let mut outputs: BTreeMap<String, BTreeSet<Option<(Shape, Option<Shape>)>>> = BTreeMap::new();
        let mut own = vec![];
        for (functions, table) in all.iter().zip(&tables) {
            let (numbers, shapes) = constants(&functions.consts, &table.numbers);
            let named = |name: &str| table.numbers.get(name).copied();
            for (name, ty) in &functions.fields {
                fields.entry(name.clone()).or_default().insert(ty.as_ref().map(|ty| Shape::of(ty, &|n| constant(n, &named))));
            }
            for (name, ty) in &functions.outputs {
                let of = |ty: &Type| Shape::of(ty, &|n| constant(n, &named));
                outputs.entry(name.clone()).or_default().insert(ty.as_ref().map(|ty| (of(ty), within(ty).map(of))));
            }
            for (name, values) in &numbers {
                crate_numbers.entry(name.clone()).or_default().extend(values);
            }
            for (name, values) in &shapes {
                crate_shapes.entry(name.clone()).or_default().extend(values.iter().cloned());
            }
            own.push((numbers, shapes));
        }
        let (fields, outputs) = (only(&fields), only(&outputs));
        tables = own
            .into_iter()
            .zip(all)
            .map(|((numbers, shapes), functions)| {
                let (mut all_numbers, mut all_shapes) = (crate_numbers.clone(), crate_shapes.clone());
                // A name that a file also takes from elsewhere is either of the two: that of another file, or one that is not seen.
                let taken = |name: &String| functions.used.contains(name) || functions.used.contains("*");
                let elsewhere = |name: &String| all.iter().filter(|other| other.consts.iter().any(|(held, _)| held == name)).count() > 1;
                for (name, values) in numbers {
                    let held = all_numbers.entry(name.clone()).or_default();
                    if !taken(&name) {
                        *held = values;
                    } else if !elsewhere(&name) {
                        held.insert(None);
                    }
                }
                for (name, values) in shapes {
                    let held = all_shapes.entry(name.clone()).or_default();
                    if !taken(&name) {
                        *held = values;
                    } else if !elsewhere(&name) {
                        held.insert(None);
                    }
                }
                Table { numbers: only(&all_numbers), shapes: only(&all_shapes), fields: fields.clone(), outputs: outputs.clone() }
            })
            .collect();
    }
    tables
}

type Named<T> = BTreeMap<String, BTreeSet<Option<T>>>;

fn constants(consts: &[(String, Option<(Expr, Type)>)], known: &BTreeMap<String, usize>) -> (Named<usize>, Named<Shape>) {
    let named = |name: &str| known.get(name).copied();
    let (mut numbers, mut shapes) = (Named::new(), Named::new());
    for (name, value) in consts {
        numbers.entry(name.clone()).or_default().insert(value.as_ref().and_then(|(e, _)| constant(e, &named)));
        shapes.entry(name.clone()).or_default().insert(value.as_ref().map(|(_, ty)| Shape::of(ty, &|n| constant(n, &named))));
    }
    (numbers, shapes)
}

/// The table of a file with the constants a function writes for itself.
fn inside(block: &Block, table: &Table) -> Option<Table> {
    let mut own = Functions::default();
    let conditional = |attrs: &[syn::Attribute]| attrs.iter().any(|a| a.path().is_ident("cfg"));
    block.stmts.iter().for_each(|stmt| {
        if let Stmt::Item(item @ (syn::Item::Const(_) | syn::Item::Static(_))) = stmt {
            own.visit_item(item);
            match item {
                syn::Item::Const(c) if conditional(&c.attrs) => own.consts.push((c.ident.to_string(), None)),
                syn::Item::Static(c) if conditional(&c.attrs) => own.consts.push((c.ident.to_string(), None)),
                _ => {}
            }
        }
    });
    // A constant of a block inside hides the others there: none is known by that name.
    let mut all = Functions::default();
    all.visit_block(block);
    let times = |consts: &[(String, Option<(Expr, Type)>)], name: &String| consts.iter().filter(|(held, _)| held == name).count();
    let nested: Vec<_> = all.consts.iter().filter(|(name, _)| times(&all.consts, name) > times(&own.consts, name)).collect();
    own.consts.extend(nested.into_iter().map(|(name, _)| (name.clone(), None)));
    if own.consts.is_empty() {
        return None;
    }
    let mut table = table.clone();
    for _ in 0..4 {
        let (numbers, shapes) = constants(&own.consts, &table.numbers);
        for name in numbers.keys() {
            table.numbers.remove(name);
            table.shapes.remove(name);
        }
        table.numbers.extend(only(&numbers));
        table.shapes.extend(only(&shapes));
    }
    Some(table)
}

/// The arguments that every function of a name takes as a slice, so that a list lent to it keeps its length.
fn slices(all: &[Functions]) -> BTreeMap<String, BTreeSet<usize>> {
    let mut slices: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (name, taken) in all.iter().flat_map(|f| &f.slices) {
        let held = slices.entry(name.clone()).or_insert_with(|| taken.clone());
        held.retain(|at| taken.contains(at));
    }
    slices
}

/// The functions of one name that are a `match` of numbers written there, and a number they are all under.
fn choices(all: &[Functions]) -> BTreeMap<String, usize> {
    let defined = |name: &String| all.iter().map(|f| f.defined.get(name).copied().unwrap_or(0)).sum::<usize>();
    let number = |e: &Expr| match plain(e) {
        Expr::Path(e) if e.path.is_ident("None") => Some(0),
        Expr::Call(e) if e.args.len() == 1 && ident(&e.func).is_some_and(|f| f == "Some") => literal(&e.args[0])?.checked_add(1),
        _ => None,
    };
    let given = |f: &Function| match f.block.stmts.as_slice() {
        [Stmt::Expr(Expr::Match(e), None)] => e.arms.iter().map(|arm| number(&arm.body)).collect::<Option<Vec<_>>>()?.into_iter().max(),
        _ => None,
    };
    let found = all.iter().flat_map(|f| &f.found).filter(|f| defined(&f.sig.ident.to_string()) == 1);
    found.filter_map(|f| Some((f.sig.ident.to_string(), given(f)?))).collect()
}

/// The functions of one name that only look for a place in one of their arguments.
fn finders(all: &[Functions]) -> BTreeMap<String, usize> {
    let defined = |name: &String| all.iter().map(|f| f.defined.get(name).copied().unwrap_or(0)).sum::<usize>();
    let looks = |f: &Function| {
        let [Stmt::Expr(Expr::MethodCall(found), None)] = f.block.stmts.as_slice() else { return None };
        let Expr::MethodCall(iter) = plain(&found.receiver) else { return None };
        let list = ident(&iter.receiver).filter(|_| found.method == "position" && iter.method == "iter")?;
        f.sig.inputs.iter().position(|input| matches!(input, FnArg::Typed(t) if only_name(&t.pat).is_some_and(|name| name == list)))
    };
    let found = all.iter().flat_map(|f| &f.found).filter(|f| defined(&f.sig.ident.to_string()) == 1);
    found.filter_map(|f| Some((f.sig.ident.to_string(), looks(f)?))).collect()
}

impl Functions {
    fn add(&mut self, sig: &syn::Signature, block: Option<&Block>, vis: Option<&syn::Visibility>) {
        *self.defined.entry(sig.ident.to_string()).or_default() += 1;
        let inner = !self.of_trait && vis.is_some_and(|vis| !matches!(vis, syn::Visibility::Public(_)));
        if let Some(FnArg::Receiver(this)) = sig.inputs.first() {
            let shared = this.reference.is_some() && this.mutability.is_none();
            let names = if shared { &mut self.shared } else { &mut self.exclusive };
            names.insert(sig.ident.to_string());
            self.finds |= sig.inputs.len() == 2 && (sig.ident == "find" || sig.ident == "rfind");
            if !shared && this.ty.to_token_stream().to_string().contains("mut") {
                self.mutating.insert(sig.ident.to_string());
            }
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
        let slice = |input: &FnArg| match input {
            FnArg::Typed(typed) => matches!(&*typed.ty, Type::Reference(t) if matches!(*t.elem, Type::Slice(_) | Type::Array(_))),
            FnArg::Receiver(_) => false,
        };
        let slices = sig.inputs.iter().enumerate().filter(|(_, input)| slice(input)).map(|(at, _)| at).collect();
        self.slices.push((sig.ident.to_string(), slices));
        let output = match &sig.output {
            syn::ReturnType::Type(_, ty) => Some((**ty).clone()),
            syn::ReturnType::Default => None,
        };
        if !matches!(sig.inputs.first(), Some(FnArg::Receiver(_))) {
            self.outputs.push((sig.ident.to_string(), output.clone()));
        }
        self.results.push((sig.ident.to_string(), output));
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
        self.consts.push((c.ident.to_string(), Some(((*c.expr).clone(), (*c.ty).clone()))));
        syn::visit::visit_item_const(self, c);
    }
    fn visit_item_static(&mut self, c: &'a syn::ItemStatic) {
        self.consts.push((c.ident.to_string(), Some(((*c.expr).clone(), (*c.ty).clone()))));
        syn::visit::visit_item_static(self, c);
    }
    fn visit_const_param(&mut self, c: &'a syn::ConstParam) {
        self.consts.push((c.ident.to_string(), None));
        syn::visit::visit_const_param(self, c);
    }
    fn visit_field(&mut self, f: &'a syn::Field) {
        self.fields.extend(f.ident.as_ref().map(|name| (name.to_string(), Some(f.ty.clone()))));
        syn::visit::visit_field(self, f);
    }
    fn visit_item_struct(&mut self, item: &'a syn::ItemStruct) {
        self.types.push((item.ident.to_string(), item.fields.iter().flat_map(|field| words_of(&field.ty)).collect()));
        syn::visit::visit_item_struct(self, item);
    }
    fn visit_item_enum(&mut self, item: &'a syn::ItemEnum) {
        let fields = item.variants.iter().flat_map(|variant| &variant.fields);
        self.types.push((item.ident.to_string(), fields.flat_map(|field| words_of(&field.ty)).collect()));
        syn::visit::visit_item_enum(self, item);
    }
    fn visit_item_type(&mut self, item: &'a syn::ItemType) {
        self.types.push((item.ident.to_string(), words_of(&item.ty)));
        syn::visit::visit_item_type(self, item);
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
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        struct Taken(BTreeSet<String>);
        impl<'a> Visit<'a> for Taken {
            fn visit_ident(&mut self, i: &'a syn::Ident) {
                self.0.insert(i.to_string());
            }
            fn visit_use_glob(&mut self, _: &'a syn::UseGlob) {
                self.0.insert("*".to_owned());
            }
        }
        let mut taken = Taken(BTreeSet::new());
        taken.visit_item_use(item);
        let inside = matches!(&item.tree, syn::UseTree::Path(path) if ["crate", "self", "super"].iter().any(|krate| path.ident == krate));
        if !inside {
            self.foreign.extend(taken.0.iter().cloned());
        }
        self.used.extend(taken.0);
    }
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
        let mut words = BTreeMap::new();
        count(m.tokens.clone(), &mut words);
        if words.contains_key("struct") || words.contains_key("const") {
            self.fields.extend(words.keys().map(|name| (name.clone(), None)));
            self.consts.extend(words.keys().map(|name| (name.clone(), None)));
        }
        words.into_iter().for_each(|(name, n)| *self.names.entry(name).or_default() += n);
        syn::visit::visit_macro(self, m);
    }
    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        self.add(&f.sig, f.default.as_ref(), None);
        syn::visit::visit_trait_item_fn(self, f);
    }
}

/// The state at the start of a function: what its signature says, and what all its callers hold.
fn start(function: &Function, held: Option<&BTreeSet<Held>>, table: &Table) -> State {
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
                    let shape = Shape::of(&typed.ty, &|n| constant(n, &|name| table.numbers.get(name).copied()));
                    if shape.is_list() {
                        if matches!(shape, Shape::Array(..)) || (ident.mutability.is_none() && matches!(shape, Shape::Slice(_))) {
                            state.steady.insert(ident.ident.to_string());
                        }
                        state.shapes.insert(ident.ident.to_string(), shape);
                    }
                    if is_count(&typed.ty) {
                        state.numbers.insert(ident.ident.to_string());
                    }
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
            Held::Least(_, rest, _) | Held::Below(_, _, _, rest) | Held::Inside(_, _, rest) if rest.iter().any(|part| part.starts_with('[')) => None,
            Held::Least(at, rest, k) => whole(at, rest).map(|p| Fact::Least(p, *k)),
            Held::Below(i, more, at, rest) => {
                let term = |i: String| if *more > 0 { format!("{i}+{more}") } else { i };
                names.get(*i).cloned().flatten().zip(whole(at, rest)).map(|(i, p)| Fact::Below(term(i), p))
            }
            Held::Inside(i, at, rest) => {
                if let Some((i, p)) = names.get(*i).cloned().flatten().zip(whole(at, rest)) {
                    state.options.entry(i).or_insert_with(|| Some(BTreeSet::new())).get_or_insert_with(BTreeSet::new).insert(Inner::Below(0, p));
                }
                None
            }
            Held::From(i, k) => names.get(*i).cloned().flatten().map(|i| Fact::From(i, *k)),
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
    indices: BTreeSet<Span>,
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
    // The types that hold a `&mut`, by their fields or by those of their fields.
    let mut holders: BTreeSet<&str> = BTreeSet::from(["mut"]);
    let types = || all.iter().flat_map(|f| &f.types);
    let own: BTreeSet<_> = types().map(|(name, _)| name).collect();
    let standard = |word: &String| !own.contains(word) && ["Mut", "Guard", "Drain", "Entry", "Splice"].iter().any(|part| word.ends_with(part));
    loop {
        let count = holders.len();
        let held: Vec<_> = types().filter(|(_, words)| words.iter().any(|w| standard(w) || holders.contains(w.as_str()))).collect();
        holders.extend(held.into_iter().map(|(name, _)| name.as_str()));
        if holders.len() == count {
            break;
        }
    }
    let results = all.iter().flat_map(|f| &f.results).filter_map(|(name, ty)| Some((name, words_of(ty.as_ref()?))));
    let loans: BTreeSet<_> = results.filter(|(_, words)| words.iter().any(|w| standard(w) || holders.contains(w.as_str()))).map(|(name, _)| name).collect();
    all.iter().flat_map(|f| f.lends.iter()).filter(|name| !given(name) && !known(name) && !loans.contains(name)).cloned().collect()
}

fn sites(all: &[Functions], reads: &BTreeSet<String>) -> Vec<Sites> {
    let lends = lenders(all);
    let sum = |of: fn(&Functions) -> &BTreeMap<String, usize>, name: &str| -> usize {
        all.iter().map(|f| of(f).get(name).copied().unwrap_or(0)).sum()
    };
    let (tables, finders, choices) = (tables(all), finders(all), choices(all));
    let slices = slices(all);
    let of_lists: BTreeSet<_> = all.iter().flat_map(|f| &f.mutating).filter(|name| READS.split_whitespace().any(|k| k == *name)).cloned().collect();
    let counts = all.iter().flat_map(|f| &f.results).all(|(name, ty)| name != "len" || ty.as_ref().is_some_and(is_count));
    let finds = !all.iter().any(|f| f.finds);
    let mut known: BTreeMap<String, BTreeSet<Held>> = BTreeMap::new();
    let mut files = vec![];
    for _ in 0..4 {
        files.clear();
        let mut calls: BTreeMap<String, (usize, Option<BTreeSet<Held>>)> = BTreeMap::new();
        for (functions, table) in all.iter().zip(&tables) {
            let mut kept = Sites::default();
            let mut here = Calls::default();
            for function in &functions.found {
                let held = known.get(&function.sig.ident.to_string()).filter(|_| function.inner);
                let own = inside(&function.block, table);
                let table = own.as_ref().unwrap_or(table);
                let mut names = Names(vec![], false);
                function.sig.inputs.iter().for_each(|input| names.visit_fn_arg(input));
                names.visit_block(&function.block);
                let bound: BTreeSet<_> = names.0.into_iter().collect();
                let mut cfgs = Cfgs(false);
                cfgs.visit_block(&function.block);
                let mut state = start(function, held, table);
                state.capitals = bound.iter().filter(|name| !name.contains(char::is_lowercase)).cloned().collect();
                let calls = std::mem::take(&mut here);
                let mut reader = Reader { reads, lends: &lends, table, finders: &finders, choices: &choices, slices: &slices, body: &function.block, sig: &function.sig, bound, foreign: &functions.foreign, of_lists: &of_lists, counts, finds, cfgs: cfgs.0, given: None, state, sites: BTreeSet::new(), silent: 0, leaves: vec![], returns: vec![], calls, sums: BTreeSet::new(), watching: 0 };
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
    let changes = CHANGES.split_whitespace().chain(KEEPS_LENGTH.split_whitespace());
    for name in all.iter().flat_map(|f| f.exclusive.iter().map(String::as_str)).chain(changes) {
        reads.remove(name);
    }
    let mutating = |name: &str| all.iter().any(|f| f.mutating.contains(name));
    reads.extend(READS.split_whitespace().filter(|name| !mutating(name)).map(str::to_owned));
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
            for (kind, sites) in [("index", kept.indices), ("sum", kept.sums)] {
                for (first, last) in sites {
                    println!("{file}:{kind}:{}:{}:{}:{}", first.0, first.1, last.0, last.1);
                }
            }
        }
    };
    std::thread::Builder::new().stack_size(256 << 20).spawn(work).expect("a thread").join().expect("no panic");
}

#[cfg(test)]
mod tests;
