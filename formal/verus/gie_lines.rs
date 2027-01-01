#![feature(pattern)]
use vstd::prelude::*;

verus! {

#[verifier::external_trait_specification]
pub trait ExPattern: Sized {
    type ExternalTraitSpecificationFor: std::str::pattern::Pattern;
}

pub assume_specification<P: std::str::pattern::Pattern>[ str::starts_with::<P> ](text: &str, wanted: P) -> bool;

pub assume_specification[ str::trim ](text: &str) -> &str;

struct Config;

impl Config {
    #[verifier::external_body]
    fn clone(&self) -> Config {
        Config
    }
}

struct Counts;

impl Counts {
    #[verifier::external_body]
    fn default() -> Counts {
        Counts
    }
}

enum Readiness {
    Ready,
    Unsupported,
}

struct Operation;

struct Alternatives;

struct Xyzt;

impl Xyzt {
    #[verifier::external_body]
    fn xy(x: f64, y: f64) -> Xyzt {
        Xyzt
    }
}

struct OpState {
    config: Config,
    readiness: Readiness,
    operation: Option<Operation>,
    candidates: Option<Alternatives>,
    definition: String,
    inverse: bool,
    tolerance: f64,
    accepted: Xyzt,
    skip_rest: bool,
    crs_src: String,
    crs_dst: String,
    crs_pair: bool,
    swap_xy: bool,
}

#[verifier::external_body]
struct Lines<'a> {
    inner: std::iter::Peekable<std::str::Lines<'a>>,
}

impl<'a> Lines<'a> {
    uninterp spec fn left(&self) -> nat;

    #[verifier::external_body]
    fn next(&mut self) -> (line: Option<&'a str>)
        ensures
            line is Some ==> final(self).left() < old(self).left(),
            final(self).left() <= old(self).left(),
    {
        self.inner.next()
    }
}

#[verifier::external_body]
fn lines_of(text: &str) -> Lines<'_> {
    Lines { inner: text.lines().peekable() }
}

#[verifier::external_body]
fn goes_on(args: &String) -> bool {
    args.trim_end().ends_with('\\')
}

#[verifier::external_body]
fn strip_comment(line: &str) -> &str {
    unimplemented!()
}

#[verifier::external_body]
fn decorative(line: &str) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn split_tag(line: &str) -> (String, String) {
    unimplemented!()
}

#[verifier::external_body]
fn dispatch(tag: &str, args: &str, state: &mut OpState, counts: &mut Counts, notes: &mut Vec<String>) {
}

#[verifier::external_body]
fn flush(pending: &mut Option<(String, String)>, state: &mut OpState, counts: &mut Counts, notes: &mut Vec<String>) {
    if let Some((tag, args)) = pending.take() {
        dispatch(&tag, args.trim(), state, counts, notes);
    }
}

// verus-mirror:start gie_run_gie
fn run_gie(text: &str, config: &Config) -> (Counts, Vec<String>) {
    let mut counts = Counts::default();
    let mut notes = Vec::new();
    let mut state = OpState {
        config: config.clone(),
        readiness: Readiness::Unsupported,
        operation: None,
        candidates: None,
        definition: String::new(),
        inverse: false,
        tolerance: 5e-4,
        accepted: Xyzt::xy(0.0, 0.0),
        skip_rest: false,
        crs_src: String::new(),
        crs_dst: String::new(),
        crs_pair: false,
        swap_xy: false,
    };
    // prod: let mut lines = text.lines().peekable();
    let mut lines = lines_of(text); // verus
    let mut strict = false;
    let mut inside = false;
    let mut pending: Option<(String, String)> = None;
    // prod: let flush = |pending: &mut Option<(String, String)>,
                 // prod: state: &mut OpState,
                 // prod: counts: &mut Counts,
                 // prod: notes: &mut Vec<String>| {
        // prod: if let Some((tag, args)) = pending.take() {
            // prod: dispatch(&tag, args.trim(), state, counts, notes);
        // prod: }
    // prod: };
    let _ = (); // verus
    while let Some(raw) = lines.next()
        // verus-begin
        decreases lines.left(),
        // verus-end
    {
        let ghost left = lines.left(); // verus
        let line = strip_comment(raw).trim().to_owned();
        if line.starts_with("<gie-strict>") {
            flush(&mut pending, &mut state, &mut counts, &mut notes);
            strict = true;
            inside = true;
            continue;
        }
        if line.starts_with("</gie-strict>")
            || line.starts_with("</gie>")
            || line.starts_with("<gie>")
        {
            flush(&mut pending, &mut state, &mut counts, &mut notes);
            inside = line.starts_with("<gie");
            strict = line.starts_with("<gie-strict>");
            continue;
        }
        if !inside {
            continue;
        }
        if line.is_empty() {
            continue;
        }
        if decorative(&line) {
            flush(&mut pending, &mut state, &mut counts, &mut notes);
            continue;
        }
        let (tag, mut args) = split_tag(&line);
        if tag.is_empty() {
            if let Some((_, buf)) = pending.as_mut() {
                buf.push(' ');
                buf.push_str(&line);
            }
            continue;
        }
        flush(&mut pending, &mut state, &mut counts, &mut notes);
        if strict {
            // prod: while args.trim_end().ends_with('\\') {
            // verus-begin
            while goes_on(&args)
                invariant
                    lines.left() <= left,
                decreases lines.left(),
            {
            // verus-end
                args.pop();
                let Some(next) = lines.next() else { break };
                args.push(' ');
                args.push_str(strip_comment(next).trim());
            }
            dispatch(&tag, args.trim(), &mut state, &mut counts, &mut notes);
        } else {
            pending = Some((tag, args));
        }
    }
    flush(&mut pending, &mut state, &mut counts, &mut notes);
    (counts, notes)
}
// verus-mirror:end gie_run_gie

fn main() {
}

} // verus!
