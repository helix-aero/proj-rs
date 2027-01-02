use vstd::prelude::*;
use vstd::slice::*;
use vstd::string::*;
use vstd::utf8::*;

verus! {

pub assume_specification<I: std::slice::SliceIndex<str>>[ <str as std::ops::Index<I>>::index ](
    text: &str,
    range: I,
) -> (part: &<I as std::slice::SliceIndex<str>>::Output)
    ensures
        range.index_postcondition(text, part),
;

pub assume_specification[ <f64>::is_finite ](value: f64) -> bool;

mod places {
    use super::*;

    pub proof fn first_scalar_ends_on_a_char(bytes: Seq<u8>)
        requires
            valid_utf8(bytes),
            bytes.len() > 0,
        ensures
            is_char_boundary(bytes, length_of_first_scalar(bytes)),
            0 < length_of_first_scalar(bytes) <= bytes.len(),
    {
        reveal_with_fuel(is_char_boundary, 2);
    }

    pub proof fn next_char(bytes: Seq<u8>, at: int)
        requires
            valid_utf8(bytes),
            is_char_boundary(bytes, at),
            0 <= at < bytes.len(),
        ensures
            bytes[at] < 0x80 ==> is_char_boundary(bytes, at + 1),
            bytes[at] == 0xC2 ==> at + 2 <= bytes.len() && is_char_boundary(bytes, at + 2),
            !is_continuation_byte(bytes[at]),
        decreases at,
    {
        is_char_boundary_iff_not_is_continuation_byte(bytes, at);
        if at == 0 {
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(valid_utf8, 2);
        } else {
            let first = length_of_first_scalar(bytes);
            let rest = pop_first_scalar(bytes);
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(is_char_boundary, 2);
            assert(at >= first) by {
                if at < first {
                    assert(!is_char_boundary(rest, at - first));
                }
            }
            assert(rest.len() == bytes.len() - first);
            assert(rest[at - first] == bytes[at]);
            next_char(rest, at - first);
        }
    }

    #[verifier::external_body]
    pub proof fn a_text_fits(text: &str)
        ensures
            text.spec_bytes().len() <= isize::MAX,
    {
    }

    pub broadcast proof fn a_text_is_whole_characters(text: &str)
        ensures
            #![trigger text.spec_bytes()]
            valid_utf8(text.spec_bytes()),
            is_char_boundary(text.spec_bytes(), 0),
            is_char_boundary(text.spec_bytes(), text.spec_bytes().len() as int),
            text.spec_bytes().len() <= isize::MAX,
    {
        a_text_fits(text);
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }

    pub proof fn a_cut_of_a_part(bytes: Seq<u8>, from: int, to: int, at: int)
        requires
            valid_utf8(bytes),
            0 <= from <= to <= bytes.len(),
            is_char_boundary(bytes, from),
            is_char_boundary(bytes, to),
            0 <= at <= to - from,
            is_char_boundary(bytes[from..to], at),
        ensures
            is_char_boundary(bytes, from + at),
    {
        lemma_valid_utf8_subrange(bytes, from, to);
        if at < to - from {
            is_char_boundary_iff_not_is_continuation_byte(bytes[from..to], at);
            assert(bytes[from..to][at] == bytes[from + at]);
            is_char_boundary_iff_not_is_continuation_byte(bytes, from + at);
        }
    }
}

use places::*;

broadcast use places::a_text_is_whole_characters;

#[verifier::external_body]
fn infinity() -> f64 {
    f64::INFINITY
}

#[verifier::external_body]
fn strtod_full(text: &str, start: usize) -> (read: (f64, usize, bool))
    requires
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
    ensures
        start <= read.1 <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), read.1 as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn dmstor_degrees(text: &str, start: usize) -> (read: (f64, usize))
    requires
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
    ensures
        start <= read.1 <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), read.1 as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn lowered(text: &str) -> (lower: String)
    ensures
        encode_utf8(lower@).len() == text.spec_bytes().len(),
        forall|at: int|
            0 <= at <= text.spec_bytes().len() ==> #[trigger] is_char_boundary(encode_utf8(lower@), at) ==> is_char_boundary(
                text.spec_bytes(),
                at,
            ),
{
    text.to_ascii_lowercase()
}

#[verifier::external_body]
fn after_prefix<'a>(text: &'a str, prefix: &str, length: usize) -> (rest: Option<&'a str>)
    ensures
        rest matches Some(rest) ==> length <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), length as int)
            && rest.spec_bytes() == text.spec_bytes()[length as int..text.spec_bytes().len() as int],
{
    text.strip_prefix(prefix)
}

#[verifier::external_body]
fn minus_one() -> f64 {
    -1.0
}

#[verifier::external_body]
fn not_a_number() -> f64 {
    f64::NAN
}

// verus-mirror:start cs2cs_parse_inf_nan
// prod: fn parse_inf_nan(text: &str) -> Option<(f64, usize)> {
// verus-begin
fn parse_inf_nan(text: &str) -> (read: Option<(f64, usize)>)
    ensures
        read matches Some((_, width)) ==> 0 < width <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), width as int),
{
// verus-end
    // prod: let lower = text.to_ascii_lowercase();
    // verus-begin
    let lowered_text = lowered(text);
    let lower = lowered_text.as_str();
    // verus-end
    // prod: let (sign, rest, sign_len) = if let Some(rest) = lower.strip_prefix('-') {
    let (sign, rest, sign_len) = if let Some(rest) = after_prefix(lower, "-", 1) { // verus
        // prod: (-1.0, rest, 1)
        (minus_one(), rest, 1) // verus
    // prod: } else if let Some(rest) = lower.strip_prefix('+') {
    } else if let Some(rest) = after_prefix(lower, "+", 1) { // verus
        (1.0, rest, 1)
    } else {
        // prod: (1.0, lower.as_str(), 0)
        (1.0, lower, 0) // verus
    };
    // verus-begin
    proof {
        let bytes = lower.spec_bytes();
        assert(sign_len == 0 ==> rest.spec_bytes() =~= bytes[0..bytes.len() as int]);
        assert forall|at: int| 0 <= at <= rest.spec_bytes().len() && #[trigger] is_char_boundary(rest.spec_bytes(), at)
            implies is_char_boundary(text.spec_bytes(), sign_len + at) by {
            a_cut_of_a_part(bytes, sign_len as int, bytes.len() as int, at);
        }
    }
    // verus-end
    // prod: if let Some(rest) = rest.strip_prefix("infinity") {
    if let Some(rest) = after_prefix(rest, "infinity", 8) { // verus
        let _ = rest;
        // prod: return Some((sign * f64::INFINITY, sign_len + "infinity".len()));
        return Some((sign * infinity(), sign_len + 8)); // verus
    }
    // prod: if rest.starts_with("inf") {
    if after_prefix(rest, "inf", 3).is_some() { // verus
        // prod: return Some((sign * f64::INFINITY, sign_len + 3));
        return Some((sign * infinity(), sign_len + 3)); // verus
    }
    // prod: if rest.starts_with("nan") {
    if after_prefix(rest, "nan", 3).is_some() { // verus
        // prod: return Some((f64::NAN, sign_len + 3));
        return Some((not_a_number(), sign_len + 3)); // verus
    }
    None
}
// verus-mirror:end cs2cs_parse_inf_nan

#[derive(Clone, Copy)]
enum AxisText {
    Dms,
    Decimal,
}

#[derive(Clone, Copy)]
enum AxisOrder {
    Forward,
    Reversed,
}

struct Parsed {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
    tail: usize,
    had_time: bool,
    bad: bool,
}

// verus-mirror:start cs2cs_read_axis
// prod: fn read_axis(text: &str, start: usize, kind: AxisText) -> (f64, usize) {
// verus-begin
fn read_axis(text: &str, start: usize, kind: AxisText) -> (read: (f64, usize))
    requires
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
    ensures
        read.1 <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), read.1 as int),
{
// verus-end
    match kind {
        AxisText::Dms => dmstor_degrees(text, start),
        AxisText::Decimal => {
            let (value, next, _) = strtod_full(text, start);
            (value, next)
        }
    }
}

// prod: fn read_number(text: &str, start: usize) -> (f64, usize) {
// verus-begin
fn read_number(text: &str, start: usize) -> (read: (f64, usize))
    requires
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
    ensures
        read.1 <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), read.1 as int),
{
// verus-end
    let (value, next, _) = strtod_full(text, start);
    (value, next)
}

// prod: fn read_number_consumed(text: &str, start: usize) -> bool {
// verus-begin
fn read_number_consumed(text: &str, start: usize) -> bool
    requires
        start <= text.spec_bytes().len(),
        is_char_boundary(text.spec_bytes(), start as int),
{
// verus-end
    let (_, _, consumed) = strtod_full(text, start);
    consumed
}
// verus-mirror:end cs2cs_read_axis

// verus-mirror:start cs2cs_parse_point
// prod: fn parse_point(line: &str, text: AxisText, order: AxisOrder) -> Parsed {
// verus-begin
fn parse_point(line: &str, text: AxisText, order: AxisOrder) -> (parsed: Parsed)
    ensures
        parsed.tail <= line.spec_bytes().len(),
        is_char_boundary(line.spec_bytes(), parsed.tail as int),
{
// verus-end
    let (x, i1) = read_axis(line, 0, text);
    let (y, i2) = read_axis(line, i1, text);
    let (z, i3) = read_number(line, i2);
    let had_time = read_number_consumed(line, i3);
    let t = if had_time {
        read_number(line, i3).0
    } else {
        // prod: f64::INFINITY
        infinity() // verus
    };
    let mut x = x;
    let mut y = y;
    if !y.is_finite() {
        // prod: x = f64::INFINITY;
        x = infinity(); // verus
    }
    let bad = !x.is_finite() || !y.is_finite();
    if matches!(order, AxisOrder::Reversed) {
        std::mem::swap(&mut x, &mut y);
    }
    Parsed {
        x,
        y,
        z,
        t,
        tail: i3,
        had_time,
        bad,
    }
}
// verus-mirror:end cs2cs_parse_point

struct Job;

struct Drawn;

#[verifier::external_body]
fn render_point(job: &Job, drawn: Drawn, text_in: &str, rest: &str) -> String {
    unimplemented!()
}

fn emit_line(logical: &str, kind: AxisText, order: AxisOrder, job: &Job, drawn: Drawn) {
    let parsed = parse_point(logical, kind, order);
    // verus-mirror:start cs2cs_emit_line_cut
    let cut = parsed.tail;
    let text = render_point(job, drawn, &logical[..cut], &logical[cut..]);
    // verus-mirror:end cs2cs_emit_line_cut
}

fn main() {
}

} // verus!
