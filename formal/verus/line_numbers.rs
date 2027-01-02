use vstd::prelude::*;

verus! {

global size_of usize == 8;

spec fn inner(byte: u8) -> bool {
    0x80 <= byte < 0xC0
}

spec fn boundary(bytes: Seq<u8>, at: int) -> bool {
    0 <= at <= bytes.len() && (at == bytes.len() || !inner(bytes[at]))
}

spec fn utf8(bytes: Seq<u8>) -> bool {
    &&& bytes.len() > 0 ==> !inner(bytes[0])
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] < 0x80 ==> boundary(bytes, i + 1)
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] == 0xC2 ==> boundary(bytes, i + 2)
}

uninterp spec fn bytes_of(text: &str) -> Seq<u8>;

#[verifier::external_body]
fn as_bytes(text: &str) -> (bytes: &[u8])
    ensures
        bytes@ == bytes_of(text),
        bytes@.len() <= isize::MAX,
        utf8(bytes@),
{
    text.as_bytes()
}

#[verifier::external_body]
fn cut(text: &str, from: usize, to: usize) -> (part: &str)
    requires
        from <= to,
        boundary(bytes_of(text), from as int),
        boundary(bytes_of(text), to as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, to as int),
{
    &text[from..to]
}

fn rest_of(text: &str, from: usize) -> (part: &str)
    requires
        boundary(bytes_of(text), from as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, bytes_of(text).len() as int),
{
    let length = as_bytes(text).len();
    cut(text, from, length)
}

fn signed(bytes: &[u8]) -> (found: bool)
    ensures
        found ==> bytes@.len() > 0 && bytes@[0] < 0x80,
{
    bytes.len() > 0 && (bytes[0] == b'+' || bytes[0] == b'-')
}

#[verifier::external_body]
fn number_in(text: &str) -> f64 {
    text.parse::<f64>().unwrap_or(f64::INFINITY)
}

#[verifier::external_body]
fn number_without_underscores(text: &str) -> Option<f64> {
    text.replace('_', "").parse().ok()
}

#[verifier::external_body]
fn parse_inf_nan(text: &str) -> (read: Option<(f64, usize)>)
    ensures
        read matches Some((value, width)) ==> 0 < width && boundary(bytes_of(text), width as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn finite(value: f64) -> bool {
    value.is_finite()
}

#[verifier::external_body]
fn unreadable() -> f64 {
    f64::INFINITY
}

#[verifier::external_body]
fn minus_one() -> f64 {
    -1.0
}

#[verifier::external_body]
fn in_degrees(value: f64) -> f64 {
    value.to_degrees()
}

#[verifier::external_body]
const DEGREE_SCALE: [f64; 3] = [1.0, 1.0 / 60.0, 1.0 / 3600.0];

// verus-mirror:start cs2cs_strtod_strict
// prod: fn strtod_strict(text: &str) -> (f64, usize) {
// verus-begin
fn strtod_strict(text: &str) -> (result: (f64, usize))
    ensures
        boundary(bytes_of(text), result.1 as int),
{
// verus-end
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    let mut i = 0;
    // prod: if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
    if signed(bytes) { // verus
        i = 1;
    }
    let mut saw_digit = false;
    let mut saw_dot = false;
    while i < bytes.len()
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            boundary(bytes@, i as int),
            saw_digit ==> i > 0,
        ensures
            boundary(bytes@, i as int),
            saw_digit ==> i > 0,
        decreases bytes@.len() - i,
        // verus-end
    {
        match bytes[i] {
            b'0'..=b'9' => {
                saw_digit = true;
                i += 1;
            }
            b'.' if !saw_dot => {
                saw_dot = true;
                i += 1;
            }
            // prod: b'e' | b'E' if saw_digit => {
            e if (e == b'e' || e == b'E') && saw_digit => { // verus
                let mark = i;
                i += 1;
                if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                    i += 1;
                }
                let exp = i;
                while i < bytes.len() && bytes[i].is_ascii_digit()
                    // verus-begin
                    invariant
                        bytes@ == bytes_of(text),
                        utf8(bytes@),
                        bytes@.len() <= isize::MAX,
                        exp <= i,
                        boundary(bytes@, i as int),
                    decreases bytes@.len() - i,
                    // verus-end
                {
                    i += 1;
                }
                if i == exp {
                    i = mark;
                }
                break;
            }
            _ => break,
        }
    }
    if !saw_digit {
        return (0.0, 0);
    }
    // prod: let value = text[..i].parse::<f64>().unwrap_or(f64::INFINITY);
    let value = number_in(cut(text, 0, i)); // verus
    (value, i)
}
// verus-mirror:end cs2cs_strtod_strict

// verus-mirror:start cs2cs_strtod_full
// prod: fn strtod_full(text: &str, start: usize) -> (f64, usize, bool) {
// verus-begin
fn strtod_full(text: &str, start: usize) -> (result: (f64, usize, bool))
    requires
        boundary(bytes_of(text), start as int),
    ensures
        start <= result.1,
        boundary(bytes_of(text), result.1 as int),
{
// verus-end
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    let mut i = start;
    while i < bytes.len() && bytes[i].is_ascii_whitespace()
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            start <= i,
            boundary(bytes@, i as int),
        decreases bytes@.len() - i,
        // verus-end
    {
        i += 1;
    }
    if i >= bytes.len() {
        return (0.0, start, false);
    }
    // prod: let (value, width) = strtod_strict(&text[i..]);
    let (value, width) = strtod_strict(rest_of(text, i)); // verus
    if width == 0 {
        // prod: if let Some((value, width)) = parse_inf_nan(&text[i..]) {
        if let Some((value, width)) = parse_inf_nan(rest_of(text, i)) { // verus
            return (value, i + width, true);
        }
        return (0.0, start, false);
    }
    (value, i + width, true)
}
// verus-mirror:end cs2cs_strtod_full

// verus-mirror:start cs2cs_dmstor_degrees
// prod: fn dmstor_degrees(text: &str, start: usize) -> (f64, usize) {
// verus-begin
fn dmstor_degrees(text: &str, start: usize) -> (result: (f64, usize))
    requires
        boundary(bytes_of(text), start as int),
    ensures
        start <= result.1,
        boundary(bytes_of(text), result.1 as int),
{
// verus-end
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    let mut i = start;
    while i < bytes.len() && bytes[i].is_ascii_whitespace()
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            start <= i,
            boundary(bytes@, i as int),
        decreases bytes@.len() - i,
        // verus-end
    {
        i += 1;
    }
    let token_start = i;
    let mut count = 0;
    while i < bytes.len() && count < 63
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            token_start <= i,
            count <= 64,
            boundary(bytes@, i as int),
        decreases bytes@.len() - i,
        // verus-end
    {
        if bytes[i] == 0xC2 && i + 1 < bytes.len() && bytes[i + 1] == 0xB0 {
            i += 2;
            count += 2;
            continue;
        }
        if bytes[i].is_ascii_graphic() {
            i += 1;
            count += 1;
            continue;
        }
        break;
    }
    // prod: let token = &text[token_start..i];
    let token = cut(text, token_start, i); // verus
    let (value, used) = parse_dms_token(token);
    // prod: (value, token_start + used.min(token.len()))
    (value, token_start + if used < as_bytes(token).len() { used } else { as_bytes(token).len() }) // verus
}
// verus-mirror:end cs2cs_dmstor_degrees

// verus-mirror:start cs2cs_parse_dms_token
// prod: fn parse_dms_token(token: &str) -> (f64, usize) {
// verus-begin
fn parse_dms_token(token: &str) -> (result: (f64, usize))
    ensures
        boundary(bytes_of(token), result.1 as int),
{
// verus-end
    // prod: let bytes = token.as_bytes();
    let bytes = as_bytes(token); // verus
    let mut s = 0;
    let mut sign = 1.0;
    // prod: if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
    if signed(bytes) { // verus
        if bytes[0] == b'-' {
            // prod: sign = -1.0;
            sign = minus_one(); // verus
        }
        s = 1;
    }
    let mut value = 0.0;
    let mut level = 0i32;
    while level < 3
        // verus-begin
        invariant
            bytes@ == bytes_of(token),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            boundary(bytes@, s as int),
            0 <= level <= 4,
        ensures
            boundary(bytes@, s as int),
        decreases 4 - level,
        // verus-end
    {
        if s >= bytes.len() || !(bytes[s].is_ascii_digit() || bytes[s] == b'.') {
            break;
        }
        // prod: let (number, width) = strtod_strict(&token[s..]);
        let (number, width) = strtod_strict(rest_of(token, s)); // verus
        if width == 0 {
            break;
        }
        // prod: if !number.is_finite() {
        if !finite(number) { // verus
            // prod: return (f64::INFINITY, s);
            return (unreadable(), s); // verus
        }
        s += width;
        match dms_marker(bytes, s) {
            DmsMark::Unit { which, adv } => {
                if which < level {
                    // prod: return (f64::INFINITY, s);
            return (unreadable(), s); // verus
                }
                // prod: let scale = DEGREE_SCALE[usize::try_from(which).unwrap_or(0)];
                let scale = DEGREE_SCALE[which as usize]; // verus
                value += number * scale;
                s += adv;
                level = which + 1;
            }
            DmsMark::Radians => {
                if level != 0 {
                    // prod: return (f64::INFINITY, s);
            return (unreadable(), s); // verus
                }
                s += 1;
                // prod: value = number.to_degrees();
                value = in_degrees(number); // verus
                level = 4;
            }
            DmsMark::Plain => {
                // prod: let scale = DEGREE_SCALE[usize::try_from(level).unwrap_or(0)];
                let scale = DEGREE_SCALE[level as usize]; // verus
                value += number * scale;
                level = 4;
            }
        }
    }
    if s < bytes.len() && is_hemisphere(bytes[s]) {
        // prod: sign = if matches!(bytes[s], b'S' | b's' | b'W' | b'w') {
        // prod: -1.0
        sign = if matches!(bytes[s], b'S' | b's' | b'W' | b'w') { // verus
            minus_one() // verus
        } else {
            1.0
        };
        s += 1;
    }
    (value * sign, s)
}
// verus-mirror:end cs2cs_parse_dms_token

enum DmsMark {
    Unit { which: i32, adv: usize },
    Radians,
    Plain,
}

// verus-mirror:start cs2cs_dms_marker
// prod: fn dms_marker(bytes: &[u8], s: usize) -> DmsMark {
// verus-begin
fn dms_marker(bytes: &[u8], s: usize) -> (result: DmsMark)
    requires
        bytes@.len() <= isize::MAX,
        utf8(bytes@),
        boundary(bytes@, s as int),
    ensures
        result matches DmsMark::Unit { which, adv } ==> 0 <= which <= 2 && boundary(bytes@, s + adv),
        result matches DmsMark::Radians ==> boundary(bytes@, s + 1),
{
// verus-end
    if s >= bytes.len() {
        return DmsMark::Plain;
    }
    if bytes[s] == b'D' || bytes[s] == b'd' || bytes[s] == 0xB0 {
        return DmsMark::Unit { which: 0, adv: 1 };
    }
    if bytes[s] == b'\'' {
        return DmsMark::Unit { which: 1, adv: 1 };
    }
    if bytes[s] == b'"' {
        return DmsMark::Unit { which: 2, adv: 1 };
    }
    if s + 1 < bytes.len() && bytes[s] == 0xC2 && bytes[s + 1] == 0xB0 {
        return DmsMark::Unit { which: 0, adv: 2 };
    }
    if bytes[s] == b'r' || bytes[s] == b'R' {
        return DmsMark::Radians;
    }
    DmsMark::Plain
}
// verus-mirror:end cs2cs_dms_marker

// verus-mirror:start cs2cs_is_hemisphere
// prod: fn is_hemisphere(byte: u8) -> bool {
// verus-begin
fn is_hemisphere(byte: u8) -> (result: bool)
    ensures
        result ==> byte < 0x80,
{
// verus-end
    matches!(byte, b'N' | b'n' | b'E' | b'e' | b'S' | b's' | b'W' | b'w')
}
// verus-mirror:end cs2cs_is_hemisphere

#[verifier::external_body]
fn first_dot(text: &str) -> (dot: Option<usize>)
    ensures
        dot matches Some(dot) ==> dot < bytes_of(text).len() && bytes_of(text)[dot as int] == 0x2E,
{
    text.find('.')
}

#[verifier::external_body]
fn owned(text: &str) -> String {
    text.to_owned()
}

// verus-mirror:start cs2cs_strip_fraction_zeros
// prod: fn strip_fraction_zeros(text: &str) -> String {
// verus-begin
fn strip_fraction_zeros(text: &str) -> (result: String)
{
// verus-end
    // prod: let Some(dot) = text.find('.') else {
    let Some(dot) = first_dot(text) else { // verus
        // prod: return text.to_owned();
        return owned(text); // verus
    };
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    let mut end = bytes.len();
    while end > dot + 1 && bytes[end - 1] == b'0'
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            bytes@.len() <= isize::MAX,
            dot < end,
            dot < bytes@.len(),
            boundary(bytes@, end as int),
        decreases end,
        // verus-end
    {
        end -= 1;
    }
    if end == dot + 1 {
        end = dot;
    }
    // prod: text[..end].to_owned()
    owned(cut(text, 0, end)) // verus
}
// verus-mirror:end cs2cs_strip_fraction_zeros

// verus-mirror:start gie_take_tolerance_number
// prod: fn take_tolerance_number(text: &str) -> Option<(f64, &str)> {
// verus-begin
fn take_tolerance_number(text: &str) -> (result: Option<(f64, &str)>)
{
// verus-end
    let mut end = 0;
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    // prod: if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
    if signed(bytes) { // verus
        end = 1;
    }
    let mut saw = false;
    let mut dot = false;
    while end < bytes.len()
        // verus-begin
        invariant
            bytes@ == bytes_of(text),
            utf8(bytes@),
            bytes@.len() <= isize::MAX,
            boundary(bytes@, end as int),
            saw ==> end > 0,
        ensures
            boundary(bytes@, end as int),
            saw ==> end > 0,
        decreases bytes@.len() - end,
        // verus-end
    {
        match bytes[end] {
            b'0'..=b'9' => {
                saw = true;
                end += 1;
            }
            b'_' => end += 1,
            b'.' if !dot => {
                dot = true;
                end += 1;
            }
            // prod: b'e' | b'E' if saw => {
            e if (e == b'e' || e == b'E') && saw => { // verus
                let exp = end + 1;
                let mut cursor = exp;
                if cursor < bytes.len() && (bytes[cursor] == b'+' || bytes[cursor] == b'-') {
                    cursor += 1;
                }
                let digits = cursor;
                while cursor < bytes.len() && bytes[cursor].is_ascii_digit()
                    // verus-begin
                    invariant
                        bytes@ == bytes_of(text),
                        utf8(bytes@),
                        bytes@.len() <= isize::MAX,
                        digits <= cursor,
                        boundary(bytes@, cursor as int),
                    decreases bytes@.len() - cursor,
                    // verus-end
                {
                    cursor += 1;
                }
                if cursor > digits {
                    end = cursor;
                }
                break;
            }
            _ => break,
        }
    }
    if !saw {
        return None;
    }
    // prod: let value = text[..end].replace('_', "").parse().ok()?;
    let value = number_without_underscores(cut(text, 0, end))?; // verus
    // prod: Some((value, &text[end..]))
    Some((value, rest_of(text, end))) // verus
}
// verus-mirror:end gie_take_tolerance_number


} // verus!

fn main() {}
