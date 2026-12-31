use vstd::prelude::*;

verus! {

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option is None ==> !result,
;

const MAX_WORK: usize = 64;

const VM: [f64; 3] = [
    0.017_453_292_519_943_296,
    0.000_290_888_208_665_721_6,
    0.000_004_848_136_811_095_36,
];

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn unreadable() -> f64 {
    f64::INFINITY
}

#[verifier::external_body]
fn symbol_at(work: &Vec<u8>, pos: usize) -> (index: Option<usize>)
    ensures
        index matches Some(index) ==> index < 8 && pos < work@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn first_d(text: &[u8]) -> (cut: usize)
    ensures
        cut <= text@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn number_in(text: &[u8]) -> f64 {
    unimplemented!()
}

// verus-mirror:start dms_dmstor_with_end
// prod: pub fn dmstor_with_end(text: &[u8]) -> (f64, usize) {
// verus-begin
pub fn dmstor_with_end(text: &[u8]) -> (result: (f64, usize))
    requires
        text@.len() <= isize::MAX,
    ensures
        result.1 <= text@.len(),
{
// verus-end
    let bytes = text;
    let mut start = 0;
    // prod: while bytes.get(start).is_some_and(u8::is_ascii_whitespace) {
    // verus-begin
    while bytes.get(start).is_some_and(|byte: &u8| byte.is_ascii_whitespace())
        invariant
            start <= bytes@.len() <= isize::MAX,
        decreases bytes@.len() - start,
    {
    // verus-end
        start += 1;
    }
    let mut work = Vec::new();
    let mut index = start;
    // prod: while work.len() < MAX_WORK - 1
    // prod: && bytes
    // prod: .get(index)
    // prod: .is_some_and(|&c| c.is_ascii_graphic() || c == 0xC2 || c == 0xB0)
    // prod: {
    // verus-begin
    while work.len() < MAX_WORK - 1 && index < bytes.len() && (bytes[index].is_ascii_graphic() || bytes[index] == 0xC2
        || bytes[index] == 0xB0)
        invariant
            bytes@.len() <= isize::MAX,
            start + work@.len() == index,
            work@.len() < MAX_WORK,
            index <= bytes@.len(),
        decreases bytes@.len() - index,
    {
    // verus-end
        work.push(bytes[index]);
        index += 1;
    }
    let mut pos = 0;
    let mut sign = b'+';
    if let Some(&c) = work.first() {
        if c == b'+' || c == b'-' {
            sign = c;
            pos = 1;
        }
    }
    let mut value = 0.0;
    let mut nl = 0;
    while nl < 3
        // verus-begin
        invariant
            bytes == text,
            bytes@.len() <= isize::MAX,
            pos <= work@.len(),
            work@.len() <= MAX_WORK,
            start + work@.len() <= bytes@.len(),
        ensures
            pos <= work@.len(),
        decreases 3 - nl,
        // verus-end
    {
        // prod: if !work
        // prod: .get(pos)
        // prod: .is_some_and(|c| c.is_ascii_digit() || *c == b'.')
        // prod: {
        if pos >= work.len() || !(work[pos].is_ascii_digit() || work[pos] == b'.') { // verus
            break;
        }
        let (tv, used) = strtod_before_d(&work[pos..]);
        pos += used;
        let mut advance = 1;
        let next = work.get(pos).copied();
        let group = match next {
            Some(b'D' | b'd' | 0xB0) => 0,
            Some(b'\'') => 1,
            Some(b'"') => 2,
            // prod: Some(0xC2) if work.get(pos + 1) == Some(&0xB0) => {
            Some(0xC2) if pos + 1 < work.len() && work[pos + 1] == 0xB0 => { // verus
                advance = 2;
                0
            }
            Some(b'r' | b'R') => {
                if nl != 0 {
                    // prod: return (f64::INFINITY, start + pos);
                    return (unreadable(), start + pos); // verus
                }
                value = tv;
                pos += 1;
                break;
            }
            _ => {
                value += tv * VM[nl];
                break;
            }
        };
        if group < nl {
            // prod: return (f64::INFINITY, start + pos);
            return (unreadable(), start + pos); // verus
        }
        value += tv * VM[group];
        pos += advance;
        nl = group + 1;
    }
    // prod: if let Some(index) = work
    // prod: .get(pos)
    // prod: .and_then(|c| SYMBOLS.iter().position(|s| s == c))
    // prod: {
    if let Some(index) = symbol_at(&work, pos) { // verus
        sign = if index >= 4 { b'-' } else { b'+' };
        pos += 1;
    }
    if sign == b'-' {
        // prod: value = -value;
        value = minus(value); // verus
    }
    (value, start + pos)
}
// verus-mirror:end dms_dmstor_with_end

// verus-mirror:start dms_strtod_before_d
// prod: fn strtod_before_d(text: &[u8]) -> (f64, usize) {
// verus-begin
fn strtod_before_d(text: &[u8]) -> (result: (f64, usize))
    requires
        text@.len() <= isize::MAX,
    ensures
        result.1 <= text@.len(),
{
// verus-end
    // prod: let cut = text
    // prod: .iter()
    // prod: .position(|&c| c == b'd' || c == b'D')
    // prod: .unwrap_or(text.len());
    let cut = first_d(text); // verus
    strtod(&text[..cut])
}
// verus-mirror:end dms_strtod_before_d

// verus-mirror:start dms_strtod
// prod: pub fn strtod(text: &[u8]) -> (f64, usize) {
// verus-begin
pub fn strtod(text: &[u8]) -> (result: (f64, usize))
    requires
        text@.len() <= isize::MAX,
    ensures
        result.1 <= text@.len(),
{
// verus-end
    let mut i = 0;
    // prod: while text.get(i).is_some_and(u8::is_ascii_whitespace) {
    // verus-begin
    while text.get(i).is_some_and(|byte: &u8| byte.is_ascii_whitespace())
        invariant
            i <= text@.len() <= isize::MAX,
        decreases text@.len() - i,
    {
    // verus-end
        i += 1;
    }
    let number_start = i;
    if matches!(text.get(i), Some(b'+' | b'-')) {
        i += 1;
    }
    let digits_start = i;
    while text.get(i).is_some_and(u8::is_ascii_digit)
        // verus-begin
        invariant
            digits_start <= i <= text@.len() <= isize::MAX,
            number_start <= digits_start,
        decreases text@.len() - i,
        // verus-end
    {
        i += 1;
    }
    let mut digits = i - digits_start;
    if text.get(i) == Some(&b'.') {
        i += 1;
        let fraction = i;
        while text.get(i).is_some_and(u8::is_ascii_digit)
            // verus-begin
            invariant
                fraction <= i <= text@.len() <= isize::MAX,
                number_start <= digits_start,
                digits_start < fraction,
                digits <= fraction,
            decreases text@.len() - i,
            // verus-end
        {
            i += 1;
        }
        digits += i - fraction;
    }
    if digits == 0 {
        return (0.0, 0);
    }
    if matches!(text.get(i), Some(b'e' | b'E')) {
        let mut j = i + 1;
        if matches!(text.get(j), Some(b'+' | b'-')) {
            j += 1;
        }
        let exponent = j;
        while text.get(j).is_some_and(u8::is_ascii_digit)
            // verus-begin
            invariant
                exponent <= j <= text@.len() <= isize::MAX,
            decreases text@.len() - j,
            // verus-end
        {
            j += 1;
        }
        if j > exponent {
            i = j;
        }
    }
    // prod: let value = std::str::from_utf8(&text[number_start..i])
    // prod: .ok()
    // prod: .and_then(|s| s.parse::<f64>().ok())
    // prod: .unwrap_or(0.0);
    let value = number_in(&text[number_start..i]); // verus
    (value, i)
}
// verus-mirror:end dms_strtod

} // verus!

fn main() {}
