use vstd::prelude::*;

verus! {

spec fn plain(bytes: Seq<u8>, end: int) -> bool {
    forall|i: int| 0 <= i < end ==> #[trigger] bytes[i] < 0x80
}

uninterp spec fn size(text: &str) -> nat;

#[verifier::external_body]
fn without_underscores(text: &str) -> (kept: Option<Vec<u8>>)
    ensures
        kept matches Some(kept) ==> kept@.len() <= isize::MAX,
{
    unimplemented!()
}

#[verifier::external_body]
fn without_blanks(text: &str) -> (trimmed: (&[u8], usize))
    ensures
        trimmed.0@.len() + trimmed.1 == size(text),
        size(text) <= isize::MAX,
{
    unimplemented!()
}

fn signed(bytes: &[u8]) -> (found: bool)
    ensures
        found ==> bytes@.len() > 0 && bytes@[0] < 0x80,
{
    bytes.len() > 0 && (bytes[0] == b'+' || bytes[0] == b'-')
}

#[verifier::external_body]
fn is_hexadecimal(filtered: &Vec<u8>) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn number_in(filtered: &Vec<u8>, end: usize) -> Option<f64>
    requires
        end <= filtered@.len(),
        plain(filtered@, end as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn head_of(trimmed: &[u8], end: usize) -> &str
    requires
        end <= trimmed@.len(),
        plain(trimmed@, end as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn rest_of<'a>(text: &'a str, trimmed: &[u8], from: usize) -> &'a str
    requires
        from <= size(text),
        trimmed@.len() <= size(text),
        plain(trimmed@, from - (size(text) - trimmed@.len())),
{
    unimplemented!()
}

// verus-mirror:start engine_proj_number
// prod: pub(crate) fn proj_number(text: &str) -> Option<f64> {
// verus-begin
fn proj_number(text: &str) -> Option<f64>
{
// verus-end
    // prod: let text = text.trim();
    // prod: if text.is_empty() {
    // prod: return None;
    // prod: }
    // prod: let mut filtered = String::new();
    // prod: for ch in text.chars() {
    // prod: if ch != '_' {
    // prod: filtered.push(ch);
    // prod: }
    // prod: }
    let filtered = without_underscores(text)?; // verus
    let mut end = 0;
    // prod: let bytes = filtered.as_bytes();
    let bytes = filtered.as_slice(); // verus
    // prod: if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
    if signed(bytes) { // verus
        end = 1;
    }
    let mut saw_digit = false;
    let mut saw_dot = false;
    while end < bytes.len()
        // verus-begin
        invariant
            end <= bytes@.len() <= isize::MAX,
            plain(bytes@, end as int),
            saw_digit ==> end > 0,
        ensures
            end <= bytes@.len(),
            plain(bytes@, end as int),
            saw_digit ==> end > 0,
        decreases bytes@.len() - end,
        // verus-end
    {
        match bytes[end] {
            b'0'..=b'9' => {
                saw_digit = true;
                end += 1;
            }
            b'.' if !saw_dot => {
                saw_dot = true;
                end += 1;
            }
            // prod: b'e' | b'E' if saw_digit => {
            e if (e == b'e' || e == b'E') && saw_digit => { // verus
                end += 1;
                if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
                    end += 1;
                }
                let exp = end;
                while end < bytes.len() && bytes[end].is_ascii_digit()
                    // verus-begin
                    invariant
                        exp <= end <= bytes@.len() <= isize::MAX,
                        plain(bytes@, end as int),
                    decreases bytes@.len() - end,
                    // verus-end
                {
                    end += 1;
                }
                if end == exp {
                    end -= 1;
                    // prod: if bytes.get(end) == Some(&b'+') || bytes.get(end) == Some(&b'-') {
                    if bytes[end] == b'+' || bytes[end] == b'-' { // verus
                        end -= 1;
                    }
                }
                break;
            }
            _ => break,
        }
    }
    // C's `strtod` reads `0x10` as 16.
    // prod: let digits = filtered.trim_start_matches(['+', '-']);
    // prod: let hexadecimal = digits.starts_with("0x") || digits.starts_with("0X");
    let hexadecimal = is_hexadecimal(&filtered); // verus
    if !saw_digit || hexadecimal {
        return None;
    }
    // prod: filtered[..end].parse().ok()
    number_in(&filtered, end) // verus
}
// verus-mirror:end engine_proj_number

// verus-mirror:start engine_take_number
fn take_number(text: &str) -> Option<(f64, &str)> {
    // prod: let trimmed = text.trim_start();
    // prod: let offset = text.len() - trimmed.len();
    let (trimmed, offset) = without_blanks(text); // verus
    let mut end = 0;
    // prod: let bytes = trimmed.as_bytes();
    let bytes = trimmed; // verus
    // prod: if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
    if signed(bytes) { // verus
        end = 1;
    }
    let mut saw = false;
    let mut dot = false;
    while end < bytes.len()
        // verus-begin
        invariant
            end <= bytes@.len() <= isize::MAX,
            plain(bytes@, end as int),
            saw ==> end > 0,
        ensures
            end <= bytes@.len(),
            plain(bytes@, end as int),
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
                let mark = end;
                end += 1;
                if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
                    end += 1;
                }
                let exp = end;
                while end < bytes.len() && bytes[end].is_ascii_digit()
                    // verus-begin
                    invariant
                        exp <= end <= bytes@.len() <= isize::MAX,
                        plain(bytes@, end as int),
                    decreases bytes@.len() - end,
                    // verus-end
                {
                    end += 1;
                }
                if end == exp {
                    end = mark;
                }
                break;
            }
            _ => break,
        }
    }
    if !saw {
        return None;
    }
    // prod: let value = proj_number(&trimmed[..end])?;
    let value = proj_number(head_of(trimmed, end))?; // verus
    // prod: Some((value, &text[offset + end..]))
    Some((value, rest_of(text, trimmed, offset + end))) // verus
}
// verus-mirror:end engine_take_number

} // verus!

fn main() {}
