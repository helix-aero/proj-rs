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

pub assume_specification[ String::len ](text: &String) -> (bytes: usize)
    ensures
        bytes == encode_utf8(text@).len(),
;

pub assume_specification[ String::with_capacity ](bytes: usize) -> (text: String)
    ensures
        text@.len() == 0,
;

pub assume_specification[ str::trim_end ](text: &str) -> &str;

pub assume_specification<T: Default>[ std::mem::take::<T> ](place: &mut T) -> T;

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
struct Letters<'a> {
    inner: std::iter::Peekable<std::str::Chars<'a>>,
}

impl<'a> Letters<'a> {
    uninterp spec fn left(&self) -> nat;

    #[verifier::external_body]
    fn next(&mut self) -> (ch: Option<char>)
        ensures
            ch is Some ==> final(self).left() < old(self).left(),
            ch is None ==> final(self).left() == old(self).left(),
    {
        self.inner.next()
    }

    #[verifier::external_body]
    fn peek(&mut self) -> (ch: Option<&char>)
        ensures
            final(self).left() == old(self).left(),
    {
        self.inner.peek()
    }
}

#[verifier::external_body]
fn letters(text: &str) -> Letters<'_> {
    Letters { inner: text.chars().peekable() }
}

#[verifier::external_body]
fn ends_with(text: &str, wanted: char) -> (found: bool)
    ensures
        found ==> text@.len() > 0 && text@.last() == wanted,
{
    text.ends_with(wanted)
}

#[verifier::external_body]
fn contains(text: &str, wanted: char) -> bool {
    text.contains(wanted)
}

#[verifier::external_body]
fn place_of(text: &str, pattern: &str, length: usize) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + length <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), at as int)
            && is_char_boundary(text.spec_bytes(), at + length),
{
    text.find(pattern)
}

#[verifier::external_body]
fn with_fifteen_decimals(value: f64) -> String {
    format!("{value:.15}")
}

#[verifier::external_body]
fn without_a_suffix<'a>(body: &'a str) -> (shorter: Option<&'a str>)
    ensures
        shorter matches Some(shorter) ==> shorter.spec_bytes().len() < body.spec_bytes().len() && is_char_boundary(
            body.spec_bytes(),
            shorter.spec_bytes().len() as int,
        ) && shorter.spec_bytes() == body.spec_bytes()[0..shorter.spec_bytes().len() as int],
{
    ["(m)", "(ftUS)", "(E-N)", "(N-E)"].iter().find_map(|suffix| body.strip_suffix(suffix))
}

#[verifier::external_body]
fn after_a_quote<'a>(name: &'a str) -> Option<&'a str> {
    name.strip_prefix('"')
}

#[verifier::external_body]
fn after_prefix<'a>(text: &'a str, prefix: &str) -> Option<&'a str> {
    text.strip_prefix(prefix)
}

#[verifier::external_body]
fn same(a: &str, b: &str) -> bool {
    a == b
}

#[verifier::external_body]
fn characters(text: &str) -> (chars: Vec<char>)
    ensures
        chars@.len() <= text.spec_bytes().len(),
{
    text.chars().collect()
}

// verus-mirror:start words_shrink
// prod: pub(crate) fn shrink(text: &str) -> String {
pub(crate) fn shrink(text: &str) -> String { // verus
    let mut collapsed = String::with_capacity(text.len());
    let mut blank = false;
    let mut quoted = false;
    // prod: let mut chars = text.chars().peekable();
    let mut chars = letters(text); // verus
    while let Some(mut ch) = chars.next()
        decreases chars.left(), // verus
    {
        if quoted {
            if ch == '"' && chars.peek() == Some(&'"') {
                collapsed.push(ch);
                chars.next();
            } else if ch == '"' {
                quoted = false;
            }
            collapsed.push(ch);
            continue;
        }
        if ch == '+' && (collapsed.is_empty() || blank) {
            ch = ' ';
        }
        // prod: if ch == '"' && collapsed.ends_with('=') {
        if ch == '"' && ends_with(&collapsed, '=') { // verus
            quoted = true;
            blank = false;
            collapsed.push(ch);
        } else if ch.is_whitespace() || ch == ';' {
            if !blank && !collapsed.is_empty() {
                collapsed.push(' ');
            }
            blank = true;
        } else {
            blank = false;
            collapsed.push(ch);
        }
    }
    let mut out = String::with_capacity(collapsed.len());
    for ch in collapsed.chars() {
        if out.is_empty() {
            out.push(ch);
        } else if ch == '=' || ch == ',' {
            // prod: if out.ends_with(' ') {
            if ends_with(&out, ' ') { // verus
                out.pop();
            }
            out.push(ch);
        // prod: } else if !(ch == ' ' && (out.ends_with('=') || out.ends_with(','))) {
        } else if !(ch == ' ' && (ends_with(&out, '=') || ends_with(&out, ','))) { // verus
            out.push(ch);
        }
    }
    out.trim_end().to_owned()
}
// verus-mirror:end words_shrink

// verus-mirror:start words_split
pub(crate) fn split(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut current = String::new();
    let mut in_string = false;
    // prod: let mut chars = text.chars().peekable();
    let mut chars = letters(text); // verus
    while let Some(ch) = chars.next()
        decreases chars.left(), // verus
    {
        if in_string {
            current.push(ch);
            if ch == '"' {
                if chars.peek() == Some(&'"') {
                    current.push('"');
                    chars.next();
                } else {
                    in_string = false;
                }
            }
        } else if ch == '=' && chars.peek() == Some(&'"') {
            current.push('=');
            current.push('"');
            chars.next();
            in_string = true;
        } else if ch.is_whitespace() {
            if !current.is_empty() {
                words.push(std::mem::take(&mut current));
            }
        } else {
            current.push(ch);
        }
    }
    if !current.is_empty() {
        words.push(current);
    }
    words
}
// verus-mirror:end words_split

// verus-mirror:start words_unquote
pub(crate) fn unquote(word: String) -> String {
    // prod: let Some(equal) = word.find("=\"") else {
    let Some(equal) = place_of(&word, "=\"", 2) else { // verus
        return word;
    };
    // prod: if equal == 0 || !word.ends_with('"') {
    if equal == 0 || !ends_with(&word, '"') { // verus
        return word;
    }
    let mut out = String::with_capacity(word.len());
    // prod: out.push_str(&word[..=equal]);
    out.push_str(up_to(&word, equal)); // verus
    // prod: let mut chars = word[equal + 2..].chars().peekable();
    let mut chars = letters(&word.as_str()[equal + 2..]); // verus
    while let Some(ch) = chars.next()
        decreases chars.left(), // verus
    {
        if ch == '"' {
            if chars.peek() == Some(&'"') {
                chars.next();
            } else {
                break;
            }
        }
        out.push(ch);
    }
    out
}
// verus-mirror:end words_unquote

#[verifier::external_body]
fn up_to(text: &str, last: usize) -> &str
    requires
        last < text.spec_bytes().len(),
{
    &text[..=last]
}

// verus-mirror:start crs_format_f64
fn format_f64(value: f64) -> String {
    // prod: let mut text = format!("{value:.15}");
    let mut text = with_fifteen_decimals(value); // verus
    // prod: if let Some(dot) = text.find('.') {
    if let Some(dot) = place_of(&text, ".", 1) { // verus
        // prod: while text.ends_with('0') && text.len() > dot + 2 {
        // verus-begin
        while ends_with(&text, '0') && text.len() > dot + 2
            invariant
                dot < isize::MAX,
            decreases text@.len(),
        {
        // verus-end
            text.pop();
        }
    }
    text
}
// verus-mirror:end crs_format_f64

mod crs_text {
    use super::*;

    broadcast use super::places::a_text_is_whole_characters;

    // verus-mirror:start crs_text_format_number
    fn format_number(value: f64) -> String {
        // prod: let mut text = format!("{value:.15}");
        let mut text = with_fifteen_decimals(value); // verus
        // prod: if let Some(dot) = text.find('.') {
        if let Some(dot) = place_of(&text, ".", 1) { // verus
            // prod: while text.ends_with('0') && text.len() > dot + 2 {
            // verus-begin
            while ends_with(&text, '0') && text.len() > dot + 2
                invariant
                    dot < isize::MAX,
                decreases text@.len(),
            {
            // verus-end
                text.pop();
            }
        }
        text
    }
    // verus-mirror:end crs_text_format_number
}

// verus-mirror:start wkt_strip_fixed
fn strip_fixed(text: &mut String) {
    // prod: if text.contains('.') {
    if contains(text, '.') { // verus
        // prod: while text.ends_with('0') {
        // verus-begin
        while ends_with(text, '0')
            decreases text@.len(),
        {
        // verus-end
            text.pop();
        }
        // prod: if text.ends_with('.') {
        if ends_with(text, '.') { // verus
            text.pop();
        }
    }
}
// verus-mirror:end wkt_strip_fixed

// verus-mirror:start wkt_morph_name_to_esri
fn morph_name_to_esri(name: &str) -> String {
    let mut body = name;
    // prod: while let Some(prefix) = ["(m)", "(ftUS)", "(E-N)", "(N-E)"]
    // prod: .iter()
    // prod: .find_map(|suffix| body.strip_suffix(suffix))
    // prod: {
    // verus-begin
    proof { assert(name.spec_bytes()[0..name.spec_bytes().len() as int] =~= name.spec_bytes()); }
    while let Some(prefix) = without_a_suffix(body)
        invariant
            body.spec_bytes().len() <= name.spec_bytes().len(),
            is_char_boundary(name.spec_bytes(), body.spec_bytes().len() as int),
            body.spec_bytes() == name.spec_bytes()[0..body.spec_bytes().len() as int],
        decreases body.spec_bytes().len(),
    {
        proof {
            a_cut_of_a_part(name.spec_bytes(), 0, body.spec_bytes().len() as int, prefix.spec_bytes().len() as int);
            assert(prefix.spec_bytes() =~= name.spec_bytes()[0..prefix.spec_bytes().len() as int]);
        }
    // verus-end
        body = prefix;
    }
    let mut out = String::new();
    let mut underscore = false;
    for ch in body.chars() {
        if ch == '+' || ch == '-' || ch.is_ascii_alphanumeric() {
            if underscore && !out.is_empty() {
                out.push('_');
            }
            out.push(ch);
            underscore = false;
        } else {
            underscore = true;
        }
    }
    out.push_str(&name[body.len()..]);
    out
}
// verus-mirror:end wkt_morph_name_to_esri

// verus-mirror:start grammar_tnamerr
fn tnamerr(name: &str) -> String {
    // prod: let Some(rest) = name.strip_prefix('"') else {
    let Some(rest) = after_a_quote(name) else { // verus
        return name.to_owned();
    };
    let mut out = String::new();
    // prod: let mut chars = rest.chars();
    let mut chars = letters(rest); // verus
    while let Some(ch) = chars.next()
        decreases chars.left(), // verus
    {
        match ch {
            '\'' | ',' => return name.to_owned(),
            '\\' => {
                if chars.next() != Some('\\') {
                    return name.to_owned();
                }
                out.push('\\');
            }
            '"' => return out,
            other => out.push(other),
        }
    }
    name.to_owned()
}
// verus-mirror:end grammar_tnamerr

// verus-mirror:start geodetic_inverse_joined_name
fn inverse_joined_name(name: &str) -> String {
    const INVERSE_OF: &str = "Inverse of ";
    const AXIS_2D: &str = "axis order change (2D)";
    const AXIS_3D: &str = "axis order change (geographic3D horizontal)";
    let mut tokens = Vec::new();
    let mut current = String::new();
    let mut in_string = false;
    // prod: let chars: Vec<char> = name.chars().collect();
    let chars: Vec<char> = characters(name); // verus
    let mut index = 0;
    while index < chars.len()
        // verus-begin
        invariant
            index <= chars@.len() <= isize::MAX,
        decreases chars@.len() - index,
        // verus-end
    {
        if in_string {
            current.push(chars[index]);
            if chars[index] == '\'' {
                in_string = false;
            }
        } else if index + 3 < chars.len()
            && chars[index] == ' '
            && chars[index + 1] == '+'
            && chars[index + 2] == ' '
        {
            tokens.push(std::mem::take(&mut current));
            index += 2;
        } else if chars[index] == '\'' {
            in_string = true;
            current.push(chars[index]);
        } else {
            current.push(chars[index]);
        }
        index += 1;
    }
    if !current.is_empty() {
        tokens.push(current);
    }
    let mut result = String::new();
    for token in tokens.iter().rev() {
        if !result.is_empty() {
            result.push_str(" + ");
        }
        // prod: if let Some(rest) = token.strip_prefix(INVERSE_OF) {
        if let Some(rest) = after_prefix(token, INVERSE_OF) { // verus
            result.push_str(rest);
        // prod: } else if token == AXIS_2D || token == AXIS_3D {
        } else if same(token, AXIS_2D) || same(token, AXIS_3D) { // verus
            result.push_str(token);
        } else {
            result.push_str(INVERSE_OF);
            result.push_str(token);
        }
    }
    result
}
// verus-mirror:end geodetic_inverse_joined_name

fn main() {
}

} // verus!
