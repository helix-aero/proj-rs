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

pub assume_specification[ String::len ](text: &String) -> (bytes: usize)
    ensures
        bytes == encode_utf8(text@).len(),
;

pub assume_specification[ String::truncate ](text: &mut String, to: usize)
    requires
        to <= encode_utf8(old(text)@).len() ==> is_char_boundary(encode_utf8(old(text)@), to as int),
;

#[verifier::external_body]
fn place_of(text: &str, pattern: &str, length: usize) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + length <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), at as int)
            && is_char_boundary(text.spec_bytes(), at + length),
{
    text.find(pattern)
}

#[verifier::external_body]
fn characters(text: &str) -> (chars: Vec<char>)
    ensures
        chars@.len() <= text.spec_bytes().len(),
{
    text.chars().collect()
}

#[verifier::external_body]
fn spells(chars: &Vec<char>, index: usize, word: &str) -> bool
    requires
        index + word.spec_bytes().len() <= usize::MAX,
{
    unimplemented!()
}

#[verifier::external_body]
fn last_is_no_digit(text: &str) -> bool {
    text.chars().last().is_some_and(|last| !last.is_ascii_digit())
}

// verus-mirror:start factory_canonical_search_name
fn canonical_search_name(name: &str) -> String {
    // prod: let chars: Vec<char> = name.chars().collect();
    let chars: Vec<char> = characters(name); // verus
    // prod: let at = |index: usize| chars.get(index).copied().unwrap_or('\0');
    let at = |index: usize| -> char { if index < chars.len() { chars[index] } else { '\0' } }; // verus
    // prod: let word_at = |index: usize, word: &str| {
    // prod: word.chars()
    // prod: .enumerate()
    // prod: .all(|(offset, expected)| at(index + offset).to_ascii_lowercase() == expected)
    // prod: };
    // verus-begin
    let word_at = |index: usize, word: &str| -> bool
        requires index <= isize::MAX,
        { spells(&chars, index, word) };
    // verus-end
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len()
        // verus-begin
        invariant
            chars@.len() <= isize::MAX,
            forall|index: usize| #[trigger] call_requires(at, (index,)),
            forall|index: usize, word: &str| index <= isize::MAX ==> #[trigger] call_requires(word_at, (index, word)),
        decreases if i < chars@.len() { chars@.len() - i } else { 0 },
        // verus-end
    {
        let ch = chars[i].to_ascii_lowercase();
        if ch == ' ' && at(i + 1) == '+' && at(i + 2) == ' ' {
            i += 3;
            continue;
        }
        // "19dd" is canonicalized as "dd".
        if ch == '1'
            // prod: && out
            // prod: .chars()
            // prod: .last()
            // prod: .is_some_and(|last| !last.is_ascii_digit())
            && last_is_no_digit(&out) // verus
            && at(i + 1) == '9'
            && at(i + 2).is_ascii_digit()
            && at(i + 3).is_ascii_digit()
        {
            i += 2;
            continue;
        }
        // The bigger differences of `Identifier::canonicalizeName`: "zone" and "height" after a
        // separator are dropped; "north" and "south" after a separator or a digit are shortened
        // to their first letter.
        let after_separator = i > 0 && is_ignored_search_char(chars[i - 1]);
        if after_separator && (word_at(i, "zone") || word_at(i, "height")) {
            i += if word_at(i, "zone") { 4 } else { 6 };
            continue;
        }
        let after_separator_or_digit = after_separator || (i > 0 && chars[i - 1].is_ascii_digit());
        if after_separator_or_digit && (word_at(i, "north") || word_at(i, "south")) {
            out.push(ch);
            i += 5;
            continue;
        }
        if word_at(i, "_intlfeet") && at(i + 9) == '\0' {
            out.push_str("feet");
            break;
        }
        if !is_ignored_search_char(ch) {
            out.push(ch);
        }
        i += 1;
    }
    out
}
// verus-mirror:end factory_canonical_search_name

// verus-mirror:start factory_is_ignored_search_char
fn is_ignored_search_char(ch: char) -> bool {
    matches!(ch, ' ' | '_' | '-' | '/' | '(' | ')' | '.' | '&' | ',')
}
// verus-mirror:end factory_is_ignored_search_char

#[verifier::external_body]
fn text_of(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

spec fn opens(line: &str, section: &str) -> bool {
    let after = section.spec_bytes().len() as int + 1;
    after < line.spec_bytes().len() && line.spec_bytes()[after] == 0x3E
}

#[verifier::external_body]
fn is_named(bytes: &[u8], last: usize, section: &str) -> bool {
    bytes.get(1..=last) == Some(section.as_bytes())
}

// verus-mirror:start info_opens_section
// prod: fn opens_section(line: &str, section: &str) -> bool {
// verus-begin
fn opens_section(line: &str, section: &str) -> (found: bool)
    ensures
        found ==> opens(line, section),
{
// verus-end
    let bytes = line.as_bytes();
    let n = section.len();
    bytes.first() == Some(&b'<')
        && bytes.get(n + 1) == Some(&b'>')
        // prod: && bytes.get(1..=n) == Some(section.as_bytes())
        && is_named(bytes, n, section) // verus
}
// verus-mirror:end info_opens_section

#[verifier::external_body]
struct Lines<'a> {
    inner: std::str::Lines<'a>,
}

impl<'a> Lines<'a> {
    uninterp spec fn left(&self) -> nat;

    #[verifier::external_body]
    fn next(&mut self) -> (line: Option<&'a str>)
        ensures
            line is Some ==> final(self).left() < old(self).left(),
    {
        unimplemented!()
    }

    fn opening(&mut self, section: &str) -> (header: Option<&'a str>)
        ensures
            header matches Some(header) ==> opens(header, section),
    {
        while let Some(line) = self.next()
            decreases self.left(),
        {
            if opens_section(line, section) {
                return Some(line);
            }
        }
        None
    }
}

#[verifier::external_body]
fn lines_of(text: &String) -> Lines<'_> {
    unimplemented!()
}

// verus-mirror:start info_section_text
fn section_text(bytes: &[u8], section: &str) -> Option<String> {
    // prod: let text = String::from_utf8_lossy(bytes);
    let text = text_of(bytes); // verus
    // prod: let mut lines = text.lines().map(chomp);
    let mut lines = lines_of(&text); // verus
    // prod: let header = lines.find(|line| opens_section(line, section))?;
    let header = lines.opening(section)?; // verus
    // verus-begin
    proof {
        is_char_boundary_iff_not_is_continuation_byte(header.spec_bytes(), section.spec_bytes().len() as int + 1);
        next_char(header.spec_bytes(), section.spec_bytes().len() as int + 1);
    }
    // verus-end
    let mut buffer = header[section.len() + 2..].to_owned();
    loop
        decreases lines.left(), // verus
    {
        // prod: if let Some(cut) = buffer.find('<') {
        if let Some(cut) = place_of(&buffer, "<", 1) { // verus
            buffer.truncate(cut);
            break;
        }
        match lines.next() {
            Some(line) => {
                buffer.push(' ');
                buffer.push_str(line);
            }
            None => break,
        }
    }
    Some(buffer)
}
// verus-mirror:end info_section_text

fn main() {
}

} // verus!
