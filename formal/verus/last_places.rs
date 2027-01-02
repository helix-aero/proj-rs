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


proof fn after_an_ascii_byte(bytes: Seq<u8>, at: int)
    requires
        valid_utf8(bytes),
        0 < at <= bytes.len(),
        bytes[at - 1] < 0x80,
    ensures
        is_char_boundary(bytes, at),
        is_char_boundary(bytes, at - 1),
{
    is_char_boundary_iff_not_is_continuation_byte(bytes, at - 1);
    next_char(bytes, at - 1);
}

proof fn first_letter_is_one_byte(text: Seq<char>)
    requires
        text.len() > 0,
        (text[0] as u32) < 0x80,
    ensures
        encode_utf8(text).len() > 0,
        encode_utf8(text)[0] < 0x80,
{
    let one = seq![text[0]];
    assert(text =~= one + text.drop_first());
    encode_utf8_concat(one, text.drop_first());
    is_ascii_chars_encode_utf8(one);
}

proof fn last_letter_is_one_byte(text: Seq<char>)
    requires
        text.len() > 0,
        (text.last() as u32) < 0x80,
    ensures
        encode_utf8(text).len() > 0,
        encode_utf8(text).last() < 0x80,
{
    let one = seq![text.last()];
    assert(text =~= text.drop_last() + one);
    encode_utf8_concat(text.drop_last(), one);
    is_ascii_chars_encode_utf8(one);
}

spec fn begins_as(text: Seq<u8>, prefix: Seq<u8>) -> bool {
    &&& prefix.len() <= text.len()
    &&& forall|i: int| 0 <= i < prefix.len() && #[trigger] prefix[i] < 0x80 ==> text[i] < 0x80
}

spec fn ends_as(text: Seq<u8>, tail: Seq<u8>) -> bool {
    &&& tail.len() <= text.len()
    &&& tail == text.subrange(text.len() - tail.len(), text.len() as int)
}

proof fn a_prefix_ends_on_a_char(text: Seq<u8>, prefix: Seq<u8>)
    requires
        valid_utf8(text),
        begins_as(text, prefix),
        prefix.len() > 0,
        prefix.last() < 0x80,
    ensures
        is_char_boundary(text, prefix.len() as int),
{
    assert(prefix[prefix.len() - 1] < 0x80);
    after_an_ascii_byte(text, prefix.len() as int);
}

proof fn bytes_of_the_literals()
    ensures
        "D_".spec_bytes().len() == 2,
        "D_".spec_bytes().last() < 0x80,
        "+".spec_bytes().len() == 1,
        "/".spec_bytes().len() == 1,
{
    reveal_strlit("D_");
    reveal_strlit("+");
    reveal_strlit("/");
    is_ascii_chars_encode_utf8("D_"@);
    is_ascii_chars_encode_utf8("+"@);
    is_ascii_chars_encode_utf8("/"@);
}

pub assume_specification[ String::len ](text: &String) -> (bytes: usize)
    ensures
        bytes == encode_utf8(text@).len(),
;

pub assume_specification[ str::trim ](text: &str) -> &str;

pub assume_specification[ str::trim_start ](text: &str) -> &str;

#[verifier::external_body]
fn bytes_in(text: &str) -> (width: usize)
    ensures
        width == text.spec_bytes().len(),
{
    text.len()
}

#[verifier::external_body]
fn first_bytes(bytes: &[u8], count: usize) -> (head: Option<&[u8]>)
    ensures
        head matches Some(head) ==> count <= bytes@.len() && head@ == bytes@.subrange(0, count as int),
{
    bytes.get(..count)
}

#[verifier::external_body]
fn first_part(text: &str, count: usize) -> (head: Option<&str>)
    ensures
        head matches Some(head) ==> count <= text.spec_bytes().len() && head.spec_bytes() == text.spec_bytes().subrange(
            0,
            count as int,
        ),
{
    text.get(..count)
}

#[verifier::external_body]
fn same_letters(left: &[u8], right: &[u8]) -> (found: bool)
    ensures
        found ==> left@.len() == right@.len() && begins_as(left@, right@),
{
    left.eq_ignore_ascii_case(right)
}

#[verifier::external_body]
fn same(left: &str, right: &str) -> (found: bool)
    ensures
        found ==> left@ == right@,
{
    left == right
}

#[verifier::external_body]
fn owned(text: &str) -> String {
    text.to_owned()
}

mod frames {
    use super::*;

    broadcast use super::places::a_text_is_whole_characters;

    pub struct GeodeticReferenceFrame {
        pub name: String,
    }

    impl GeodeticReferenceFrame {
        fn name(&self) -> (name: &str)
            ensures
                name@ == self.name@,
                name.spec_bytes() == encode_utf8(self.name@),
                valid_utf8(encode_utf8(self.name@)),
                encode_utf8(self.name@).len() <= isize::MAX,
        {
            let name = self.name.as_str();
            proof { a_text_is_whole_characters(name); }
            name
        }
    }

    pub struct DatabaseContext;

    #[verifier::external_body]
    fn equivalent_name_bigger_differences(left: &str, right: &str) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn names_alias(
        left: &GeodeticReferenceFrame,
        left_name: &str,
        right: &GeodeticReferenceFrame,
        right_name: &str,
        db: &DatabaseContext,
    ) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn compare(left: &str, right: &str) -> bool {
        unimplemented!()
    }

// verus-mirror:start equiv_starts_with_ci
// prod: fn starts_with_ci(text: &str, prefix: &str) -> bool {
// verus-begin
fn starts_with_ci(text: &str, prefix: &str) -> (found: bool)
    ensures
        found ==> begins_as(text.spec_bytes(), prefix.spec_bytes()),
{
// verus-end
    // prod: text.as_bytes()
    // prod: .get(..prefix.len())
    // prod: .is_some_and(|head| head.eq_ignore_ascii_case(prefix.as_bytes()))
    match first_bytes(text.as_bytes(), bytes_in(prefix)) { Some(head) => same_letters(head, prefix.as_bytes()), None => false } // verus
}
// verus-mirror:end equiv_starts_with_ci

// verus-mirror:start equiv_has_prefix_ci
// prod: fn has_prefix_ci(text: &str, prefix: &str) -> bool {
// verus-begin
fn has_prefix_ci(text: &str, prefix: &str) -> (found: bool)
    ensures
        found ==> begins_as(text.spec_bytes(), prefix.spec_bytes()),
{
// verus-end
    // prod: text.get(..prefix.len())
    // prod: .is_some_and(|head| head.eq_ignore_ascii_case(prefix))
    match first_part(text, bytes_in(prefix)) { Some(head) => same_letters(head.as_bytes(), prefix.as_bytes()), None => false } // verus
}
// verus-mirror:end equiv_has_prefix_ci

// verus-mirror:start identify_has_d_prefix
// prod: fn has_d_prefix(name: &str) -> bool {
// verus-begin
fn has_d_prefix(name: &str) -> (found: bool)
    ensures
        found ==> begins_as(name.spec_bytes(), "D_".spec_bytes()),
{
// verus-end
    proof { bytes_of_the_literals(); } // verus
    // prod: name.as_bytes()
    // prod: .get(..2)
    // prod: .is_some_and(|head| head.eq_ignore_ascii_case(b"D_"))
    match first_bytes(name.as_bytes(), 2) { Some(head) => same_letters(head, "D_".as_bytes()), None => false } // verus
}
// verus-mirror:end identify_has_d_prefix

proof fn after_d(name: Seq<u8>)
    requires
        valid_utf8(name),
        begins_as(name, "D_".spec_bytes()),
    ensures
        is_char_boundary(name, 2),
        2 <= name.len(),
{
    bytes_of_the_literals();
    a_prefix_ends_on_a_char(name, "D_".spec_bytes());
}

// verus-mirror:start identify_datum_names_match
fn datum_names_match(
    left: &GeodeticReferenceFrame,
    right: &GeodeticReferenceFrame,
    db: &DatabaseContext,
) -> bool {
    let left_prefixed = has_d_prefix(left.name());
    let right_prefixed = has_d_prefix(right.name());
    if left_prefixed && !right_prefixed {
        proof { after_d(encode_utf8(left.name@)); } // verus
        let stripped = &left.name()[2..];
        return equivalent_name_bigger_differences(stripped, right.name())
            || names_alias(left, stripped, right, right.name(), db);
    }
    if right_prefixed && !left_prefixed {
        proof { after_d(encode_utf8(right.name@)); } // verus
        let stripped = &right.name()[2..];
        return equivalent_name_bigger_differences(left.name(), stripped)
            || names_alias(left, left.name(), right, stripped, db);
    }
    names_alias(left, left.name(), right, right.name(), db)
}
// verus-mirror:end identify_datum_names_match

fn frame_names_equivalent_by_db(this: &GeodeticReferenceFrame, other: &GeodeticReferenceFrame) -> bool {
    // verus-mirror:start equiv_frame_names
    let this_prefixed = starts_with_ci(this.name(), "D_");
    let other_prefixed = starts_with_ci(other.name(), "D_");
    if this_prefixed && !other_prefixed {
        proof { after_d(encode_utf8(this.name@)); } // verus
        let stripped = &this.name()[2..];
        equivalent_name_bigger_differences(stripped, other.name())
            || compare(stripped, other.name())
    } else if !this_prefixed && other_prefixed {
        proof { after_d(encode_utf8(other.name@)); } // verus
        let stripped = &other.name()[2..];
        equivalent_name_bigger_differences(this.name(), stripped) || compare(this.name(), stripped)
    } else {
        compare(this.name(), other.name())
    }
    // verus-mirror:end equiv_frame_names
}

// verus-mirror:start equiv_datum_alias
fn datum_alias_equivalent(this: &str, other: &str) -> bool {
    // prod: let same_or_unknown = |a: &str, b: &str| a == b || a == "unknown" || b == "unknown";
    let same_or_unknown = |a: &str, b: &str| -> bool { same(a, b) || same(a, "unknown") || same(b, "unknown") }; // verus
    match (has_prefix_ci(this, "D_"), has_prefix_ci(other, "D_")) {
        (true, false) => {
            proof { a_text_is_whole_characters(this); after_d(this.spec_bytes()); } // verus
            let stripped = &this[2..];
            equivalent_name_bigger_differences(stripped, other) || same_or_unknown(stripped, other)
        }
        (false, true) => {
            proof { a_text_is_whole_characters(other); after_d(other.spec_bytes()); } // verus
            let stripped = &other[2..];
            equivalent_name_bigger_differences(this, stripped) || same_or_unknown(this, stripped)
        }
        _ => same_or_unknown(this, other),
    }
}
// verus-mirror:end equiv_datum_alias

}

#[verifier::external_body]
fn without_plus(word: &str) -> (bare: &str)
    ensures
        ends_as(word.spec_bytes(), bare.spec_bytes()),
{
    word.trim_start_matches('+')
}

#[verifier::external_body]
fn after_prefix<'a>(text: &'a str, prefix: &str) -> (rest: Option<&'a str>)
    ensures
        rest matches Some(rest) ==> ends_as(text.spec_bytes(), rest.spec_bytes()),
{
    text.strip_prefix(prefix)
}

#[verifier::external_body]
fn ends_with(text: &str, letter: char) -> (found: bool)
    ensures
        found ==> text@.len() > 0 && text@.last() == letter,
{
    text.ends_with(letter)
}

#[verifier::external_body]
fn with_a_u(word: &str) -> String {
    format!("{word}u")
}

spec fn ends_in_ascii(text: &str) -> bool {
    text.spec_bytes().len() > 0 && text.spec_bytes().last() < 0x80
}

        // verus-mirror:start height_axis_is_down
        // prod: let is_down = |word: &str| {
        // verus-begin
        fn is_down(word: &str) -> (found: bool)
            ensures
                found ==> ends_in_ascii(word),
        {
        // verus-end
            // prod: bare(word)
            // prod: .strip_prefix("axis=")
            // prod: .is_some_and(|axis| axis.len() == 3 && axis.ends_with('d'))
            // verus-begin
            let bare = without_plus(word);
            match after_prefix(bare, "axis=") {
                Some(axis) => {
                    proof {
                        if axis@.len() > 0 && axis@.last() == 'd' {
                            last_letter_is_one_byte(axis@);
                        }
                    }
                    bytes_in(axis) == 3 && ends_with(axis, 'd')
                },
                None => false,
            }
            // verus-end
        // prod: };
        } // verus
        // verus-mirror:end height_axis_is_down

fn turned_up(word: &str) -> String {
                // verus-mirror:start height_axis_turned_up
                if is_down(word) {
                    proof { after_an_ascii_byte(word.spec_bytes(), word.spec_bytes().len() as int); } // verus
                    // prod: format!("{}u", &word[..word.len() - 1])
                    with_a_u(&word[..bytes_in(word) - 1]) // verus
                } else {
                    // prod: (*word).to_owned()
                    owned(word) // verus
                }
                // verus-mirror:end height_axis_turned_up
}

#[verifier::external_body]
fn place_of(text: &str, piece: &str) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + piece.spec_bytes().len() <= text.spec_bytes().len() && is_char_boundary(
            text.spec_bytes(),
            at as int,
        ) && is_char_boundary(text.spec_bytes(), at + piece.spec_bytes().len()),
{
    text.find(piece)
}

#[verifier::external_body]
fn byte_at(text: &str, at: usize) -> (byte: Option<u8>)
    ensures
        byte matches Some(byte) ==> at < text.spec_bytes().len() && byte == text.spec_bytes()[at as int],
{
    text.as_bytes().get(at).copied()
}

fn name_after_sign(last: &String, mut name: String) -> String {
            // verus-mirror:start projinfo_name_after_sign
            // prod: if last == "+" || last == "/" {
            if same(last.as_str(), "+") || same(last.as_str(), "/") { // verus
                // prod: if let Some(pos) = name.find(last.as_str()) {
                if let Some(pos) = place_of(name.as_str(), last.as_str()) { // verus
                    proof { bytes_of_the_literals(); } // verus
                    // prod: if name.as_bytes().get(pos + 1) == Some(&b' ') {
                    if let Some(b' ') = byte_at(name.as_str(), pos + 1) { // verus
                        proof { after_an_ascii_byte(encode_utf8(name@), pos + 2); } // verus
                        // prod: name = name[pos + 2..].to_owned();
                        name = owned(&name.as_str()[pos + 2..]); // verus
                    }
                }
            }
            // verus-mirror:end projinfo_name_after_sign
    name
}

#[verifier::external_body]
fn first_char(text: &str) -> (letter: Option<char>)
    ensures
        letter matches Some(letter) ==> text@.len() > 0 && letter == text@[0],
{
    text.chars().next()
}

#[verifier::external_body]
fn last_char(text: &str) -> (letter: Option<char>)
    ensures
        letter matches Some(letter) ==> text@.len() > 0 && letter == text@.last(),
{
    text.chars().last()
}

#[verifier::external_body]
fn is_in(letter: char, list: &str) -> (found: bool)
    ensures
        found ==> list@.contains(letter),
{
    list.contains(letter)
}

proof fn a_hemisphere_is_one_byte(letter: char)
    requires
        "NSEWnsew"@.contains(letter),
    ensures
        (letter as u32) < 0x80,
{
    reveal_strlit("NSEWnsew");
}

#[verifier::external_body]
fn joined(text: &str, letter: char) -> String {
    format!("{text}{letter}")
}

#[verifier::external_body]
fn text_of(letter: char) -> String {
    letter.to_string()
}

#[verifier::external_body]
fn no_text() -> String {
    String::new()
}

fn hemisphere_last(mut s: String) -> String {
    // verus-mirror:start serve_hemisphere_first
    // prod: if let Some(first) = s.chars().next().filter(|c| HEMISPHERES.contains(*c)) {
    // verus-begin
    let start = first_char(s.as_str());
    if start.is_some() && is_in(start.unwrap(), "NSEWnsew") {
        let first = start.unwrap();
        proof {
            a_hemisphere_is_one_byte(first);
            first_letter_is_one_byte(s@);
            encode_utf8_valid_utf8(s@);
            after_an_ascii_byte(encode_utf8(s@), 1);
        }
    // verus-end
        // prod: s = format!("{}{first}", s[1..].trim());
        s = joined(s.as_str()[1..].trim(), first); // verus
    }
    // verus-mirror:end serve_hemisphere_first
    s
}

fn groups_and_hemisphere(s: &String) -> (String, String) {
        // verus-mirror:start serve_hemisphere_last
        // prod: let (groups, hemisphere) = match s.chars().last() {
        let (groups, hemisphere) = match last_char(s.as_str()) { // verus
            // prod: Some(c) if HEMISPHERES.contains(c) => {
            Some(c) if is_in(c, "NSEWnsew") => { // verus
                // verus-begin
                proof {
                    a_hemisphere_is_one_byte(c);
                    last_letter_is_one_byte(s@);
                    encode_utf8_valid_utf8(s@);
                    after_an_ascii_byte(encode_utf8(s@), encode_utf8(s@).len() as int);
                }
                // verus-end
                // prod: (s[..s.len() - 1].trim().to_owned(), c.to_string())
                (owned(s.as_str()[..s.len() - 1].trim()), text_of(c)) // verus
            }
            // prod: _ => (s.clone(), String::new()),
            _ => (s.clone(), no_text()), // verus
        };
        // verus-mirror:end serve_hemisphere_last
    (groups, hemisphere)
}

spec fn alike(text: Seq<u8>, prefix: Seq<u8>) -> bool {
    &&& prefix.len() <= text.len()
    &&& forall|i: int|
        #![trigger text[i]]
        #![trigger prefix[i]]
        0 <= i < prefix.len() ==> text[i] == prefix[i] || (text[i] < 0x80 && prefix[i] < 0x80)
}

proof fn the_same_letters_end_on_a_char(text: Seq<u8>, prefix: Seq<u8>)
    requires
        valid_utf8(text),
        valid_utf8(prefix),
        alike(text, prefix),
    ensures
        is_char_boundary(text, prefix.len() as int),
    decreases prefix.len(),
{
    reveal_with_fuel(is_char_boundary, 2);
    if prefix.len() > 0 {
        reveal_with_fuel(valid_utf8, 2);
        first_scalar_ends_on_a_char(prefix);
        first_scalar_ends_on_a_char(text);
        let first = length_of_first_scalar(prefix);
        assert(text[0] == prefix[0] || (text[0] < 0x80 && prefix[0] < 0x80));
        assert(length_of_first_scalar(text) == first);
        let rest = pop_first_scalar(text);
        let less = pop_first_scalar(prefix);
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] rest[i] == less[i] || (rest[i] < 0x80 && less[i]
            < 0x80) by {
            assert(rest[i] == text[i + first]);
            assert(less[i] == prefix[i + first]);
        }
        the_same_letters_end_on_a_char(rest, less);
    }
}

proof fn after_a_prefix(text: &str, prefix: &str)
    requires
        alike(text.spec_bytes(), prefix.spec_bytes()),
    ensures
        is_char_boundary(text.spec_bytes(), prefix.spec_bytes().len() as int),
{
    a_text_is_whole_characters(text);
    a_text_is_whole_characters(prefix);
    the_same_letters_end_on_a_char(text.spec_bytes(), prefix.spec_bytes());
}

#[verifier::external_body]
fn equal_but_case(left: &[u8], right: &[u8]) -> (found: bool)
    ensures
        found ==> left@.len() == right@.len() && alike(left@, right@),
{
    left.eq_ignore_ascii_case(right)
}

#[verifier::external_body]
fn starts_with(text: &str, prefix: &str) -> (found: bool)
    ensures
        found ==> prefix.spec_bytes().len() <= text.spec_bytes().len() && text.spec_bytes().subrange(
            0,
            prefix.spec_bytes().len() as int,
        ) == prefix.spec_bytes(),
{
    text.starts_with(prefix)
}

proof fn a_prefix_is_alike(text: Seq<u8>, prefix: Seq<u8>)
    requires
        prefix.len() <= text.len(),
        text.subrange(0, prefix.len() as int) == prefix,
    ensures
        alike(text, prefix),
{
    assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] text[i] == prefix[i] by {
        assert(text.subrange(0, prefix.len() as int)[i] == text[i]);
    }
}

enum WktDialect {
    Wkt2_2015,
    NotWkt,
}

#[verifier::external_body]
fn without_blanks(text: &str) -> &str {
    text.trim_start_matches([' ', '\t', '\r', '\n'])
}

// verus-mirror:start wkt_ci_starts
// prod: fn ci_starts(text: &str, prefix: &str) -> bool {
// verus-begin
fn ci_starts(text: &str, prefix: &str) -> (found: bool)
    ensures
        found ==> alike(text.spec_bytes(), prefix.spec_bytes()),
{
// verus-end
    // prod: text.len() >= prefix.len()
    // prod: && text.as_bytes()[..prefix.len()].eq_ignore_ascii_case(prefix.as_bytes())
    bytes_in(text) >= bytes_in(prefix) // verus
        && equal_but_case(&text.as_bytes()[..bytes_in(prefix)], prefix.as_bytes()) // verus
}
// verus-mirror:end wkt_ci_starts

fn wkt2_keyword(wkt: &str, keywords: &[&str]) -> WktDialect {
    // verus-mirror:start wkt_dialect_keyword
    // prod: for keyword in WKT2 {
    for at in 0..keywords.len() { let keyword: &str = keywords[at]; // verus
        if ci_starts(wkt, keyword) {
            proof { after_a_prefix(wkt, keyword); } // verus
            // prod: let rest = &wkt[keyword.len()..];
            let rest = &wkt[bytes_in(keyword)..]; // verus
            // prod: let rest = rest.trim_start_matches([' ', '\t', '\r', '\n']);
            let rest = without_blanks(rest); // verus
            // prod: if rest.starts_with('[') {
            if starts_with(rest, "[") { // verus
                return WktDialect::Wkt2_2015;
            }
        }
    }
    WktDialect::NotWkt
    // verus-mirror:end wkt_dialect_keyword
}

#[verifier::external_body]
fn letters_of_a_keyword(text: &str) -> (count: usize)
    ensures
        count <= text.spec_bytes().len(),
        forall|i: int| 0 <= i < count ==> #[trigger] text.spec_bytes()[i] < 0x80,
{
    text.bytes().take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_').count()
}

// verus-mirror:start json_opens_as_wkt
// prod: pub fn opens_as_wkt(text: &str) -> bool {
// verus-begin
fn opens_as_wkt(text: &str) -> (result: bool)
{
// verus-end
    // prod: let keyword = text
    // prod: .bytes()
    // prod: .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
    // prod: .count();
    let keyword = letters_of_a_keyword(text); // verus
    proof { if keyword > 0 { assert(text.spec_bytes()[keyword - 1] < 0x80); after_an_ascii_byte(text.spec_bytes(), keyword as int); } } // verus
    // prod: keyword > 0 && text[keyword..].trim_start().starts_with('[')
    keyword > 0 && starts_with(text[keyword..].trim_start(), "[") // verus
}
// verus-mirror:end json_opens_as_wkt

enum FactoryError {
    Invalid(String),
}

fn after_ogc_prefix<'a>(text: &'a str, prefixes: &[&str]) -> Result<&'a str, FactoryError> {
    let mut chosen: Option<&str> = None;
    for at in 0..prefixes.len()
        invariant
            chosen matches Some(chosen) ==> alike(text.spec_bytes(), chosen.spec_bytes()),
    {
        let prefix: &str = prefixes[at];
        if starts_with(text, prefix) {
            proof { a_prefix_is_alike(text.spec_bytes(), prefix.spec_bytes()); }
            chosen = Some(prefix);
            break;
        }
    }
    // verus-mirror:start json_ogc_prefix
    // prod: let Some(prefix) = OGC_CRS_URL_PREFIXES
    // prod: .iter()
    // prod: .find(|prefix| text.starts_with(*prefix))
    let Some(prefix) = chosen // verus
    else {
        // prod: return Err(FactoryError::Invalid("invalid OGC CRS URL".to_owned()));
        return Err(FactoryError::Invalid(owned("invalid OGC CRS URL"))); // verus
    };
    proof { after_a_prefix(text, prefix); } // verus
    // prod: let rest = &text[prefix.len()..];
    let rest = &text[bytes_in(prefix)..]; // verus
    // verus-mirror:end json_ogc_prefix
    Ok(rest)
}

#[verifier::external_body]
fn contains(text: &str, letter: char) -> bool {
    text.contains(letter)
}

#[verifier::external_body]
fn digits_of(text: &str) -> String {
    text.chars().take_while(char::is_ascii_digit).collect()
}

#[verifier::external_body]
fn number_of(digits: &String) -> Option<u32> {
    digits.parse().ok()
}

#[verifier::external_body]
fn text_of_number(number: u32) -> String {
    number.to_string()
}

fn utm_south_code(name: String, mut code: String) -> String {
                // verus-mirror:start wkt_utm_south_code
                let prefix = "UTM zone ";
                // prod: if name.len() > prefix.len()
                if name.len() > bytes_in(prefix) // verus
                    // prod: && name.as_bytes()[..prefix.len()].eq_ignore_ascii_case(prefix.as_bytes())
                    && equal_but_case(&name.as_str().as_bytes()[..bytes_in(prefix)], prefix.as_bytes()) // verus
                    // prod: && name.contains('S')
                    && contains(name.as_str(), 'S') // verus
                {
                    // verus-begin
                    let whole = name.as_str();
                    proof { after_a_prefix(whole, prefix); }
                    // verus-end
                    // prod: let digits: String = name[prefix.len()..]
                    // prod: .chars()
                    // prod: .take_while(char::is_ascii_digit)
                    // prod: .collect();
                    let digits: String = digits_of(&whole[bytes_in(prefix)..]); // verus
                    // prod: if let Ok(zone @ 1..=60) = digits.parse::<u32>() {
                    if let Some(zone @ 1..=60) = number_of(&digits) { // verus
                        // prod: code = (16100 + zone).to_string();
                        code = text_of_number(16100 + zone); // verus
                    }
                }
                // verus-mirror:end wkt_utm_south_code
    code
}

#[verifier::external_body]
fn starts_with_tag(line: &str, tag: &str, blank: char) -> (found: bool)
    ensures
        found ==> tag.spec_bytes().len() <= line.spec_bytes().len() && line.spec_bytes().subrange(
            0,
            tag.spec_bytes().len() as int,
        ) == tag.spec_bytes(),
{
    line.starts_with(&format!("{tag}{blank}"))
}

fn split_tag(line: &str, tags: &[&str]) -> (String, String) {
    // verus-mirror:start gie_split_tag
    // prod: for tag in TAGS {
    for at in 0..tags.len() { let tag: &str = tags[at]; // verus
        // prod: if line == *tag
        // prod: || line.starts_with(&format!("{tag} "))
        // prod: || line.starts_with(&format!("{tag}\t"))
        if same(line, tag) || starts_with_tag(line, tag, ' ') || starts_with_tag(line, tag, '\t') // verus
        {
            proof { assert(line@ == tag@ ==> line.spec_bytes().subrange(0, line.spec_bytes().len() as int) =~= line.spec_bytes()); a_prefix_is_alike(line.spec_bytes(), tag.spec_bytes()); after_a_prefix(line, tag); } // verus
            // prod: return ((*tag).to_owned(), line[tag.len()..].trim().to_owned());
            return (owned(tag), owned(line[bytes_in(tag)..].trim())); // verus
        }
    }
    // prod: (String::new(), line.to_owned())
    (no_text(), owned(line)) // verus
    // verus-mirror:end gie_split_tag
}

#[verifier::external_body]
fn only_flags(short: &str) -> bool {
    short.chars().all(|flag| matches!(flag, 'h' | 'v' | 'I'))
}

#[verifier::external_body]
fn unknown<'a>() -> Result<Option<(char, Option<&'a str>)>, String> {
    unimplemented!()
}

fn short_option<'a>(short: &'a str) -> Result<Option<(char, Option<&'a str>)>, String>
{
    // verus-mirror:start cct_short_option
    // prod: if short.chars().all(|flag| matches!(flag, 'h' | 'v' | 'I')) {
    if only_flags(short) { // verus
        return Ok(Some(('f', None)));
    }
    // prod: let key = short.chars().next().unwrap_or('-');
    let key = match first_char(short) { Some(letter) => letter, None => '-' }; // verus
    if !matches!(key, 'c' | 'd' | 'o' | 'z' | 't' | 's') {
        return unknown();
    }
    proof { first_letter_is_one_byte(short@); after_an_ascii_byte(short.spec_bytes(), 1); } // verus
    let value = &short[1..];
    // prod: Ok(Some((key, (!value.is_empty()).then_some(value))))
    Ok(Some((key, if bytes_in(value) > 0 { Some(value) } else { None }))) // verus
    // verus-mirror:end cct_short_option
}

mod ntv2 {
    use super::*;

    #[derive(Clone, Copy)]
    pub enum Order {
        Little,
        Big,
    }

    #[verifier::external_body]
    fn whole(buf: [u8; 4], order: Order) -> u32 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn double(buf: [u8; 8], order: Order) -> f64 {
        unimplemented!()
    }

// verus-mirror:start ntv2_read_u32
// prod: fn read_u32(bytes: &[u8], order: Order) -> u32 {
// verus-begin
fn read_u32(bytes: &[u8], order: Order) -> (value: u32)
    requires
        bytes@.len() >= 4,
{
// verus-end
    let mut buf = [0_u8; 4];
    buf.copy_from_slice(&bytes[..4]);
    // prod: match order {
    // prod: Order::Little => u32::from_le_bytes(buf),
    // prod: Order::Big => u32::from_be_bytes(buf),
    // prod: }
    whole(buf, order) // verus
}
// verus-mirror:end ntv2_read_u32

// verus-mirror:start ntv2_read_f64
// prod: fn read_f64(bytes: &[u8], order: Order) -> f64 {
// verus-begin
fn read_f64(bytes: &[u8], order: Order) -> (value: f64)
    requires
        bytes@.len() >= 8,
{
// verus-end
    let mut buf = [0_u8; 8];
    buf.copy_from_slice(&bytes[..8]);
    // prod: match order {
    // prod: Order::Little => f64::from_le_bytes(buf),
    // prod: Order::Big => f64::from_be_bytes(buf),
    // prod: }
    double(buf, order) // verus
}
// verus-mirror:end ntv2_read_f64
}

} // verus!

fn main() {}
