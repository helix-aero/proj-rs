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

proof fn bytes_of_to()
    ensures
        " to ".spec_bytes().len() == 4,
        " to ".spec_bytes().last() < 0x80,
{
    reveal_strlit(" to ");
    is_ascii_chars_encode_utf8(" to "@);
}

#[verifier::external_body]
fn place_of(text: &str, piece: &str) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + piece.spec_bytes().len() <= text.spec_bytes().len() && is_char_boundary(
            text.spec_bytes(),
            at as int,
        ) && text.spec_bytes().subrange(at as int, at + piece.spec_bytes().len()) == piece.spec_bytes(),
{
    text.find(piece)
}

#[verifier::external_body]
fn bytes_in(text: &str) -> (width: usize)
    ensures
        width == text.spec_bytes().len(),
{
    text.len()
}

fn names_around_to(rest: &str) -> Option<(&str, &str)> {
        proof { bytes_of_to(); } // verus
        // verus-mirror:start select_ballpark_names
        // prod: let split = rest.find(" to ")?;
        let split = place_of(rest, " to ")?; // verus
        // prod: let (from, after) = rest.split_at(split);
        let (from, after) = (&rest[..split], &rest[split..]); // verus
        // verus-begin
        proof {
            assert(after.spec_bytes() =~= rest.spec_bytes().subrange(split as int, rest.spec_bytes().len() as int));
            assert(" to ".spec_bytes()[3] == rest.spec_bytes()[split + 3]);
            after_an_ascii_byte(after.spec_bytes(), 4);
        }
        // verus-end
        // prod: let after = &after[" to ".len()..];
        let after = &after[bytes_in(" to ")..]; // verus
        // verus-mirror:end select_ballpark_names
        Some((from, after))
}

}

fn main() {}
