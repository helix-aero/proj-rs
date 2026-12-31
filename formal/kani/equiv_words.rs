use super::*;

fn any_place() -> ([char; 7], usize) {
    let letters: [u8; 7] = kani::any();
    let place: usize = kani::any();
    kani::assume(place <= 7);
    (letters.map(char::from), place)
}

#[kani::proof]
#[kani::unwind(9)]
fn a_skipped_word_ends_inside_the_name() {
    let (text, start) = any_place();
    let mut at = start;
    let skipped = skip_word(kani::any(), &text, &mut at, "zone");
    assert!(at == if skipped { start + 4 } else { start });
    assert!(at <= 7);
    kani::cover!(skipped && at == 7);
}

#[kani::proof]
#[kani::unwind(9)]
fn a_shortened_word_keeps_its_first_letter() {
    let (text, start) = any_place();
    let mut at = start;
    let shortened = shorten_word(kani::any(), &text, &mut at, "south");
    assert!(at == if shortened { start + 4 } else { start });
    assert!(at < 7 || !shortened);
    kani::cover!(shortened);
}

#[kani::proof]
fn an_accent_is_replaced_by_one_lower_case_letter() {
    let ch: char = kani::any();
    if let Some(plain) = accent_ascii(ch) {
        assert!(plain.is_ascii_lowercase() && !ch.is_ascii());
        assert!(accent_ascii(plain).is_none());
    }
}
