use super::*;

#[kani::proof]
#[kani::unwind(8)]
fn what_follows_a_keyword_starts_on_a_character() {
    let bytes: [u8; 6] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let starts = ci_starts(text, "DATUM");
    assert!(!starts || text.is_char_boundary(5));
    kani::cover!(starts);
}
