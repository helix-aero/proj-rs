use super::{has_d_prefix, starts_unknown_based};

#[kani::proof]
#[kani::unwind(19)]
fn starts_unknown_based_never_cuts_a_character() {
    let last: char = kani::any();
    let mut name = String::with_capacity(32);
    name.push_str("uNKNOWN BASED ON");
    name.push(last);
    assert!(starts_unknown_based(&name) == (last == ' '));
    kani::cover!(name.len() == 20);
}

#[kani::proof]
#[kani::unwind(5)]
fn what_follows_the_prefix_of_a_datum_starts_on_a_character() {
    let bytes: [u8; 3] = kani::any();
    let Ok(name) = std::str::from_utf8(&bytes) else {
        return;
    };
    let prefixed = has_d_prefix(name);
    assert!(!prefixed || name.is_char_boundary(2));
    kani::cover!(prefixed);
}
