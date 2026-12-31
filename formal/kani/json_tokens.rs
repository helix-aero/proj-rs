use super::*;

#[kani::proof]
#[kani::unwind(5)]
fn a_code_is_written_bare_only_as_an_integer_of_the_grammar() {
    let bytes: [u8; 3] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let bare = is_integer_token(text);
    assert!(bare == (bytes.iter().all(u8::is_ascii_digit) && bytes[0] != b'0'));
    kani::cover!(bare);
}
