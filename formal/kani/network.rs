use super::*;

fn text_of<const N: usize>(bytes: &[u8; N]) -> Option<&str> {
    std::str::from_utf8(bytes).ok()
}

#[kani::proof]
#[kani::unwind(8)]
fn an_explicit_path_is_no_url() {
    let bytes: [u8; 5] = kani::any();
    let Some(name) = text_of(&bytes) else {
        return;
    };
    let explicit = is_explicit_path(name);
    assert!(!(explicit && is_http(name)));
    kani::cover!(explicit && bytes[1] == b':');
}
