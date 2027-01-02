use super::*;

#[kani::proof]
#[kani::unwind(14)]
fn a_code_is_read_inside_the_stream_or_not_at_all() {
    let bytes: [u8; 4] = kani::any();
    let len: usize = kani::any();
    let bit: usize = kani::any();
    let width: u32 = kani::any();
    kani::assume(len <= 4 && bit <= len * 8 && (9..=12).contains(&width));
    let mut codes = Codes {
        bytes: &bytes[..len],
        bit,
    };
    match codes.read(width) {
        Some(code) => {
            assert!(codes.bit == bit + width as usize && codes.bit <= len * 8);
            assert!(u32::from(code) < 1 << width);
        }
        None => assert!(codes.bit == bit && bit + width as usize > len * 8),
    }
    kani::cover!(width == 12 && codes.bit == 32);
}
