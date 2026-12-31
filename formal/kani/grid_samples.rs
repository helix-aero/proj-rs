use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn a_raw_tile_gives_one_sample_for_each_whole_word_or_is_refused() {
    let bytes: [u8; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 4);
    let (format, bits): (u32, u32) = (kani::any(), kani::any());
    let order = if kani::any() {
        ByteOrder::Little
    } else {
        ByteOrder::Big
    };
    if let Ok(samples) = raw_samples(&bytes[..len], format, bits, order) {
        assert!(bits >= 8 && samples.len() * (bits as usize / 8) == len);
        kani::cover!(samples.len() == 2);
    }
}
