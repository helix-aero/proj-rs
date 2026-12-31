use super::*;

fn any_order() -> ByteOrder {
    if kani::any() {
        ByteOrder::Little
    } else {
        ByteOrder::Big
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn a_word_put_in_either_order_is_read_back() {
    let value: u32 = kani::any();
    let order = any_order();
    let mut bytes = [0_u8; 4];
    put(&mut bytes, value, order);
    assert!(word(&bytes, order) == value);
    let half = value & 0xFFFF;
    let mut bytes = [0_u8; 2];
    put(&mut bytes, half, order);
    assert!(word(&bytes, order) == half);
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(6)]
fn the_horizontal_predictor_gives_back_the_samples_encoded() {
    let samples: [u16; 3] = kani::any();
    let mut row = [0_u8; 6];
    let mut before = 0_u16;
    for (place, sample) in row.chunks_exact_mut(2).zip(samples) {
        place.copy_from_slice(&sample.wrapping_sub(before).to_le_bytes());
        before = sample;
    }
    assert!(undo_horizontal(&mut row, 1, 2, ByteOrder::Little).is_ok());
    for (place, sample) in row.chunks_exact(2).zip(samples) {
        assert!(place == sample.to_le_bytes());
    }
}
