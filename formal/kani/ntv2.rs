use super::*;

#[kani::proof]
#[kani::solver(cadical)]
fn a_grid_dimension_is_the_whole_part_or_is_refused() {
    let value: f64 = kani::any();
    let whole = trunc_positive(value);
    if let Ok(whole) = whole {
        assert!(whole >= 0 && f64::from(whole) <= value && value - f64::from(whole) < 1.0);
    } else {
        assert!(!(0.0..=2_147_483_647.0).contains(&value));
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn a_sample_of_a_record_is_read_inside_the_bytes() {
    let bytes: [u8; 10] = kani::any();
    let index: usize = kani::any();
    kani::assume(index <= 1 << 40);
    let order = if kani::any() {
        Order::Little
    } else {
        Order::Big
    };
    let sample = read_f32_at(&bytes, index, order);
    assert!(sample.is_ok() == (index < 2));
    kani::cover!(sample.is_ok());
    kani::cover!(sample.is_err());
}
