use super::*;

#[kani::proof]
fn a_longitude_is_brought_within_a_half_turn() {
    let x: f64 = kani::any();
    kani::assume(x.abs() <= 540.0);
    let y = normalize_longitude(x);
    assert!(y >= -180.0 && y <= 180.0);
    assert!(x.abs() > 180.0 || y.to_bits() == x.to_bits());
    kani::cover!(x > 539.0);
}

#[kani::proof]
fn a_point_that_is_no_number_is_in_no_box() {
    let bounds = Bounds {
        min_x: kani::any(),
        min_y: kani::any(),
        max_x: kani::any(),
        max_y: kani::any(),
    };
    let (x, y): (f64, f64) = kani::any();
    let held = inside(&bounds, x, y);
    assert!(!held || !(x.is_nan() || y.is_nan()));
    kani::cover!(held);
}
