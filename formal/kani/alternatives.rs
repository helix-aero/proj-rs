use super::*;

#[kani::proof]
fn a_longitude_within_a_turn_and_a_half_is_brought_within_a_half_turn() {
    let x: f64 = kani::any();
    kani::assume(x.abs() <= 540.0);
    let normal = normalize_longitude(x);
    assert!(normal.abs() <= 180.0);
    assert!(x.abs() > 180.0 || normal.to_bits() == x.to_bits());
    kani::cover!(x > 539.0);
}
