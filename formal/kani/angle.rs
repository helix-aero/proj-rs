use super::adjlon;
use std::f64::consts::PI;

#[kani::proof]
fn adjlon_of_finite_is_a_number() {
    let lon: f64 = kani::any();
    kani::assume(lon.is_finite());
    assert!(adjlon(lon).is_finite());
}

#[kani::proof]
fn adjlon_keeps_the_bits_in_range() {
    let lon: f64 = kani::any();
    kani::assume(lon.abs() <= PI);
    assert!(adjlon(lon).to_bits() == lon.to_bits());
}

#[kani::proof]
fn adjlon_lands_in_range() {
    let lon: f64 = kani::any();
    kani::assume(lon.abs() <= 100.0);
    assert!(adjlon(lon).abs() <= PI + 1e-12);
}
