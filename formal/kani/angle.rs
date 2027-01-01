use super::adjlon;
use std::f64::consts::{PI, TAU};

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

#[kani::proof]
#[kani::solver(cadical)]
fn adjlon_twice_is_adjlon_once() {
    let lon: f64 = kani::any();
    kani::assume(lon.abs() <= 100.0);
    let once = adjlon(lon);
    assert!(adjlon(once).to_bits() == once.to_bits());
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::solver(cadical)]
fn adjlon_moves_by_whole_turns() {
    let lon: f64 = kani::any();
    kani::assume(lon.abs() <= 10.0);
    let moved = lon - adjlon(lon);
    let whole = [-2.0 * TAU, -TAU, 0.0, TAU, 2.0 * TAU];
    assert!(whole.iter().any(|turns| (moved - turns).abs() <= 4.0e-15));
    kani::cover!(moved > 3.0 * PI);
}
