use super::*;

#[kani::proof]
fn the_next_number_up_is_the_least_above() {
    let x: f64 = kani::any();
    let next = next_up(x);
    if x.is_nan() || x == f64::INFINITY {
        assert_eq!(next.to_bits(), x.to_bits());
    } else {
        let other: f64 = kani::any();
        assert!(next > x);
        assert!(!(other > x && other < next));
    }
    kani::cover!(x == f64::MAX && next == f64::INFINITY);
    kani::cover!(x < 0.0 && next == 0.0);
}

#[kani::proof]
fn the_next_number_down_is_the_greatest_below() {
    let x: f64 = kani::any();
    let next = next_down(x);
    if x.is_nan() {
        assert!(next.is_nan());
    } else if x == f64::NEG_INFINITY {
        assert!(next == x);
    } else {
        let other: f64 = kani::any();
        assert!(next < x);
        assert!(!(other < x && other > next));
    }
    kani::cover!(x == f64::MIN && next == f64::NEG_INFINITY);
    kani::cover!(x > 0.0 && next == 0.0);
}
