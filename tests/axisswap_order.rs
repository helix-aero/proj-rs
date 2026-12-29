//! `axisswap.cpp` reads each place of `+order` with `atoi`, which stops at the first character that is not a digit. Expected
//! values from `cct +proj=axisswap` of PROJ 9.9.1.

use proj_rs::{Operation, Xyzt};

fn swapped(order: &str) -> (f64, f64) {
    let operation = Operation::create(&format!("+proj=axisswap +order={order}")).expect(order);
    let out = operation.forward(Xyzt::xy(1.0, 2.0)).expect(order);
    (out.x, out.y)
}

#[test]
fn a_sign_after_the_digit_is_not_read() {
    assert_eq!(swapped("2-,1"), (2.0, 1.0));
    assert_eq!(swapped("2,1-"), (2.0, 1.0));
    assert_eq!(swapped("1-2,2"), (1.0, 2.0));
    assert_eq!(swapped("2,-1"), (2.0, -1.0));
}

#[test]
fn a_place_without_a_digit_is_refused() {
    assert!(Operation::create("+proj=axisswap +order=-,1").is_err());
    assert!(Operation::create("+proj=axisswap +order=--2,1").is_err());
}
