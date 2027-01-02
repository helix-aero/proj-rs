use super::{on_globe, ROUNDING};
use std::f64::consts::FRAC_PI_2;

#[kani::proof]
fn no_latitude_beyond_a_pole_every_f64() {
    let lam: f64 = kani::any();
    let phi: f64 = kani::any();
    match on_globe(lam, phi) {
        Ok((l, p)) => {
            assert!(l.to_bits() == lam.to_bits());
            assert!(!(p.abs() > FRAC_PI_2));
            assert!(p.is_nan() == phi.is_nan());
            if phi.abs() <= FRAC_PI_2 {
                assert!(p.to_bits() == phi.to_bits());
            }
        }
        Err(_) => assert!(phi.abs() > FRAC_PI_2 + ROUNDING),
    }
}
