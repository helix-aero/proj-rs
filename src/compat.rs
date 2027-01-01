//! Stable-API equivalents of standard-library methods newer than the minimum Rust version.
//!
//! The crate declares the oldest Rust it was measured to build with (`rust-version`), and the
//! release is built with a newer one. These are the few places where the newer standard library
//! has a method the code wants: each shim does what that method does, with the same name where
//! it can, so the call can go back to the std method the day the minimum catches up.

/// The least `f64` greater than `x` (`f64::next_up`, Rust 1.86). `NaN` and `+inf` come back as
/// they are; both zeros give the smallest positive subnormal.
pub(crate) fn next_up(x: f64) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        return x;
    }
    if x == 0.0 {
        return f64::from_bits(1);
    }
    let bits = x.to_bits();
    f64::from_bits(if x > 0.0 { bits + 1 } else { bits - 1 })
}

/// The greatest `f64` less than `x` (`f64::next_down`, Rust 1.86).
pub(crate) fn next_down(x: f64) -> f64 {
    -next_up(-x)
}

#[cfg(kani)]
#[path = "../formal/kani/compat.rs"]
mod kani_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn next_up_and_down_step_one_representable_value() {
        assert_eq!(next_up(1.0), 1.0 + f64::EPSILON);
        assert_eq!(next_down(1.0), 1.0 - f64::EPSILON / 2.0);
        assert_eq!(next_up(-1.0), -(1.0 - f64::EPSILON / 2.0));
        assert_eq!(next_down(-1.0), -(1.0 + f64::EPSILON));
        assert_eq!(next_up(0.0), f64::from_bits(1));
        assert_eq!(next_up(-0.0), f64::from_bits(1));
        assert_eq!(next_down(0.0), -f64::from_bits(1));
        assert_eq!(next_up(-f64::from_bits(1)).to_bits(), (-0.0_f64).to_bits());
        assert_eq!(next_up(f64::MAX), f64::INFINITY);
        assert_eq!(next_up(f64::INFINITY), f64::INFINITY);
        assert_eq!(next_down(f64::NEG_INFINITY), f64::NEG_INFINITY);
        assert!(next_up(f64::NAN).is_nan());
    }
}
