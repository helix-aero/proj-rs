use super::*;
use crate::kani_support::never_panics;

fn any_coeffs() -> Coeffs {
    Coeffs {
        s11: kani::any(),
        s12: kani::any(),
        s13: kani::any(),
        s21: kani::any(),
        s22: kani::any(),
        s23: kani::any(),
        s31: kani::any(),
        s32: kani::any(),
        s33: kani::any(),
        tscale: kani::any(),
    }
}

fn any_offsets() -> Offsets {
    Offsets {
        x: kani::any(),
        y: kani::any(),
        z: kani::any(),
        t: kani::any(),
    }
}

fn any_affine() -> Affine {
    Affine {
        off: any_offsets(),
        forward: any_coeffs(),
        reverse: kani::any::<bool>().then(any_coeffs),
        frame: kani::any(),
        angular: kani::any(),
    }
}

fn is_a_number(coord: Coord) -> bool {
    !(coord.x.is_nan() || coord.y.is_nan() || coord.z.is_nan() || coord.t.is_nan())
}

never_panics! {
    affine_never_panics_every_f64 => {
        let step = any_affine();
        let _ = step.forward(kani::any());
        let _ = step.inverse(kani::any());
        let _ = inverse_coeffs(&any_coeffs());
    };
    vertoffset_never_panics_every_f64 => {
        let step = VertOffset {
            frame: kani::any(),
            slope_lon: kani::any(),
            slope_lat: kani::any(),
            zoff: kani::any(),
            rho0: kani::any(),
            nu0: kani::any(),
        };
        let _ = step.forward(kani::any());
        let _ = step.inverse(kani::any());
    };
    affine_keeps_a_nan_every_f64 => {
        let point: Coord = kani::any();
        if point.x.is_nan() {
            let step = any_affine();
            let there = step.forward_raw(point);
            assert!(there.x.is_nan() && there.y.is_nan() && there.z.is_nan());
        }
        if !is_a_number(point) {
            assert!(!is_a_number(any_affine().forward_raw(point)));
        }
    };
}

#[kani::proof]
fn a_scale_whose_determinant_overflows_has_no_inverse() {
    let scale = kani::any_where(|scale: &f64| *scale >= 1e155 && scale.is_finite());
    let mut forward = Coeffs::identity();
    forward.s11 = scale;
    forward.s22 = scale;
    assert!(inverse_coeffs(&forward).is_none());
}

#[kani::proof]
fn the_inverse_of_the_identity_is_the_identity() {
    let mut forward = Coeffs::identity();
    forward.tscale = kani::any_where(|scale: &f64| scale.abs() >= 1e-300 && scale.abs() <= 1e300);
    let reverse = inverse_coeffs(&forward).unwrap();
    assert!(reverse.s11 == 1.0 && reverse.s22 == 1.0 && reverse.s33 == 1.0);
    assert!(reverse.s12 == 0.0 && reverse.s13 == 0.0 && reverse.s21 == 0.0);
    assert!(reverse.s23 == 0.0 && reverse.s31 == 0.0 && reverse.s32 == 0.0);
    assert!(reverse.tscale.is_finite() && reverse.tscale != 0.0);
}

never_panics! {
    #[kani::unwind(3)]
    affine_makes_no_number_of_infinity_every_f64 => {
        let point: Coord = kani::any();
        kani::assume(point.x.is_infinite() || point.y.is_infinite() || point.z.is_infinite());
        let (coeffs, off) = (any_coeffs(), any_offsets());
        for answer in [apply_forward(&coeffs, off, point), apply_reverse(&coeffs, off, point)] {
            assert!(!answer.x.is_finite() && !answer.y.is_finite() && !answer.z.is_finite());
        }
    };
}
