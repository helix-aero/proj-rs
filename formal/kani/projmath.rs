use super::*;
use crate::kani_support::never_panics;

impl kani::Arbitrary for Meridian {
    fn any() -> Self {
        Self {
            radius: kani::any(),
            to_mu: kani::any(),
            to_phi: kani::any(),
        }
    }
}

impl kani::Arbitrary for AuxLat {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Geographic,
            1 => Self::Parametric,
            2 => Self::Geocentric,
            3 => Self::Rectifying,
            4 => Self::Conformal,
            _ => Self::Authalic,
        }
    }
}

fn number() -> f64 {
    kani::any()
}

never_panics! {
    atanh_never_panics_every_f64 => {
        let _ = atanh(number());
        let _ = crate::fmath::atanh_libm(number());
    };
    hypot_asinh_sinh_never_panic_every_f64 => {
        let _ = crate::fmath::hypot(number(), number());
        let _ = crate::fmath::asinh(number());
        let _ = crate::fmath::sinh(number());
    };
    clamped_arcs_never_panic_every_f64 => {
        let _ = aasin(number());
        let _ = aacos(number());
        let _ = aatan2(number(), number());
    };
    tsfn_and_msfn_never_panic_every_f64 => {
        let _ = tsfn(number(), number(), number());
        let _ = msfn(number(), number(), number());
    };
    authalic_q_never_panics_every_f64 => {
        let _ = authalic_q(number(), number(), number());
    };
    #[kani::unwind(7)]
    auxlat_coeffs_never_panics_every_f64 => {
        let _ = auxlat_coeffs(number(), kani::any(), kani::any());
    };
    #[kani::unwind(7)]
    auxlat_convert_never_panics_every_f64 => {
        let _ = auxlat_convert(number(), &kani::any::<[f64; 6]>());
    };
    #[kani::unwind(7)]
    authalic_forward_never_panics_every_f64 => {
        let _ = authalic_forward(number(), number(), number(), number(), number(), number());
    };
    #[kani::unwind(7)]
    meridian_new_never_panics_every_f64 => {
        let _ = Meridian::new(number());
    };
    #[kani::unwind(7)]
    meridian_never_panics_every_f64 => {
        let meridian: Meridian = kani::any();
        let _ = meridian.forward(number());
        let _ = meridian.inverse(number());
    };
}

#[kani::proof]
fn half_turn_answers_within_half_a_turn() {
    let lam: f64 = kani::any();
    match half_turn(lam) {
        Ok(turn) => assert!(turn.abs() <= PI && (turn - lam).abs() <= 1.000_001e-9),
        Err(()) => assert!(!(lam.abs() <= PI)),
    }
    kani::cover!(half_turn(lam).is_err() && lam.is_nan());
    kani::cover!(half_turn(lam).is_ok_and(|turn| turn != lam));
}

#[kani::proof]
#[kani::stub(f64::asin, crate::kani_support::arc_sine)]
#[kani::stub(f64::acos, crate::kani_support::arc_cosine)]
fn clamped_arcs_answer_a_number_or_nothing() {
    let v: f64 = kani::any();
    match (aasin(v), aacos(v)) {
        (Ok(sine), Ok(cosine)) => {
            assert!(v.is_nan() || v.abs() <= ONE_TOL);
            assert!(sine.is_nan() == v.is_nan() && cosine.is_nan() == v.is_nan());
            assert!(v.is_nan() || sine.abs() <= FRAC_PI_2 && (0.0..=PI).contains(&cosine));
        }
        (Err(()), Err(())) => assert!(v.abs() > ONE_TOL),
        _ => unreachable!(),
    }
    kani::cover!(v.is_nan());
    kani::cover!(aasin(v).is_err());
}

#[kani::proof]
fn asqrt_never_makes_a_nan() {
    let v: f64 = kani::any();
    let root = asqrt(v);
    assert!(root.is_nan() == v.is_nan());
    assert!(v.is_nan() || root >= 0.0);
}
