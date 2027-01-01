use crate::engine::{Kernel, TransformError};
use crate::projmath::Meridian;

#[path = "lanes.rs"]
pub(crate) mod lanes;

pub(crate) fn any_of_one(_: f64) -> f64 {
    kani::any()
}

pub(crate) fn any_of_two(_: f64, _: f64) -> f64 {
    kani::any()
}

pub(crate) fn arc_sine(sine: f64) -> f64 {
    let angle = kani::any_where(|angle: &f64| angle.abs() <= std::f64::consts::FRAC_PI_2);
    if sine.abs() <= 1.0 {
        angle
    } else {
        f64::NAN
    }
}

pub(crate) fn arc_cosine(cosine: f64) -> f64 {
    let angle = kani::any_where(|angle: &f64| (0.0..=std::f64::consts::PI).contains(angle));
    if cosine.abs() <= 1.0 {
        angle
    } else {
        f64::NAN
    }
}

pub(crate) fn tangent(angle: f64) -> f64 {
    if angle.is_finite() {
        kani::any_where(|value: &f64| value.is_finite())
    } else {
        f64::NAN
    }
}

pub(crate) fn arc_tangent(value: f64) -> f64 {
    let angle = kani::any_where(|angle: &f64| angle.abs() <= std::f64::consts::FRAC_PI_2);
    if value.is_nan() {
        value
    } else {
        angle
    }
}

pub(crate) fn arc_tangent_of_two(y: f64, x: f64) -> f64 {
    let angle = kani::any_where(|angle: &f64| angle.abs() <= std::f64::consts::PI);
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else {
        angle
    }
}

pub(crate) fn any_of_three(_: f64, _: f64, _: f64) -> f64 {
    kani::any()
}

pub(crate) fn any_of_six(_: f64, _: f64, _: f64, _: f64, _: f64, _: f64) -> f64 {
    kani::any()
}

pub(crate) fn any_or_refused(_: f64, _: f64) -> Result<f64, ()> {
    kani::any()
}

pub(crate) fn any_of_series(_: f64, _: &[f64]) -> f64 {
    kani::any()
}

pub(crate) fn any_of_sincos_series(_: f64, _: f64, _: f64, _: &[f64]) -> f64 {
    kani::any()
}

pub(crate) fn any_of_meridian(_: Meridian, _: f64) -> f64 {
    kani::any()
}

pub(crate) fn any_place<F: FnMut(f64, f64) -> Result<(f64, f64), TransformError>>(
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: F,
) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

pub(crate) fn any_forward(kernel: &impl Kernel) {
    let _ = kernel.forward(kani::any(), kani::any());
}

pub(crate) fn any_inverse(kernel: &impl Kernel) {
    let _ = kernel.inverse(kani::any(), kani::any());
}

macro_rules! never_panics {
    ($($(#[$attribute:meta])* $name:ident => $body:expr;)+) => {
        $(
            #[kani::proof]
            #[kani::stub(f64::tan, crate::kani_support::any_of_one)]
            #[kani::stub(f64::asin, crate::kani_support::any_of_one)]
            #[kani::stub(f64::acos, crate::kani_support::any_of_one)]
            #[kani::stub(f64::atan, crate::kani_support::any_of_one)]
            #[kani::stub(f64::sinh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::asinh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::acosh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::atanh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::cosh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::tanh, crate::kani_support::any_of_one)]
            #[kani::stub(f64::cbrt, crate::kani_support::any_of_one)]
            #[kani::stub(f64::ln_1p, crate::kani_support::any_of_one)]
            #[kani::stub(f64::exp_m1, crate::kani_support::any_of_one)]
            #[kani::stub(f64::atan2, crate::kani_support::any_of_two)]
            #[kani::stub(f64::hypot, crate::kani_support::any_of_two)]
            $(#[$attribute])*
            fn $name() {
                $body
            }
        )+
    };
}
pub(crate) use never_panics;

macro_rules! kernels_never_panic {
    ($($(#[$attribute:meta])* $name:ident => $body:expr;)+) => {
        crate::kani_support::never_panics! {
            $(
                #[kani::stub(crate::fmath::hypot, crate::kani_support::any_of_two)]
                #[kani::stub(crate::fmath::asinh, crate::kani_support::any_of_one)]
                #[kani::stub(crate::fmath::sinh, crate::kani_support::any_of_one)]
                #[kani::stub(crate::projmath::atanh, crate::kani_support::any_of_one)]
                #[kani::stub(crate::projmath::tsfn, crate::kani_support::any_of_three)]
                #[kani::stub(crate::projmath::msfn, crate::kani_support::any_of_three)]
                #[kani::stub(crate::projmath::phi2, crate::kani_support::any_or_refused)]
                #[kani::stub(crate::projmath::sinhpsi2tanphi, crate::kani_support::any_or_refused)]
                #[kani::stub(crate::projmath::authalic_q, crate::kani_support::any_of_three)]
                #[kani::stub(crate::projmath::authalic_forward, crate::kani_support::any_of_six)]
                #[kani::stub(crate::projmath::authalic_inverse, crate::kani_support::any_of_six)]
                #[kani::stub(crate::projmath::auxlat_convert, crate::kani_support::any_of_series)]
                #[kani::stub(crate::projmath::auxlat_convert_sincos, crate::kani_support::any_of_sincos_series)]
                #[kani::stub(crate::projmath::Meridian::forward, crate::kani_support::any_of_meridian)]
                #[kani::stub(crate::projmath::Meridian::inverse, crate::kani_support::any_of_meridian)]
                $(#[$attribute])*
                $name => $body;
            )+
        }
    };
}
pub(crate) use kernels_never_panic;
