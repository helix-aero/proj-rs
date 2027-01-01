use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Spilhaus {
    fn any() -> Self {
        Self {
            cosalpha: kani::any(),
            sinalpha: kani::any(),
            beta: kani::any(),
            lambda_0: kani::any(),
            conformal_distortion: kani::any(),
            cosrot: kani::any(),
            sinrot: kani::any(),
            e: kani::any(),
            k0: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(16)]
    adams_ws2_forward_never_panics_every_f64 => {
        let _ = adams_ws2_forward(kani::any(), kani::any());
    };
    #[kani::stub(crate::projections::generic_inverse::generic_inverse_2d, crate::kani_support::any_place)]
    #[kani::unwind(16)]
    spilhaus_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<Spilhaus>());
    };
}

fn any_square(_: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

#[kani::proof]
#[kani::stub(f64::tan, crate::kani_support::any_of_one)]
#[kani::stub(f64::atan, crate::kani_support::any_of_one)]
#[kani::stub(f64::asin, crate::kani_support::any_of_one)]
#[kani::stub(f64::atanh, crate::kani_support::any_of_one)]
#[kani::stub(f64::asinh, crate::kani_support::any_of_one)]
#[kani::stub(f64::sinh, crate::kani_support::any_of_one)]
#[kani::stub(crate::fmath::asinh, crate::kani_support::any_of_one)]
#[kani::stub(crate::fmath::sinh, crate::kani_support::any_of_one)]
#[kani::stub(f64::atan2, crate::kani_support::arc_tangent_of_two)]
#[kani::stub(adams_ws2_forward, any_square)]
#[kani::unwind(3)]
fn spilhaus_forward_never_panics_every_f64() {
    let map: Spilhaus = kani::any();
    kani::assume(map.beta.abs() <= 2.0 * PI);
    any_forward(&map);
}
