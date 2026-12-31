use super::*;
use crate::kani_support::{any_inverse, kernels_never_panic};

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
