use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Geos {
    fn any() -> Self {
        Self {
            radius_p: kani::any(),
            radius_p2: kani::any(),
            radius_p_inv2: kani::any(),
            radius_g: kani::any(),
            radius_g_1: kani::any(),
            c: kani::any(),
            flip_axis: kani::any(),
            ellips: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    geos_never_panics_every_f64 => {
        any_forward(&kani::any::<Geos>());
        any_inverse(&kani::any::<Geos>());
    };
}
