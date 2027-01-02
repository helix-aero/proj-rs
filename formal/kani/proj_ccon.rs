use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Ccon {
    fn any() -> Self {
        Self {
            phi1: kani::any(),
            cot_phi1: kani::any(),
            sin_phi1: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    ccon_never_panics_every_f64 => {
        any_forward(&kani::any::<Ccon>());
        any_inverse(&kani::any::<Ccon>());
    };
}
