use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Lagrange {
    fn any() -> Self {
        Self {
            a1: kani::any(),
            a2: kani::any(),
            hrw: kani::any(),
            hw: kani::any(),
            rw: kani::any(),
            w: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    lagrng_never_panics_every_f64 => {
        any_forward(&kani::any::<Lagrange>());
        any_inverse(&kani::any::<Lagrange>());
    };
}
