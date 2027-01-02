use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Eqdc {
    fn any() -> Self {
        Self {
            n: kani::any(),
            rho0: kani::any(),
            c: kani::any(),
            meridian: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    eqdc_never_panics_every_f64 => {
        any_forward(&kani::any::<Eqdc>());
        any_inverse(&kani::any::<Eqdc>());
    };
}
