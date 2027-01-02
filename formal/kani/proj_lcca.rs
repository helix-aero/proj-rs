use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Lcca {
    fn any() -> Self {
        Self {
            meridian: kani::any(),
            r0: kani::any(),
            cone: kani::any(),
            m0: kani::any(),
            c_coeff: kani::any(),
            k0: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(11)]
    lcca_never_panics_every_f64 => {
        any_forward(&kani::any::<Lcca>());
        any_inverse(&kani::any::<Lcca>());
    };
}
