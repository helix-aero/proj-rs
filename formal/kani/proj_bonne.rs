use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Bonne {
    fn any() -> Self {
        Self {
            phi1: kani::any(),
            am1: kani::any(),
            m1: kani::any(),
            es: kani::any(),
            meridian: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    bonne_never_panics_every_f64 => {
        any_forward(&kani::any::<Bonne>());
        any_inverse(&kani::any::<Bonne>());
    };
}
