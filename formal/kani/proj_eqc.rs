use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Eqc {
    fn any() -> Self {
        Self {
            rc: kani::any(),
            phi0: kani::any(),
            meridian: kani::any(),
            origin: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    eqc_never_panics_every_f64 => {
        any_forward(&kani::any::<Eqc>());
        any_inverse(&kani::any::<Eqc>());
    };
}
