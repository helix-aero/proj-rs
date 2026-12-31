use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Ocea {
    fn any() -> Self {
        Self {
            rok: kani::any(),
            rtk: kani::any(),
            sinphi: kani::any(),
            cosphi: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    ocea_never_panics_every_f64 => {
        any_forward(&kani::any::<Ocea>());
        any_inverse(&kani::any::<Ocea>());
    };
}
