use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Cass {
    fn any() -> Self {
        Self {
            phi0: kani::any(),
            es: kani::any(),
            m0: kani::any(),
            meridian: kani::any(),
            hyperbolic: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    cass_forward_never_panics_every_f64 => any_forward(&kani::any::<Cass>());
}

kernels_never_panic! {
    #[kani::stub(generic_inverse_2d, crate::kani_support::any_place)]
    cass_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Cass>());
}
