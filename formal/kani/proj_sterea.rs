use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Sterea {
    fn any() -> Self {
        Self {
            gauss: kani::any(),
            sinc0: kani::any(),
            cosc0: kani::any(),
            r2: kani::any(),
            k0: kani::any(),
        }
    }
}

impl kani::Arbitrary for Gauss {
    fn any() -> Self {
        Self {
            c: kani::any(),
            k: kani::any(),
            e: kani::any(),
            ratexp: kani::any(),
            inv_c: kani::any(),
            cgb: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    sterea_never_panics_every_f64 => {
        any_forward(&kani::any::<Sterea>());
        any_inverse(&kani::any::<Sterea>());
    };
}
