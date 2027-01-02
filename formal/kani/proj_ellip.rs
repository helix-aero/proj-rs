use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Somerc {
    fn any() -> Self {
        Self {
            k: kani::any(),
            c: kani::any(),
            hlf_e: kani::any(),
            kr: kani::any(),
            cosp0: kani::any(),
            sinp0: kani::any(),
            e: kani::any(),
            rone_es: kani::any(),
        }
    }
}

impl kani::Arbitrary for Gstmerc {
    fn any() -> Self {
        Self {
            c: kani::any(),
            n1: kani::any(),
            n2: kani::any(),
            ys: kani::any(),
            e: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(22)]
    ellip_never_panics_every_f64 => {
        any_forward(&kani::any::<Somerc>());
        any_inverse(&kani::any::<Somerc>());
        any_forward(&kani::any::<Gstmerc>());
        any_inverse(&kani::any::<Gstmerc>());
    };
}
