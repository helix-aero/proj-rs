use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Labrd {
    fn any() -> Self {
        Self {
            k_rg: kani::any(),
            p0s: kani::any(),
            big_a: kani::any(),
            c_shift: kani::any(),
            ca: kani::any(),
            cb: kani::any(),
            cc: kani::any(),
            cd: kani::any(),
            e: kani::any(),
            k0: kani::any(),
            phi0: kani::any(),
            one_es: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    labrd_never_panics_every_f64 => {
        any_forward(&kani::any::<Labrd>());
        any_inverse(&kani::any::<Labrd>());
    };
}
