use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Tpeqd {
    fn any() -> Self {
        Self {
            cp1: kani::any(),
            sp1: kani::any(),
            cp2: kani::any(),
            sp2: kani::any(),
            ccs: kani::any(),
            cs: kani::any(),
            sc: kani::any(),
            r2z0: kani::any(),
            z02: kani::any(),
            dlam2: kani::any(),
            hz0: kani::any(),
            thz0: kani::any(),
            rhshz0: kani::any(),
            ca: kani::any(),
            sa: kani::any(),
            lp: kani::any(),
            lamc: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    tpeqd_never_panics_every_f64 => {
        any_forward(&kani::any::<Tpeqd>());
        any_inverse(&kani::any::<Tpeqd>());
    };
}
