use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Hourglass {
    fn any() -> Self {
        Self {
            n: kani::any(),
            np1: kani::any(),
            sqrts: kani::any(),
            l: kani::any(),
            l_nm1_n: kani::any(),
            l_1mn: kani::any(),
            qp: kani::any(),
            outinvalid: kani::any(),
            ellips: kani::any(),
            en: kani::any(),
            e: kani::any(),
            es: kani::any(),
            one_es: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    hourglass_never_panics_every_f64 => {
        any_forward(&kani::any::<Hourglass>());
        any_inverse(&kani::any::<Hourglass>());
    };
}
