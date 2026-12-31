use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Oea {
    fn any() -> Self {
        Self {
            theta: kani::any(),
            m: kani::any(),
            n: kani::any(),
            two_r_m: kani::any(),
            two_r_n: kani::any(),
            rm: kani::any(),
            rn: kani::any(),
            hm: kani::any(),
            hn: kani::any(),
            cp0: kani::any(),
            sp0: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    oea_never_panics_every_f64 => {
        any_forward(&kani::any::<Oea>());
        any_inverse(&kani::any::<Oea>());
    };
}
