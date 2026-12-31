use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Omerc {
    fn any() -> Self {
        Self {
            b: kani::any(),
            e_coef: kani::any(),
            ar_b: kani::any(),
            br_a: kani::any(),
            r_b: kani::any(),
            singam: kani::any(),
            cosgam: kani::any(),
            sinrot: kani::any(),
            cosrot: kani::any(),
            v_pole_n: kani::any(),
            v_pole_s: kani::any(),
            u_0: kani::any(),
            no_rot: kani::any(),
            ecc: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    omerc_never_panics_every_f64 => {
        any_forward(&kani::any::<Omerc>());
        any_inverse(&kani::any::<Omerc>());
    };
}
