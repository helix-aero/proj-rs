use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Krovak {
    fn any() -> Self {
        Self {
            alpha: kani::any(),
            k: kani::any(),
            n: kani::any(),
            rho0: kani::any(),
            easting_northing: kani::any(),
            modified: kani::any(),
            e: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            sin_ad: kani::any(),
            cos_ad: kani::any(),
            sin_s0: kani::any(),
            tan_s0: kani::any(),
            rho_num: kani::any(),
            inv_alpha: kani::any(),
            inv_n: kani::any(),
            k_pow: kani::any(),
            cgb: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    krovak_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Krovak>());
    };
    #[kani::unwind(7)]
    krovak_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<Krovak>());
    };
}
