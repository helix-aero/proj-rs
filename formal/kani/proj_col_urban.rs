use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Urban {
    fn any() -> Self {
        Self {
            phi0: kani::any(),
            h0: kani::any(),
            rho0: kani::any(),
            a_coeff: kani::any(),
            b_coeff: kani::any(),
            c_coeff: kani::any(),
            d_coeff: kani::any(),
            es: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    col_urban_never_panics_every_f64 => {
        any_forward(&kani::any::<Urban>());
        any_inverse(&kani::any::<Urban>());
    };
}
