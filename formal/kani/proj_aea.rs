use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Aea {
    fn any() -> Self {
        Self {
            ellips: kani::any(),
            cone_n: kani::any(),
            n2: kani::any(),
            c: kani::any(),
            dd: kani::any(),
            rho0: kani::any(),
            ec: kani::any(),
            qp: kani::any(),
            e: kani::any(),
            es: kani::any(),
            one_es: kani::any(),
            third_n: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    aea_never_panics_every_f64 => {
        any_forward(&kani::any::<Aea>());
        any_inverse(&kani::any::<Aea>());
    };
}
