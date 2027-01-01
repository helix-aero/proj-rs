use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Authalic {
    fn any() -> Self {
        if kani::any() {
            Self::Sphere
        } else {
            Self::Ellipsoid {
                qp: kani::any(),
                n: kani::any(),
                e: kani::any(),
                es: kani::any(),
                one_es: kani::any(),
            }
        }
    }
}

impl kani::Arbitrary for EqEarth {
    fn any() -> Self {
        Self {
            rqda: kani::any(),
            authalic: kani::any(),
        }
    }
}

impl kani::Arbitrary for Bertin1953 {
    fn any() -> Self {
        Self {
            cos_delta_phi: kani::any(),
            sin_delta_phi: kani::any(),
            cos_delta_gamma: kani::any(),
            sin_delta_gamma: kani::any(),
        }
    }
}

kernels_never_panic! {
    eqearth_forward_never_panics_every_f64 => any_forward(&kani::any::<EqEarth>());
    #[kani::stub(adjlon_proj, crate::kani_support::any_of_one)]
    bertin1953_forward_never_panics_every_f64 => any_forward(&kani::any::<Bertin1953>());
    #[kani::unwind(13)]
    eqearth_inverse_never_panics_every_f64 => any_inverse(&kani::any::<EqEarth>());
}
