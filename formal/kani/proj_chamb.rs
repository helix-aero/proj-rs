use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Chamb {
    fn any() -> Self {
        Self {
            station: kani::any(),
            x: kani::any(),
            y: kani::any(),
            beta_1: kani::any(),
            beta_2: kani::any(),
        }
    }
}

impl kani::Arbitrary for Station {
    fn any() -> Self {
        Self {
            phi: kani::any(),
            lam: kani::any(),
            cosphi: kani::any(),
            sinphi: kani::any(),
            distance: kani::any(),
            azimuth: kani::any(),
            x: kani::any(),
            y: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(4)]
    chamb_never_panics_every_f64 => {
        any_forward(&kani::any::<Chamb>());
        any_inverse(&kani::any::<Chamb>());
    };
}
