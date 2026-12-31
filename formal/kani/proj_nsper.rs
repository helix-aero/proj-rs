use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for NsPer {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            phi0: kani::any(),
            p: kani::any(),
            rp: kani::any(),
            pn1: kani::any(),
            pfact: kani::any(),
            h: kani::any(),
            cg: kani::any(),
            sg: kani::any(),
            sw: kani::any(),
            cw: kani::any(),
            tilt: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::North,
            1 => Self::South,
            2 => Self::Equator,
            _ => Self::Oblique,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(11)]
    nsper_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<NsPer>());
    };
    #[kani::unwind(11)]
    nsper_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<NsPer>());
    };
}
