use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Stere {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sin_x1: kani::any(),
            cos_x1: kani::any(),
            akm1: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            phi0: kani::any(),
            e: kani::any(),
            ellips: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::South,
            1 => Self::North,
            2 => Self::Oblique,
            _ => Self::Equator,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(9)]
    stere_never_panics_every_f64 => {
        any_forward(&kani::any::<Stere>());
        any_inverse(&kani::any::<Stere>());
    };
}
