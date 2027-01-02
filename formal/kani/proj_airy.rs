use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Airy {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            p_halfpi: kani::any(),
            cb: kani::any(),
            no_cut: kani::any(),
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
    #[kani::unwind(7)]
    airy_never_panics_every_f64 => {
        any_forward(&kani::any::<Airy>());
        any_inverse(&kani::any::<Airy>());
    };
}
