use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

impl kani::Arbitrary for PeirceQ {
    fn any() -> Self {
        Self {
            shape: kani::any(),
            scrollx: kani::any(),
            scrolly: kani::any(),
        }
    }
}

impl kani::Arbitrary for Shape {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Square,
            1 => Self::Diamond,
            2 => Self::North,
            3 => Self::South,
            4 => Self::Horizontal,
            _ => Self::Vertical,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(17)]
    peirce_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<PeirceQ>());
    };
}
