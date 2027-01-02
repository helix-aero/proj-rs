use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Qsc {
    fn any() -> Self {
        Self {
            face: kani::any(),
            ellipsoidal: kani::any(),
            a: kani::any(),
            b: kani::any(),
            one_minus_f: kani::any(),
            one_minus_f_sq: kani::any(),
        }
    }
}

impl kani::Arbitrary for Face {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Front,
            1 => Self::Right,
            2 => Self::Back,
            3 => Self::Left,
            4 => Self::Top,
            _ => Self::Bottom,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    qsc_never_panics_every_f64 => {
        any_forward(&kani::any::<Qsc>());
        any_inverse(&kani::any::<Qsc>());
    };
}
