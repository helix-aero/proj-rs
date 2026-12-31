use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

impl kani::Arbitrary for Adams {
    fn any() -> Self {
        Self { mode: kani::any() }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Hemi,
            1 => Self::Ws1,
            _ => Self::Ws2,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(16)]
    adams_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Adams>());
    };
}
