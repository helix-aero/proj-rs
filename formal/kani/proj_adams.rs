use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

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

fn any_raw(_: Mode, _: f64, _: f64) -> Result<Raw, TransformError> {
    if kani::any() {
        Ok(Raw {
            x: kani::any(),
            y: kani::any(),
            outside: kani::any(),
        })
    } else {
        Err(TransformError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::stub(adams_forward, any_raw)]
    #[kani::unwind(16)]
    adams_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Adams>());
}
