use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Uv {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Linear,
            1 => Self::Quadratic,
            2 => Self::Tangent,
            _ => Self::None,
        }
    }
}

impl kani::Arbitrary for S2 {
    fn any() -> Self {
        Self {
            frame: kani::any(),
            face: kani::any(),
            uv: kani::any(),
        }
    }
}

kernels_never_panic! {
    s2_step_forward_never_panics_every_f64 => {
        let step: S2 = kani::any();
        let _ = step.forward(kani::any());
    };
    s2_step_inverse_never_panics_every_f64 => {
        let step: S2 = kani::any();
        let _ = step.inverse(kani::any());
    };
}
