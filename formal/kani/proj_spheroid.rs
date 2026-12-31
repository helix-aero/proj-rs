use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Geoc {
    fn any() -> Self {
        Self { frame: kani::any() }
    }
}

kernels_never_panic! {
    geoc_step_forward_never_panics_every_f64 => {
        let step: Geoc = kani::any();
        let _ = step.forward(kani::any());
    };
    geoc_step_inverse_never_panics_every_f64 => {
        let step: Geoc = kani::any();
        let _ = step.inverse(kani::any());
    };
}
