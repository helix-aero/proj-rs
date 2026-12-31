use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Sch {
    fn any() -> Self {
        Self {
            frame: kani::any(),
            sphere: kani::any(),
            rcurv: kani::any(),
            offset: kani::any(),
            rot: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(4)]
    sch_step_forward_never_panics_every_f64 => {
        let step: Sch = kani::any();
        let _ = step.forward(kani::any());
    };
    #[kani::unwind(4)]
    sch_step_inverse_never_panics_every_f64 => {
        let step: Sch = kani::any();
        let _ = step.inverse(kani::any());
    };
}
