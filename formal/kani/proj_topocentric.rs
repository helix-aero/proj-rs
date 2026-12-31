use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Topo {
    fn any() -> Self {
        Self {
            x0: kani::any(),
            y0: kani::any(),
            z0: kani::any(),
            sinphi: kani::any(),
            cosphi: kani::any(),
            sinlam: kani::any(),
            coslam: kani::any(),
        }
    }
}

kernels_never_panic! {
    topo_step_forward_never_panics_every_f64 => {
        let step: Topo = kani::any();
        let _ = step.forward(kani::any());
    };
    topo_step_inverse_never_panics_every_f64 => {
        let step: Topo = kani::any();
        let _ = step.inverse(kani::any());
    };
}
