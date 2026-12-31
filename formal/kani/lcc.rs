use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Lcc {
    fn any() -> Self {
        Self {
            a: kani::any(),
            ra: kani::any(),
            e: kani::any(),
            lam0: kani::any(),
            k0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            n: kani::any(),
            rho0: kani::any(),
            c: kani::any(),
        }
    }
}

kernels_never_panic! {
    lcc_forward_never_panics_every_f64 => {
        let lcc: Lcc = kani::any();
        let _ = lcc.forward_rad(kani::any(), kani::any());
    };
    lcc_inverse_never_panics_every_f64 => {
        let lcc: Lcc = kani::any();
        let _ = lcc.inverse(Projected {
            east: kani::any(),
            north: kani::any(),
        });
    };
}
