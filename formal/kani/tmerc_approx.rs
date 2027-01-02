use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for ApproxTmerc {
    fn any() -> Self {
        Self {
            a: kani::any(),
            ra: kani::any(),
            k0: kani::any(),
            lam0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            es: kani::any(),
            esp: kani::any(),
            ml0: kani::any(),
            meridian: kani::any(),
        }
    }
}

kernels_never_panic! {
    approx_tmerc_forward_never_panics_every_f64 => {
        let tmerc: ApproxTmerc = kani::any();
        let _ = tmerc.forward(kani::any(), kani::any());
    };
    approx_tmerc_inverse_never_panics_every_f64 => {
        let tmerc: ApproxTmerc = kani::any();
        let _ = tmerc.inverse(Projected {
            east: kani::any(),
            north: kani::any(),
        });
    };
}
