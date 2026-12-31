use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Tmerc {
    fn any() -> Self {
        Self {
            a: kani::any(),
            ra: kani::any(),
            lam0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            qn: kani::any(),
            zb: kani::any(),
            cgb: kani::any(),
            cbg: kani::any(),
            utg: kani::any(),
            gtu: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    tmerc_forward_never_panics_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let _ = tmerc.forward_rad(kani::any(), kani::any());
    };
    #[kani::unwind(7)]
    tmerc_inverse_never_panics_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let _ = tmerc.inverse(Projected {
            east: kani::any(),
            north: kani::any(),
        });
    };
}
