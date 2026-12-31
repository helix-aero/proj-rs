use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

impl kani::Arbitrary for Imw {
    fn any() -> Self {
        Self {
            p_coeff: kani::any(),
            pp: kani::any(),
            q_coeff: kani::any(),
            qp: kani::any(),
            r1: kani::any(),
            r2: kani::any(),
            sin1: kani::any(),
            sin2: kani::any(),
            c2: kani::any(),
            phi1: kani::any(),
            phi2: kani::any(),
            mode: kani::any(),
            es: kani::any(),
            meridian: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::NeitherZero,
            1 => Self::Phi1Zero,
            _ => Self::Phi2Zero,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(8)]
    imw_p_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Imw>());
    };
    imw_p_locate_never_panics_every_f64 => {
        let map: Imw = kani::any();
        let _ = map.locate(kani::any(), kani::any());
    };
}
