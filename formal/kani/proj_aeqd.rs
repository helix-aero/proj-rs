use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Aeqd {
    fn any() -> Self {
        let guam: bool = kani::any();
        Self {
            mode: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            phi0: kani::any(),
            es: kani::any(),
            e: kani::any(),
            mp: kani::any(),
            m1: kani::any(),
            meridian: (guam || kani::any()).then(kani::any),
            geodesic: None,
            guam,
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::North,
            1 => Self::South,
            2 => Self::Equator,
            _ => Self::Oblique,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(8)]
    aeqd_forward_never_panics_every_f64 => any_forward(&kani::any::<Aeqd>());
    #[kani::unwind(8)]
    aeqd_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Aeqd>());
}
