use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Sconic {
    fn any() -> Self {
        Self {
            n: kani::any(),
            rho_c: kani::any(),
            rho_0: kani::any(),
            sig: kani::any(),
            c1: kani::any(),
            c2: kani::any(),
            kind: kani::any(),
        }
    }
}

impl kani::Arbitrary for ConicKind {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Euler,
            1 => Self::Murd1,
            2 => Self::Murd2,
            3 => Self::Murd3,
            4 => Self::Pconic,
            5 => Self::Tissot,
            _ => Self::Vitk1,
        }
    }
}

impl kani::Arbitrary for Aitoff {
    fn any() -> Self {
        Self {
            wintri: kani::any(),
            cosphi1: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(22)]
    sconic_forward_never_panics_every_f64 => any_forward(&kani::any::<Sconic>());
    #[kani::unwind(22)]
    sconic_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Sconic>());
    #[kani::unwind(22)]
    aitoff_forward_never_panics_every_f64 => any_forward(&kani::any::<Aitoff>());
}

kernels_never_panic! {
    #[kani::unwind(2)]
    aitoff_inverse_never_panics_every_f64 => any_inverse(&Aitoff {
        wintri: false,
        cosphi1: kani::any(),
    });
}
