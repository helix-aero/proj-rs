use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Laea {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sinb1: kani::any(),
            cosb1: kani::any(),
            xmf: kani::any(),
            ymf: kani::any(),
            qp: kani::any(),
            dd: kani::any(),
            rq: kani::any(),
            phi0: kani::any(),
            ellips: kani::any(),
            n: kani::any(),
            e: kani::any(),
            es: kani::any(),
            one_es: kani::any(),
            fwd_coeffs: kani::any(),
            inv_coeffs: kani::any(),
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
    #[kani::unwind(7)]
    laea_forward_never_panics_every_f64 => any_forward(&kani::any::<Laea>());
    #[kani::unwind(7)]
    laea_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Laea>());
}
