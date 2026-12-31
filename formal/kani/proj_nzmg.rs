use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Nzmg {
    fn any() -> Self {
        Self {
            frame: kani::any(),
            lam0: kani::any(),
            phi0: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    nzmg_step_forward_never_panics_every_f64 => {
        let step: Nzmg = kani::any();
        let _ = step.forward(kani::any());
    };
    #[kani::unwind(11)]
    nzmg_polynomials_never_panic_every_f64 => {
        let z = Complex {
            re: kani::any(),
            im: kani::any(),
        };
        let _ = zpolyd1(z, &BF);
        let _ = horner(kani::any(), &TPHI);
    };
}
