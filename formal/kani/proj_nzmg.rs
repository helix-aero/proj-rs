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

fn any_polynomial(_: Complex, _: &[Complex]) -> (Complex, Complex) {
    let any_complex = || Complex {
        re: kani::any(),
        im: kani::any(),
    };
    (any_complex(), any_complex())
}

kernels_never_panic! {
    #[kani::stub(zpolyd1, any_polynomial)]
    #[kani::stub(horner, crate::kani_support::any_of_series)]
    #[kani::unwind(21)]
    nzmg_inverse_never_panics_every_f64 => {
        let step: Nzmg = kani::any();
        let _ = step.inverse(kani::any());
    };
}
