use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

static COEFFICIENTS: [Complex; 10] = [Complex { re: 0.5, im: 0.25 }; 10];

fn any_mod_ster(terms: usize) -> ModSter {
    ModSter {
        coeff: &COEFFICIENTS[..terms],
        phi0: kani::any(),
        schio: kani::any(),
        cchio: kani::any(),
        e: kani::any(),
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    mod_ster_forward_never_panics_every_f64 => any_forward(&any_mod_ster(10));
    #[kani::unwind(11)]
    mod_ster_polynomials_never_panic_every_f64 => {
        let z = Complex {
            re: kani::any(),
            im: kani::any(),
        };
        let _ = zpolyd1(z, &COEFFICIENTS);
        let _ = conformal_inverse_step(kani::any(), kani::any(), kani::any(), kani::any());
    };
}
