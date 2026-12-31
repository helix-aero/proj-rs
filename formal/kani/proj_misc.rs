use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

kernels_never_panic! {
    #[kani::unwind(21)]
    misc_a_forward_never_panics_every_f64 => {
        any_forward(&August);
        any_forward(&Boggs);
        any_forward(&Denoy);
        any_forward(&Larr);
        any_forward(&Lask);
        any_forward(&Nell);
    };
    #[kani::unwind(21)]
    misc_a_inverse_never_panics_every_f64 => {
        any_inverse(&August);
        any_inverse(&Boggs);
        any_inverse(&Denoy);
        any_inverse(&Larr);
        any_inverse(&Lask);
        any_inverse(&Nell);
    };
    #[kani::unwind(21)]
    misc_b_forward_never_panics_every_f64 => {
        any_forward(&Putp2);
        any_forward(&Wag7);
    };
    #[kani::unwind(21)]
    misc_b_inverse_never_panics_every_f64 => {
        any_inverse(&Putp2);
        any_inverse(&Wag7);
    };
}
