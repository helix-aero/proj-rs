use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

kernels_never_panic! {
    #[kani::unwind(101)]
    patterson_never_panics_every_f64 => {
        any_forward(&Patterson);
        any_inverse(&Patterson);
    };
}
