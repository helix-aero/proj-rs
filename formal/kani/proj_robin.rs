use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

fn any_of_row(_: Coefs, _: f64) -> f64 {
    kani::any()
}

kernels_never_panic! {
    robin_forward_never_panics_every_f64 => any_forward(&Robin);
    #[kani::stub(poly, any_of_row)]
    #[kani::stub(slope, any_of_row)]
    #[kani::unwind(101)]
    #[kani::solver(kissat)]
    robin_inverse_never_panics_every_f64 => any_inverse(&Robin);
}
