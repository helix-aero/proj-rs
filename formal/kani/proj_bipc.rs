use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

impl kani::Arbitrary for Bipc {
    fn any() -> Self {
        Self {
            noskew: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(12)]
    bipc_forward_never_panics_every_f64 => any_forward(&kani::any::<Bipc>());
}
