use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

kernels_never_panic! {
    robin_forward_never_panics_every_f64 => any_forward(&Robin);
}
