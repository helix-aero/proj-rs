use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for PeirceQ {
    fn any() -> Self {
        Self {
            shape: kani::any(),
            scrollx: kani::any(),
            scrolly: kani::any(),
        }
    }
}

impl kani::Arbitrary for Shape {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Square,
            1 => Self::Diamond,
            2 => Self::North,
            3 => Self::South,
            4 => Self::Horizontal,
            _ => Self::Vertical,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(17)]
    peirce_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<PeirceQ>());
    };
}

fn any_search<F: FnMut(f64, f64) -> (f64, f64)>(
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: f64,
    _: F,
) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

fn any_point(_: f64, _: f64) -> (f64, f64) {
    kani::any()
}

kernels_never_panic! {
    #[kani::stub(generic_inverse, any_search)]
    #[kani::unwind(9)]
    peirce_inverse_never_panics_every_f64 => any_inverse(&kani::any::<PeirceQ>());
    #[kani::unwind(16)]
    the_search_of_peirce_never_panics_every_f64 => {
        let _ = generic_inverse(
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            any_point,
        );
    };
}
