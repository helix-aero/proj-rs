use super::*;
use crate::kani_support::never_panics;

fn any_place(_: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

never_panics! {
    #[kani::unwind(16)]
    generic_inverse_never_panics_every_f64 => {
        let _ = generic_inverse_2d(
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            any_place,
        );
    };
}
