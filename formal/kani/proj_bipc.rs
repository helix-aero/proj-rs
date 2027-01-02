use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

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

fn any_unrolled(_: Cone, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::stub(Cone::unroll, any_unrolled)]
    #[kani::unwind(12)]
    bipc_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Bipc>());
    #[kani::unwind(51)]
    a_cone_of_bipc_unrolls_every_f64 => {
        let cone = if kani::any() { Cone::A } else { Cone::B };
        let _ = cone.unroll(kani::any(), kani::any());
    };
}
