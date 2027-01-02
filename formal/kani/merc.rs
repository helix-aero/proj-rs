use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Mercator {
    fn any() -> Self {
        Self {
            a: kani::any(),
            k0: kani::any(),
            lam0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            model: kani::any(),
        }
    }
}

impl kani::Arbitrary for Model {
    fn any() -> Self {
        if kani::any() {
            Self::Sphere
        } else {
            Self::Ellipsoid { e: kani::any() }
        }
    }
}

kernels_never_panic! {
    mercator_forward_never_panics_every_f64 => {
        let mercator: Mercator = kani::any();
        let _ = mercator.forward_rad(kani::any(), kani::any());
    };
    mercator_inverse_never_panics_every_f64 => {
        let mercator: Mercator = kani::any();
        let _ = mercator.inverse(Projected {
            east: kani::any(),
            north: kani::any(),
        });
    };
}

kernels_never_panic! {
    mercator_refuses_what_is_not_finite_every_f64 => {
        let mercator: Mercator = kani::any();
        let (x, y): (f64, f64) = (kani::any(), kani::any());
        kani::assume(!x.is_finite() || !y.is_finite());
        assert!(mercator.forward_rad(x, y).is_err());
        assert!(mercator.inverse(Projected { east: x, north: y }).is_err());
    };
}
