use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Chamb {
    fn any() -> Self {
        Self {
            station: kani::any(),
            x: kani::any(),
            y: kani::any(),
            beta_1: kani::any(),
            beta_2: kani::any(),
        }
    }
}

impl kani::Arbitrary for Station {
    fn any() -> Self {
        Self {
            phi: kani::any(),
            lam: kani::any(),
            cosphi: kani::any(),
            sinphi: kani::any(),
            distance: kani::any(),
            azimuth: kani::any(),
            x: kani::any(),
            y: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(4)]
    chamb_never_panics_every_f64 => {
        any_forward(&kani::any::<Chamb>());
        any_inverse(&kani::any::<Chamb>());
    };
}

fn any_angle(_: &Params, _: &str) -> Result<Option<f64>, CreateError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(CreateError::MissingArgument("lat_1"))
    }
}

fn any_leg(_: f64, _: f64, _: f64, _: f64, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

fn any_corner(_: f64, _: f64, _: f64) -> Result<f64, TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::unwind(6)]
    #[kani::stub(Params::radians, any_angle)]
    #[kani::stub(vect, any_leg)]
    #[kani::stub(lc, any_corner)]
    #[kani::stub(adjlon, crate::kani_support::any_of_one)]
    the_three_stations_of_chamb_are_joined_in_a_ring_every_f64 => {
        let Ok(params) = Params::parse("") else {
            return;
        };
        let built = build("chamb", &params, &kani::any());
        kani::cover!(built.is_ok());
    };
}
