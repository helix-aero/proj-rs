use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for NsPer {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            phi0: kani::any(),
            p: kani::any(),
            rp: kani::any(),
            pn1: kani::any(),
            pfact: kani::any(),
            h: kani::any(),
            cg: kani::any(),
            sg: kani::any(),
            sw: kani::any(),
            cw: kani::any(),
            tilt: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::North,
            1 => Self::South,
            2 => Self::Equator,
            _ => Self::Oblique,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(11)]
    nsper_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<NsPer>());
    };
    #[kani::unwind(11)]
    nsper_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<NsPer>());
    };
}

fn any_geodetic(_: crate::ellipsoid::Ellipsoid, _: f64, _: f64, _: f64) -> (f64, f64, f64) {
    (kani::any(), kani::any(), kani::any())
}

fn any_dot(_: [f64; 3], _: [f64; 3]) -> f64 {
    kani::any()
}

fn any_along(_: &Perspective, _: [f64; 3], _: [f64; 3], _: f64, _: f64, _: f64) -> f64 {
    kani::any()
}

fn any_perspective() -> Perspective {
    Perspective {
        frame: kani::any(),
        origin: kani::any(),
        sin_phi0: kani::any(),
        cos_phi0: kani::any(),
        h: kani::any(),
        eye_height: kani::any(),
    }
}

kernels_never_panic! {
    #[kani::stub(f64::sqrt, crate::kani_support::any_of_one)]
    #[kani::stub(Perspective::meet, any_along)]
    #[kani::unwind(11)]
    perspective_never_panics_every_f64 => {
        let step = any_perspective();
        let _ = step.forward(kani::any());
        let _ = step.inverse(kani::any());
    };
    #[kani::stub(f64::sqrt, crate::kani_support::any_of_one)]
    #[kani::stub(cartesian_to_geodetic, any_geodetic)]
    #[kani::stub(dot, any_dot)]
    #[kani::unwind(101)]
    perspective_meets_the_height_every_f64 => {
        let _ = any_perspective().meet(kani::any(), kani::any(), kani::any(), kani::any(), kani::any());
    };
}
