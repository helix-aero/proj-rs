use super::*;
use crate::kani_support::kernels_never_panic;

fn any_turned() -> ObTran {
    ObTran {
        frame: kani::any(),
        lamp: kani::any(),
        sin_pole: kani::any(),
        cos_pole: kani::any(),
        transverse: kani::any(),
        target: if kani::any() {
            Target::Angles
        } else {
            Target::Geocent
        },
    }
}

fn is_nan(answer: Result<Coord, TransformError>) -> bool {
    answer.is_ok_and(|answer| answer.x.is_nan() && answer.y.is_nan())
}

kernels_never_panic! {
    #[kani::unwind(3)]
    ob_tran_forward_gives_no_number_for_nan_or_infinity_every_f64 => {
        let (step, other): (ObTran, Coord) = (any_turned(), kani::any());
        assert!(is_nan(step.forward(Coord { x: f64::NAN, ..other })));
        assert!(is_nan(step.forward(Coord { y: f64::NAN, ..other })));
        kani::assume(!other.x.is_nan() && !other.y.is_nan());
        for infinity in [f64::INFINITY, f64::NEG_INFINITY] {
            assert!(step.forward(Coord { x: infinity, ..other }).is_err());
            assert!(step.forward(Coord { y: infinity, ..other }).is_err());
        }
    };
    #[kani::unwind(3)]
    ob_tran_inverse_gives_no_number_for_nan_or_infinity_every_f64 => {
        let (step, other): (ObTran, Coord) = (any_turned(), kani::any());
        assert!(is_nan(step.inverse(Coord { x: f64::NAN, ..other })));
        assert!(is_nan(step.inverse(Coord { y: f64::NAN, ..other })));
        kani::assume(!other.x.is_nan() && !other.y.is_nan());
        for infinity in [f64::INFINITY, f64::NEG_INFINITY] {
            assert!(step.inverse(Coord { x: infinity, ..other }).is_err());
            assert!(step.inverse(Coord { y: infinity, ..other }).is_err());
            assert!(step.inverse(Coord { z: infinity, ..other }).is_err());
            assert!(step.forward(Coord { z: infinity, ..other }).is_err());
        }
    };
}
