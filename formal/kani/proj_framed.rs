use super::*;
use crate::kani_support::never_panics;

struct AnyInner {
    reads: IoKind,
    writes: IoKind,
}

fn through(coord: Coord) -> Result<Coord, TransformError> {
    if kani::any() {
        return Err(TransformError::OutsideDomain);
    }
    let axis = |value: f64| {
        if value.is_nan() {
            value
        } else {
            kani::any()
        }
    };
    Ok(Coord {
        x: axis(coord.x),
        y: axis(coord.y),
        z: axis(coord.z),
        t: coord.t,
    })
}

impl Step for AnyInner {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        through(coord)
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        through(coord)
    }

    fn input_kind(&self) -> IoKind {
        self.reads
    }

    fn output_kind(&self) -> IoKind {
        self.writes
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (kani::any(), kani::any())
    }
}

fn any_kind() -> IoKind {
    match kani::any::<u8>() {
        0 => IoKind::Angular,
        1 => IoKind::Cartesian,
        2 => IoKind::Projected,
        3 => IoKind::Degrees,
        _ => IoKind::Any,
    }
}

fn any_framed() -> Framed {
    Framed {
        inner: std::sync::Arc::new(AnyInner {
            reads: any_kind(),
            writes: any_kind(),
        }),
        frame: kani::any(),
    }
}

fn assert_no_number_from_nan(point: Coord, answer: Result<Coord, TransformError>) {
    if let Ok(answer) = answer {
        assert!(!point.x.is_nan() || answer.x.is_nan());
        assert!(!point.z.is_nan() || answer.z.is_nan());
    }
}

never_panics! {
    a_frame_makes_no_number_of_a_nan_every_f64 => {
        let (step, point): (Framed, Coord) = (any_framed(), kani::any());
        assert_no_number_from_nan(point, step.forward(point));
        assert_no_number_from_nan(point, step.inverse(point));
    };
    a_frame_of_angles_refuses_infinity_every_f64 => {
        let (step, point): (Framed, Coord) = (any_framed(), kani::any());
        kani::assume(step.inner.input_kind() == IoKind::Angular);
        kani::assume(!point.x.is_nan() && !point.y.is_nan());
        if point.x.is_infinite() || point.y.is_infinite() {
            assert!(step.forward(point).is_err());
        }
    };
}
