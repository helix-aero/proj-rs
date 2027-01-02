//! `fwd_prepare`, `fwd_finalize` (`src/fwd.cpp`), `inv_prepare` and `inv_finalize` (`src/inv.cpp`)
//! around a step that reads no origin and no unit itself: the shift grids, the deformation models
//! and `topocentric`.

use crate::engine::{
    finish_angular, prepare_forward, wrap_longitude, Coord, Frame, IoKind, Step, TransformError,
};

type SharedStep = std::sync::Arc<dyn Step>;

struct Framed {
    inner: SharedStep,
    frame: Frame,
}

const BARE: &[&str] = &[
    "hgridshift",
    "vgridshift",
    "gridshift",
    "xyzgridshift",
    "deformation",
    "defmodel",
    "topocentric",
];

/// `inner` in the origin and the units of `frame`; `inner` itself when it has none.
pub(super) fn wrap(name: &str, inner: SharedStep, frame: &Frame) -> SharedStep {
    let neutral = frame.lam0 == 0.0
        && frame.from_greenwich == 0.0
        && frame.x0 == 0.0
        && frame.y0 == 0.0
        && frame.z0 == 0.0
        && frame.to_meter == 1.0
        && frame.vto_meter == 1.0
        && !frame.geoc
        && frame.lon_wrap.is_none();
    if neutral || !BARE.contains(&name) {
        return inner;
    }
    std::sync::Arc::new(Framed {
        inner,
        frame: frame.clone(),
    })
}

impl Framed {
    fn enter_forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        if self.inner.input_kind() != IoKind::Angular || coord.x.is_nan() || coord.y.is_nan() {
            return Ok(coord);
        }
        let (x, y) = prepare_forward(&self.frame, coord.x, coord.y)?;
        Ok(Coord { x, y, ..coord })
    }

    fn leave_forward(&self, coord: Coord) -> Coord {
        let frame = &self.frame;
        match self.inner.output_kind() {
            IoKind::Angular => Coord {
                x: wrap_longitude(frame.lon_wrap, coord.x),
                z: frame.vfr_meter * (coord.z + frame.z0),
                ..coord
            },
            IoKind::Cartesian => Coord {
                x: coord.x * frame.fr_meter,
                y: coord.y * frame.fr_meter,
                z: coord.z * frame.fr_meter,
                t: coord.t,
            },
            IoKind::Projected => Coord {
                x: frame.fr_meter * (coord.x + frame.x0),
                y: frame.fr_meter * (coord.y + frame.y0),
                z: frame.vfr_meter * (coord.z + frame.z0),
                t: coord.t,
            },
            IoKind::Degrees | IoKind::Any => coord,
        }
    }

    fn enter_inverse(&self, coord: Coord) -> Coord {
        let frame = &self.frame;
        match self.inner.output_kind() {
            IoKind::Angular => Coord {
                z: frame.vto_meter * coord.z - frame.z0,
                ..coord
            },
            IoKind::Cartesian => Coord {
                x: coord.x * frame.to_meter,
                y: coord.y * frame.to_meter,
                z: coord.z * frame.to_meter,
                t: coord.t,
            },
            IoKind::Projected => Coord {
                x: frame.to_meter * coord.x - frame.x0,
                y: frame.to_meter * coord.y - frame.y0,
                z: frame.vto_meter * coord.z - frame.z0,
                t: coord.t,
            },
            IoKind::Degrees | IoKind::Any => coord,
        }
    }

    fn leave_inverse(&self, coord: Coord) -> Coord {
        if self.inner.input_kind() != IoKind::Angular {
            return coord;
        }
        let (x, y) = finish_angular(&self.frame, coord.x, coord.y);
        Coord { x, y, ..coord }
    }
}

impl Step for Framed {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let coord = self.inner.forward(self.enter_forward(coord)?)?;
        Ok(self.leave_forward(coord))
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let coord = self.inner.inverse(self.enter_inverse(coord))?;
        Ok(self.leave_inverse(coord))
    }

    fn input_kind(&self) -> IoKind {
        self.inner.input_kind()
    }

    fn output_kind(&self) -> IoKind {
        self.inner.output_kind()
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        self.inner.distance_ellipsoid()
    }

    fn computes_height(&self) -> bool {
        self.inner.computes_height()
    }

    fn output_to_metre(&self) -> f64 {
        self.frame.to_meter
    }
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_framed.rs"]
mod kani_proofs;
