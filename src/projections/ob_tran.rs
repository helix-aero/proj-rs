//! General oblique transformation.
//!
//! With `+o_proj=longlat` and its aliases the forward result is the rotated
//! longitude and latitude in radians, and PROJ marks the output unit as
//! "whatever": a caller that wants degrees adds a `unitconvert` step.

#![allow(
    clippy::pedantic,
    reason = "the pole rotation follows Snyder 5-7 through 5-10 in ob_tran.cpp"
)]

use crate::angle::adjlon;
use crate::engine::{
    finish_angular, prepare_forward, refuse_infinite, Coord, CreateError, Frame, IoKind, Operation,
    Params, Step, TransformError, UnitForward,
};
use std::f64::consts::FRAC_PI_2;

const TOL: f64 = 1e-10;
const ONE_TOL: f64 = 1.000_000_000_000_01;

struct ObTran {
    frame: Frame,
    lamp: f64,
    sin_pole: f64,
    cos_pole: f64,
    transverse: bool,
    target: Target,
}

/// `Q->link` of `ob_tran.cpp`: only its `fwd` and `inv` are called, without the preparation and the
/// finalization of its own frame.
enum Target {
    /// `P->right` is radians: the rotated angles are the result.
    Angles,
    /// `geocent.cpp`: its kernel returns the angles, in units of the semi-major axis.
    Geocent,
    Projection(Operation),
}

pub(crate) fn extra_keys(name: &str) -> Option<&'static [&'static str]> {
    if name == "ob_tran" {
        Some(&[
            "o_proj", "o_lat_p", "o_lon_p", "o_alpha", "o_lon_c", "o_lat_c", "o_lon_1", "o_lat_1",
            "o_lon_2", "o_lat_2",
        ])
    } else {
        None
    }
}

pub(crate) fn build(
    name: &str,
    params: &Params,
    frame: &Frame,
) -> Result<Option<Box<dyn Step>>, CreateError> {
    if name != "ob_tran" {
        return Ok(None);
    }
    let Some(target) = params.text("o_proj") else {
        if params.flag("o_proj") {
            return Err(CreateError::missing(
                "Failed to find projection to be rotated",
            ));
        }
        return Err(CreateError::missing("Missing parameter: o_proj"));
    };
    if target.is_empty() || target == "ob_tran" {
        return Err(CreateError::missing(
            "Failed to find projection to be rotated",
        ));
    }
    let (lamp, pole) = pole(params)?;
    let transverse = pole.abs() <= TOL;
    let target = if matches!(target, "latlon" | "latlong" | "longlat" | "lonlat") {
        Target::Angles
    } else if target == "geocent" {
        Target::Geocent
    } else {
        let child = Operation::create_keeping_unknown(&child_definition(target, params))?;
        params.mark_read_texts(
            child
                .parameters()
                .iter()
                .filter(|parameter| parameter.used)
                .map(|parameter| parameter.text.as_str()),
        );
        Target::Projection(child)
    };
    Ok(Some(Box::new(ObTran {
        frame: frame.clone(),
        lamp,
        sin_pole: pole.sin(),
        cos_pole: pole.cos(),
        transverse,
        target,
    })))
}

fn child_definition(target: &str, params: &Params) -> String {
    let mut parts = vec![format!("proj={target}")];
    for (key, value) in params.entries() {
        // `proj` adds this marker to the parent only; a strict child create refuses it.
        if matches!(
            key,
            "proj"
                | "break_cs2cs_recursion"
                | "o_proj"
                | "o_lat_p"
                | "o_lon_p"
                | "o_alpha"
                | "o_lon_c"
                | "o_lat_c"
                | "o_lon_1"
                | "o_lat_1"
                | "o_lon_2"
                | "o_lat_2"
                | "inv"
                | "axis"
                | "datum"
                | "geoc"
                | "towgs84"
                | "nadgrids"
                | "geoidgrids"
        ) {
            continue;
        }
        match value {
            Some(text) => parts.push(format!("{key}={text}")),
            None => parts.push(key.to_owned()),
        }
    }
    parts.join(" ")
}

fn pole(params: &Params) -> Result<(f64, f64), CreateError> {
    if params.flag("o_alpha") {
        let lamc = params.radians("o_lon_c")?.unwrap_or(0.0);
        let phic = params.radians("o_lat_c")?.unwrap_or(0.0);
        let alpha = params.radians("o_alpha")?.unwrap_or(0.0);
        if (phic.abs() - FRAC_PI_2).abs() <= TOL {
            return Err(CreateError::IllegalValue("o_lat_c"));
        }
        let lamp = lamc + atan2_small(-alpha.cos(), -alpha.sin() * phic.sin());
        let pole = asin_clamped((phic.cos() * alpha.sin()).clamp(-1.0, 1.0))?;
        return Ok((lamp, pole));
    }
    if params.flag("o_lat_p") {
        let lamp = params.radians("o_lon_p")?.unwrap_or(0.0);
        let pole = params.radians("o_lat_p")?.unwrap_or(0.0);
        return Ok((lamp, pole));
    }
    let lam1 = params.radians("o_lon_1")?.unwrap_or(0.0);
    let phi1 = params.radians("o_lat_1")?.unwrap_or(0.0);
    let lam2 = params.radians("o_lon_2")?.unwrap_or(0.0);
    let phi2 = params.radians("o_lat_2")?.unwrap_or(0.0);
    if phi1.abs() > FRAC_PI_2 - TOL {
        return Err(CreateError::IllegalValue("o_lat_1"));
    }
    if phi2.abs() > FRAC_PI_2 - TOL {
        return Err(CreateError::IllegalValue("o_lat_2"));
    }
    if (phi1 - phi2).abs() < TOL || phi1.abs() < TOL {
        return Err(CreateError::IllegalValue("o_lat_1"));
    }
    let lamp = (phi1.cos() * phi2.sin() * lam1.cos() - phi1.sin() * phi2.cos() * lam2.cos())
        .atan2(phi1.sin() * phi2.cos() * lam2.sin() - phi1.cos() * phi2.sin() * lam1.sin());
    let pole = (-(lamp - lam1).cos() / phi1.tan()).atan();
    Ok((lamp, pole))
}

struct Same;

impl UnitForward for Same {
    fn lam0(&self) -> f64 {
        0.0
    }

    fn unit_forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        Ok((lam, phi))
    }

    fn unit_inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        Ok((x, y))
    }
}

impl Step for ObTran {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                z: coord.z,
                t: coord.t,
            });
        }
        refuse_infinite(coord)?;
        let (lam, phi) = prepare_forward(&self.frame, coord.x, coord.y)?;
        let (lam, phi) = self.rotate(lam, phi, false)?;
        let Some(unit) = self.unit()? else {
            return Ok(Coord {
                x: lam,
                y: phi,
                ..coord
            });
        };
        let frame = &self.frame;
        let (x, y) = unit.unit_forward(lam, phi)?;
        Ok(Coord {
            x: frame.fr_meter * (frame.earth.a() * x + frame.x0),
            y: frame.fr_meter * (frame.earth.a() * y + frame.y0),
            z: frame.vfr_meter * (coord.z + frame.z0),
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let unit = self.unit()?;
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                z: coord.z,
                t: coord.t,
            });
        }
        refuse_infinite(coord)?;
        let frame = &self.frame;
        let (lam, phi, z) = match unit {
            None => (coord.x, coord.y, coord.z),
            Some(unit) => {
                let x = (frame.to_meter * coord.x - frame.x0) * frame.earth.ra();
                let y = (frame.to_meter * coord.y - frame.y0) * frame.earth.ra();
                let (lam, phi) = unit.unit_inverse(x, y)?;
                (lam, phi, frame.vto_meter * coord.z - frame.z0)
            }
        };
        let (lam, phi) = self.rotate(lam, phi, true)?;
        let (x, y) = finish_angular(frame, lam, phi);
        Ok(Coord {
            x,
            y,
            z,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        match self.target {
            Target::Angles => IoKind::Any,
            Target::Geocent | Target::Projection(_) => IoKind::Projected,
        }
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }
}

impl ObTran {
    /// The kernel of the target, `None` for angles. A target with no 2D kernel (`helmert`, `sch`,
    /// a grid) fails here, as PROJ leaves `P->fwd` and `P->inv` null.
    fn unit(&self) -> Result<Option<&dyn UnitForward>, TransformError> {
        match &self.target {
            Target::Angles => Ok(None),
            Target::Geocent => Ok(Some(&Same)),
            Target::Projection(child) => child
                .unit_projection()
                .map(|unit| Some(unit.forward))
                .ok_or(TransformError::NoInverse),
        }
    }

    fn rotate(&self, lam: f64, phi: f64, inverse: bool) -> Result<(f64, f64), TransformError> {
        if self.transverse {
            return self.rotate_transverse(lam, phi, inverse);
        }
        if inverse {
            let shifted = lam - self.lamp;
            let (sinphi, cosphi) = (phi.sin(), phi.cos());
            let coslam = shifted.cos();
            let phi = asin_checked(self.sin_pole * sinphi + self.cos_pole * cosphi * coslam)?;
            let lam = atan2_small(
                cosphi * shifted.sin(),
                self.sin_pole * cosphi * coslam - self.cos_pole * sinphi,
            );
            Ok((lam, phi))
        } else {
            let (sinphi, cosphi) = (phi.sin(), phi.cos());
            let coslam = lam.cos();
            let lam = adjlon(
                atan2_small(
                    cosphi * lam.sin(),
                    self.sin_pole * cosphi * coslam + self.cos_pole * sinphi,
                ) + self.lamp,
            );
            let phi = asin_checked(self.sin_pole * sinphi - self.cos_pole * cosphi * coslam)?;
            Ok((lam, phi))
        }
    }

    fn rotate_transverse(
        &self,
        lam: f64,
        phi: f64,
        inverse: bool,
    ) -> Result<(f64, f64), TransformError> {
        if inverse {
            let cosphi = phi.cos();
            let shifted = lam - self.lamp;
            let lam = atan2_small(cosphi * shifted.sin(), -phi.sin());
            let phi = asin_checked(cosphi * shifted.cos())?;
            Ok((lam, phi))
        } else {
            let cosphi = phi.cos();
            let coslam = lam.cos();
            let lam = adjlon(atan2_small(cosphi * lam.sin(), phi.sin()) + self.lamp);
            let phi = asin_checked(-cosphi * coslam)?;
            Ok((lam, phi))
        }
    }
}

fn asin_checked(value: f64) -> Result<f64, TransformError> {
    let magnitude = value.abs();
    if magnitude >= 1.0 {
        if magnitude > ONE_TOL {
            return Err(TransformError::OutsideDomain);
        }
        return Ok(if value < 0.0 { -FRAC_PI_2 } else { FRAC_PI_2 });
    }
    Ok(value.asin())
}

fn asin_clamped(value: f64) -> Result<f64, CreateError> {
    asin_checked(value).map_err(|_| CreateError::IllegalValue("o_alpha"))
}

fn atan2_small(y: f64, x: f64) -> f64 {
    if y.abs() < 1e-50 && x.abs() < 1e-50 {
        0.0
    } else {
        y.atan2(x)
    }
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_ob_tran.rs"]
mod kani_proofs;
