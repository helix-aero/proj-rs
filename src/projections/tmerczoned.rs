//! Transverse Mercator Zoned Grid System.
//!
//! Port of PROJ 9.9 `src/projections/tmerczoned.cpp`. The inner transverse
//! Mercator is built with this ellipsoid and `k0`, and with a zero origin:
//! `pj_tmerc` on a fresh `PJ` does not copy the parent `phi0`.

use std::f64::consts::TAU;

use crate::engine::{classic_step, CreateError, Frame, Kernel, Params, TransformError};
use crate::tmerc::Tmerc;
use crate::{Projected, ProjectionError};

pub(crate) const KEYS: &[&str] = &["width"];

pub(crate) fn extra_keys(name: &str) -> Option<&'static [&'static str]> {
    if name == "tmerczoned" {
        Some(KEYS)
    } else {
        None
    }
}

pub(crate) fn build(
    name: &str,
    params: &Params,
    frame: &Frame,
) -> Result<Option<Box<dyn crate::engine::Step>>, CreateError> {
    if name != "tmerczoned" {
        return Ok(None);
    }
    Ok(Some(build_zoned(params, frame)?))
}

struct Zoned {
    tmerc: Tmerc,
    zone_width: f64,
    /// `1_000_000 / a`, in the kernel's semi-major units.
    offset: f64,
    ra: f64,
    /// A zone reaches past the middle of the gap between two false eastings.
    overlap: bool,
}

impl Kernel for Zoned {
    // verus-mirror:start tmerczoned_forward
    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        let mut lam = lam;
        if lam < 0.0 {
            lam += TAU;
        }
        // Bias the lower bound inclusive and the upper bound exclusive.
        const EPS: f64 = 1e-12;
        let zone = whole_zone(lam / self.zone_width + EPS)? + 1;
        let center = (f64::from(zone) - 0.5) * self.zone_width;
        let xy = self
            .tmerc
            .forward_rad(lam - center, phi)
            .map_err(step_err)?;
        Ok((
            xy.east * self.ra + f64::from(zone) * self.offset,
            xy.north * self.ra,
        ))
    }
    // verus-mirror:end tmerczoned_forward

    // verus-mirror:start tmerczoned_inverse
    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        let zone = whole_zone(x / self.offset + 0.5)?;
        let (offset, lat) = self.inverse_in(zone, x, y)?;
        if self.overlap {
            // The easting may also be one of the next zone. Only a point that belongs to a single
            // zone has an answer.
            let local = x - f64::from(zone) * self.offset;
            let next = if local < 0.0 { zone - 1 } else { zone + 1 };
            if next >= 1 {
                if let Ok((other, other_lat)) = self.inverse_in(next, x, y) {
                    if self.holds(other) {
                        if self.holds(offset) {
                            return Err(TransformError::OutsideDomain);
                        }
                        return Ok((self.longitude(next, other), other_lat));
                    }
                }
            }
        }
        Ok((self.longitude(zone, offset), lat))
    }
    // verus-mirror:end tmerczoned_inverse
}

impl Zoned {
    /// Longitude from the centre of `zone`, and latitude.
    fn inverse_in(&self, zone: i32, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        let local = x - f64::from(zone) * self.offset;
        let geo = self
            .tmerc
            .inverse(Projected {
                east: local / self.ra,
                north: y / self.ra,
            })
            .map_err(step_err)?;
        Ok((geo.lon_deg.to_radians(), geo.lat_deg.to_radians()))
    }

    fn holds(&self, offset: f64) -> bool {
        const EDGE: f64 = 1e-9;
        offset.abs() <= 0.5 * self.zone_width + EDGE
    }

    fn longitude(&self, zone: i32, offset: f64) -> f64 {
        offset + (f64::from(zone) - 0.5) * self.zone_width
    }
}

fn build_zoned(
    params: &Params,
    frame: &Frame,
) -> Result<Box<dyn crate::engine::Step>, CreateError> {
    let Some(zone_width) = params.radians("width")? else {
        return Err(CreateError::MissingArgument("width"));
    };
    if !(zone_width.is_finite() && zone_width > 0.0) {
        return Err(CreateError::IllegalValue("width"));
    }
    let tmerc =
        Tmerc::try_new(frame.earth, 0.0, 0.0, frame.k0, 0.0, 0.0).map_err(|error| match error {
            ProjectionError::InvalidScale => CreateError::IllegalValue("k_0"),
            ProjectionError::NonFinite => CreateError::IllegalValue("a"),
            _ => CreateError::IllegalValue("parameter"),
        })?;
    let offset = 1_000_000.0 * frame.earth.ra();
    let half_width = tmerc
        .forward_rad(0.5 * zone_width, 0.0)
        .map_or(f64::INFINITY, |edge| edge.east * frame.earth.ra());
    Ok(classic_step(
        frame,
        Zoned {
            tmerc,
            zone_width,
            offset,
            ra: frame.earth.ra(),
            overlap: half_width >= 0.5 * offset,
        },
    ))
}

fn step_err(error: ProjectionError) -> TransformError {
    match error {
        ProjectionError::NonFinite => TransformError::NonFinite,
        ProjectionError::InvalidLatitude => TransformError::InvalidCoord,
        _ => TransformError::OutsideDomain,
    }
}

#[expect(
    clippy::cast_possible_truncation,
    clippy::as_conversions,
    reason = "the range was checked against i32"
)]
fn whole_zone(value: f64) -> Result<i32, TransformError> {
    let truncated = value.trunc();
    if truncated.abs() < f64::from(i32::MAX) {
        Ok(truncated as i32)
    } else {
        Err(TransformError::OutsideDomain)
    }
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_tmerczoned.rs"]
mod kani_proofs;
