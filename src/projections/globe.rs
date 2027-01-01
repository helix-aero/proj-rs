use crate::engine::TransformError;
use std::f64::consts::FRAC_PI_2;

const ROUNDING: f64 = 1e-9;

/// The place that the inverse of a projection found, in radians. A point beyond the edge of the
/// map has a latitude beyond the pole: PROJ gives it, and its own forward refuses it. Within
/// 1e-9 rad (6 mm on the Earth) the latitude is the pole.
///
/// # Errors
///
/// [`TransformError::OutsideDomain`] for a latitude farther beyond the pole.
pub(crate) fn on_globe(lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
    if phi.abs() > FRAC_PI_2 + ROUNDING {
        return Err(TransformError::OutsideDomain);
    }
    Ok((lam, phi.clamp(-FRAC_PI_2, FRAC_PI_2)))
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_globe.rs"]
mod kani_proofs;
