//! Bipolar conic of the western hemisphere, PROJ 9.9 `bipc.cpp`.

#![allow(
    clippy::pedantic,
    reason = "constants and branches are transcribed from bipc.cpp"
)]

use crate::engine::{classic_step, CreateError, Frame, Kernel, Params, TransformError};
use std::f64::consts::{FRAC_PI_2, PI};

const EPS: f64 = 1e-10;
const ONEEPS: f64 = 1.000_000_001;
const LAM_B: f64 = -0.348_949_767_262_506_815_39;
const N: f64 = 0.630_558_448_812_746_871_80;
const F: f64 = 1.897_247_425_674_610_305_82;
const AZ_AB: f64 = 0.816_500_436_746_863_631_66;
const AZ_BA: f64 = 1.822_618_438_561_859_251_33;
const T: f64 = 1.272_465_782_670_890_122_70;
const RHO_C: f64 = 1.207_091_215_215_687_219_27;
const C_AZC: f64 = 0.696_915_230_386_783_755_19;
const S_AZC: f64 = 0.717_153_513_311_436_075_55;
const C45: f64 = 0.707_106_781_186_547_524_69;
const S45: f64 = 0.707_106_781_186_547_524_10;
const C20: f64 = 0.939_692_620_785_908_384_11;
const S20: f64 = -0.342_020_143_325_668_732_87;
const R110: f64 = 1.919_862_177_193_762_533_60;
const R104: f64 = 1.815_142_422_074_102_759_04;

fn clamp_acos(mut z: f64) -> Result<f64, TransformError> {
    if z.abs() > 1.0 {
        if z.abs() > ONEEPS {
            return Err(TransformError::OutsideDomain);
        }
        z = z.clamp(-1.0, 1.0);
    }
    Ok(z.acos())
}

struct Bipc {
    noskew: bool,
}

/// How far from the asked point an answer may be drawn, on the unit sphere.
const SAME_POINT: f64 = 1e-7;

impl Bipc {
    /// Far south the cone that draws a point is not always the one on its side of the map: an
    /// answer is kept only if it is drawn where it was asked.
    fn checked(
        &self,
        place: Result<(f64, f64), TransformError>,
        drawn: (f64, f64),
    ) -> Result<(f64, f64), TransformError> {
        let (lam, phi) = place?;
        let (x, y) = self.forward(lam, phi)?;
        if (x - drawn.0).hypot(y - drawn.1) <= SAME_POINT {
            Ok((lam, phi))
        } else {
            Err(TransformError::OutsideDomain)
        }
    }
}

impl Kernel for Bipc {
    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        let cphi = phi.cos();
        let sphi = phi.sin();
        let mut cdlam = (LAM_B - lam).cos();
        let mut sdlam = (LAM_B - lam).sin();
        let pole = (phi.abs() - FRAC_PI_2).abs() < EPS;
        let tphi = sphi / cphi;
        let mut az = if pole {
            if phi < 0.0 {
                PI
            } else {
                0.0
            }
        } else {
            sdlam.atan2(C45 * (tphi - cdlam))
        };
        let tag = az > AZ_BA;
        let (z, av, mut y) = if tag {
            sdlam = lam + R110;
            cdlam = sdlam.cos();
            sdlam = sdlam.sin();
            let z = clamp_acos(S20 * sphi + C20 * cphi * cdlam)?;
            if !pole {
                az = sdlam.atan2(C20 * tphi - S20 * cdlam);
            }
            (z, AZ_AB, RHO_C)
        } else {
            let z = clamp_acos(S45 * (sphi + cphi * cdlam))?;
            (z, AZ_BA, -RHO_C)
        };
        if z < 0.0 {
            return Err(TransformError::OutsideDomain);
        }
        let t_pow = (0.5 * z).tan().powf(N);
        let mut r = F * t_pow;
        let al = 0.5 * (R104 - z);
        if al < 0.0 {
            return Err(TransformError::OutsideDomain);
        }
        let al = clamp_acos((t_pow + al.tan().powf(N)) / T)?;
        let t = N * (av - az);
        if t.abs() < al {
            r /= (al + if tag { t } else { -t }).cos();
        }
        let mut x = r * t.sin();
        y += (if tag { -r } else { r }) * t.cos();
        if self.noskew {
            let saved = x;
            x = -x * C_AZC - y * S_AZC;
            y = -y * C_AZC + saved * S_AZC;
        }
        Ok((x, y))
    }

    fn inverse(&self, mut x: f64, mut y: f64) -> Result<(f64, f64), TransformError> {
        let drawn = (x, y);
        if self.noskew {
            let saved = x;
            x = -x * C_AZC + y * S_AZC;
            y = -y * C_AZC - saved * S_AZC;
        }
        let near = if x < 0.0 { Cone::B } else { Cone::A };
        match self.checked(near.unroll(x, y), drawn) {
            Ok(place) => Ok(place),
            Err(_) => self.checked(near.other().unroll(x, y), drawn),
        }
    }
}

/// The two oblique cones of the map, by their pole.
#[derive(Clone, Copy)]
enum Cone {
    A,
    B,
}

impl Cone {
    fn other(self) -> Self {
        match self {
            Self::A => Self::B,
            Self::B => Self::A,
        }
    }

    fn unroll(self, x: f64, mut y: f64) -> Result<(f64, f64), TransformError> {
        let neg = matches!(self, Self::B);
        let (s, c, av) = if neg {
            y = RHO_C - y;
            (S20, C20, AZ_AB)
        } else {
            y += RHO_C;
            (S45, C45, AZ_BA)
        };
        let rp = x.hypot(y);
        let mut az = x.atan2(y);
        let faz = az.abs();
        let mut r = rp;
        let mut previous = rp;
        let mut z = 0.0;
        // verus-mirror:start bipc_unroll_loop
        let mut guard = 50;
        while guard != 0 {
            z = 2.0 * (r / F).powf(1.0 / N).atan();
            let al = (((0.5 * z).tan().powf(N) + (0.5 * (R104 - z)).tan().powf(N)) / T).acos();
            r = if faz < al {
                rp * (al + if neg { az } else { -az }).cos()
            } else {
                rp
            };
            if (previous - r).abs() < EPS {
                break;
            }
            previous = r;
            guard -= 1;
        }
        if guard == 0 {
            return Err(TransformError::OutsideDomain);
        }
        // verus-mirror:end bipc_unroll_loop
        az = av - az / N;
        let phi = (s * z.cos() + c * z.sin() * az.cos()).asin();
        let mut lam = az.sin().atan2(c / z.tan() - s * az.cos());
        if neg {
            lam -= R110;
        } else {
            lam = LAM_B - lam;
        }
        Ok((lam, phi))
    }
}

pub(crate) fn extra_keys(name: &str) -> Option<&'static [&'static str]> {
    if name == "bipc" {
        Some(&["ns"])
    } else {
        None
    }
}

pub(crate) fn build(
    name: &str,
    params: &Params,
    frame: &Frame,
) -> Result<Option<Box<dyn crate::engine::Step>>, CreateError> {
    if name == "bipc" {
        Ok(Some(classic_step(
            frame,
            Bipc {
                noskew: params.switch("ns")?,
            },
        )))
    } else {
        Ok(None)
    }
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_bipc.rs"]
mod kani_proofs;
