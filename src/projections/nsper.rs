//! Near-sided and tilted perspective.
//!
//! Port of PROJ 9.9 `src/projections/nsper.cpp`. Height is divided by the
//! semi-major axis inside the kernel, which still returns units of `a`.

#![allow(clippy::pedantic, reason = "formulae follow PROJ nsper.cpp")]

use crate::engine::{
    cartesian_to_geodetic, classic_step, finish_angular, geodetic_to_cartesian, prepare_forward,
    Coord, CreateError, Frame, IoKind, Kernel, Params, Step, TransformError,
};
use std::f64::consts::FRAC_PI_2;

const EPS10: f64 = 1e-10;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    North,
    South,
    Equator,
    Oblique,
}

struct NsPer {
    mode: Mode,
    sinph0: f64,
    cosph0: f64,
    phi0: f64,
    p: f64,
    rp: f64,
    pn1: f64,
    pfact: f64,
    h: f64,
    cg: f64,
    sg: f64,
    sw: f64,
    cw: f64,
    tilt: bool,
}

impl Kernel for NsPer {
    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        let sinphi = phi.sin();
        let cosphi = phi.cos();
        let mut coslam = lam.cos();
        let mut y = match self.mode {
            Mode::Oblique => self.sinph0 * sinphi + self.cosph0 * cosphi * coslam,
            Mode::Equator => cosphi * coslam,
            Mode::South => -sinphi,
            Mode::North => sinphi,
        };
        if y < self.rp {
            return Err(TransformError::OutsideDomain);
        }
        y = self.pn1 / (self.p - y);
        let mut x = y * cosphi * lam.sin();
        y = match self.mode {
            Mode::Oblique => y * (self.cosph0 * sinphi - self.sinph0 * cosphi * coslam),
            Mode::Equator => y * sinphi,
            Mode::North => {
                coslam = -coslam;
                y * cosphi * coslam
            }
            Mode::South => y * cosphi * coslam,
        };
        if self.tilt {
            let yt = y * self.cg + x * self.sg;
            let ba = 1.0 / (yt * self.sw * self.h + self.cw);
            x = (x * self.cg - y * self.sg) * self.cw * ba;
            y = yt * ba;
        }
        Ok((x, y))
    }

    fn inverse(&self, mut x: f64, mut y: f64) -> Result<(f64, f64), TransformError> {
        if self.tilt {
            let yt = 1.0 / (self.pn1 - y * self.sw);
            let bm = self.pn1 * x * yt;
            let bq = self.pn1 * y * self.cw * yt;
            x = bm * self.cg + bq * self.sg;
            y = bq * self.cg - bm * self.sg;
        }
        let rh = x.hypot(y);
        if rh.abs() <= EPS10 {
            return Ok((0.0, self.phi0));
        }
        let sinz = 1.0 - rh * rh * self.pfact;
        if sinz < 0.0 {
            return Err(TransformError::OutsideDomain);
        }
        let sinz = (self.p - sinz.sqrt()) / (self.pn1 / rh + rh / self.pn1);
        let cosz = (1.0 - sinz * sinz).sqrt();
        let phi = match self.mode {
            Mode::Oblique => {
                let phi = (cosz * self.sinph0 + y * sinz * self.cosph0 / rh).asin();
                y = (cosz - self.sinph0 * phi.sin()) * rh;
                x *= sinz * self.cosph0;
                phi
            }
            Mode::Equator => {
                let phi = (y * sinz / rh).asin();
                y = cosz * rh;
                x *= sinz;
                phi
            }
            Mode::North => {
                y = -y;
                cosz.asin()
            }
            Mode::South => -cosz.asin(),
        };
        Ok((x.atan2(y), phi))
    }
}

/// EPSG 9838, `Vertical Perspective` (guidance note 7-2): the point, with its height, is seen from
/// `h` metres above the topocentric origin, and drawn on the plane tangent at that origin. The
/// earth is the ellipsoid. PROJ has no such projection: it writes 9838 as the spherical `nsper`.
///
/// Two points at the same height can be on one line of sight, one on each side of the horizon.
/// They have the same image, and the inverse gives the nearer one.
struct Perspective {
    frame: Frame,
    origin: [f64; 3],
    sin_phi0: f64,
    cos_phi0: f64,
    h: f64,
    /// Height of the viewpoint above the ellipsoid.
    eye_height: f64,
}

impl Perspective {
    fn new(frame: &Frame, h: f64, origin_height: f64) -> Result<Self, CreateError> {
        if !(h > 0.0 && h.is_finite()) {
            return Err(CreateError::illegal("Invalid value for h"));
        }
        let (x, y, z) = geodetic_to_cartesian(frame.earth, 0.0, frame.phi0, origin_height);
        Ok(Self {
            frame: frame.clone(),
            origin: [x, y, z],
            sin_phi0: frame.phi0.sin(),
            cos_phi0: frame.phi0.cos(),
            h,
            eye_height: origin_height + h,
        })
    }

    /// Geocentric position of a point given east, north and up of the origin.
    fn geocentric(&self, [east, north, up]: [f64; 3]) -> [f64; 3] {
        let [x, y, z] = self.origin;
        [
            x - north * self.sin_phi0 + up * self.cos_phi0,
            y + east,
            z + north * self.cos_phi0 + up * self.sin_phi0,
        ]
    }

    fn viewpoint(&self) -> [f64; 3] {
        self.geocentric([0.0, 0.0, self.h])
    }

    /// Height of a place above the plane tangent at the origin.
    fn up(&self, place: [f64; 3]) -> f64 {
        (place[0] - self.origin[0]) * self.cos_phi0 + (place[2] - self.origin[2]) * self.sin_phi0
    }

    /// Whether the viewpoint sees a place, whose vertical is `normal`: it is above the horizontal
    /// plane of the place, or nothing of the ellipsoid is between them.
    fn sees(&self, place: [f64; 3], normal: [f64; 3]) -> bool {
        let eye = self.viewpoint();
        if dot(
            normal,
            [eye[0] - place[0], eye[1] - place[1], eye[2] - place[2]],
        ) > 0.0
        {
            return true;
        }
        let (a, b) = (self.frame.earth.a(), self.frame.earth.b());
        let from = [eye[0] / a, eye[1] / a, eye[2] / b];
        let ray = [
            place[0] / a - from[0],
            place[1] / a - from[1],
            place[2] / b - from[2],
        ];
        let nearest = (-dot(from, ray) / dot(ray, ray)).clamp(0.0, 1.0);
        let near = [
            from[0] + nearest * ray[0],
            from[1] + nearest * ray[1],
            from[2] + nearest * ray[2],
        ];
        self.up(place) < self.h && dot(near, near) >= 1.0
    }

    /// How far along the line, in `ray`, the height is the one asked: between `under`, where it is that one or less, and `over`, where it is more.
    /// Newton's rounds stay between the two, then each round halves what is left: there is always an answer.
    fn meet(&self, eye: [f64; 3], ray: [f64; 3], height: f64, under: f64, over: f64) -> f64 {
        const CLOSE: f64 = 1e-7;
        let length = dot(ray, ray).sqrt();
        let (mut under, mut over, mut along) = (under, over, under);
        for round in 0..100 {
            let at = point(eye, ray, along);
            let (lam, phi, found) = cartesian_to_geodetic(self.frame.earth, at[0], at[1], at[2]);
            if found > height {
                over = along;
            } else {
                under = along;
            }
            if (found - height).abs() < CLOSE || (over - under).abs() * length < CLOSE {
                return along;
            }
            let next = along - (found - height) / dot(vertical(lam, phi), ray);
            along = if round < 10 && (next - under) * (next - over) < 0.0 {
                next
            } else {
                0.5 * (under + over)
            };
        }
        along
    }
}

/// The point of a line that is `along` times `ray` away from its start.
fn point(start: [f64; 3], ray: [f64; 3], along: f64) -> [f64; 3] {
    [
        start[0] + along * ray[0],
        start[1] + along * ray[1],
        start[2] + along * ray[2],
    ]
}

/// Unit vector of the vertical at a longitude and a latitude.
fn vertical(lam: f64, phi: f64) -> [f64; 3] {
    [phi.cos() * lam.cos(), phi.cos() * lam.sin(), phi.sin()]
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

impl Step for Perspective {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let frame = &self.frame;
        let (lam, phi) = prepare_forward(frame, coord.x, coord.y)?;
        let (x, y, z) = geodetic_to_cartesian(frame.earth, lam, phi, coord.z);
        if !self.sees([x, y, z], vertical(lam, phi)) {
            return Err(TransformError::OutsideDomain);
        }
        let [ox, oy, oz] = self.origin;
        let (dx, dy, dz) = (x - ox, y - oy, z - oz);
        let north = dz * self.cos_phi0 - dx * self.sin_phi0;
        let scale = self.h / (self.h - self.up([x, y, z]));
        Ok(Coord {
            x: frame.fr_meter * (scale * dy + frame.x0),
            y: frame.fr_meter * (scale * north + frame.y0),
            z: frame.vfr_meter * (coord.z + frame.z0),
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let frame = &self.frame;
        let height = frame.vto_meter * coord.z - frame.z0;
        let plane = self.geocentric([
            frame.to_meter * coord.x - frame.x0,
            frame.to_meter * coord.y - frame.y0,
            0.0,
        ]);
        let eye = self.viewpoint();
        let ray = [plane[0] - eye[0], plane[1] - eye[1], plane[2] - eye[2]];
        let (a, b) = (frame.earth.a() + height, frame.earth.b() + height);
        let shape = [1.0 / a, 1.0 / a, 1.0 / b];
        let scaled = |v: [f64; 3]| [v[0] * shape[0], v[1] * shape[1], v[2] * shape[2]];
        let (e, r) = (scaled(eye), scaled(ray));
        let (qa, qb, qc) = (dot(r, r), dot(e, r), dot(e, e) - 1.0);
        let root = qb * qb - qa * qc;
        if !(root >= 0.0) {
            return Err(TransformError::OutsideDomain);
        }
        let (under, over) = if height < self.eye_height {
            ((-qb - root.sqrt()) / qa, 0.0)
        } else {
            let reach = dot(eye, eye).sqrt() + a;
            ((-qb + root.sqrt()) / qa, reach / dot(ray, ray).sqrt())
        };
        let at = point(eye, ray, self.meet(eye, ray, height, under, over));
        let (lam, phi, _) = cartesian_to_geodetic(frame.earth, at[0], at[1], at[2]);
        if !self.sees(at, vertical(lam, phi)) {
            return Err(TransformError::OutsideDomain);
        }
        let (lam, phi) = finish_angular(frame, lam, phi);
        Ok(Coord {
            x: lam,
            y: phi,
            z: height,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Projected
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }
}

pub(crate) fn extra_keys(name: &str) -> Option<&'static [&'static str]> {
    match name {
        "nsper" => Some(&["h", "h_0", "ellipsoidal"]),
        "tpers" => Some(&["h", "tilt", "azi"]),
        _ => None,
    }
}

fn finish(
    frame: &Frame,
    height: f64,
    tilt: bool,
    cg: f64,
    sg: f64,
    cw: f64,
    sw: f64,
) -> Result<Box<dyn crate::engine::Step>, CreateError> {
    let pn1 = height / frame.earth.a();
    if pn1 <= 0.0 || pn1 > 1e10 {
        return Err(CreateError::illegal("Invalid value for h"));
    }
    let mode = if (frame.phi0.abs() - FRAC_PI_2).abs() < EPS10 {
        if frame.phi0 < 0.0 {
            Mode::South
        } else {
            Mode::North
        }
    } else if frame.phi0.abs() < EPS10 {
        Mode::Equator
    } else {
        Mode::Oblique
    };
    let (sinph0, cosph0) = if mode == Mode::Oblique {
        (frame.phi0.sin(), frame.phi0.cos())
    } else {
        (0.0, 0.0)
    };
    let p = 1.0 + pn1;
    Ok(classic_step(
        frame,
        NsPer {
            mode,
            sinph0,
            cosph0,
            phi0: frame.phi0,
            p,
            rp: 1.0 / p,
            pn1,
            pfact: (p + 1.0) / pn1,
            h: 1.0 / pn1,
            cg,
            sg,
            sw,
            cw,
            tilt,
        },
    ))
}

pub(crate) fn build(
    name: &str,
    params: &Params,
    frame: &Frame,
) -> Result<Option<Box<dyn crate::engine::Step>>, CreateError> {
    match name {
        "nsper" => {
            let height = params.number("h")?.unwrap_or(0.0);
            if params.flag("ellipsoidal") {
                let origin_height = params.number("h_0")?.unwrap_or(0.0);
                return Ok(Some(Box::new(Perspective::new(
                    frame,
                    height,
                    origin_height,
                )?)));
            }
            Ok(Some(finish(frame, height, false, 1.0, 0.0, 1.0, 0.0)?))
        }
        "tpers" => {
            let height = params.number("h")?.unwrap_or(0.0);
            let omega = params.radians("tilt")?.unwrap_or(0.0);
            let gamma = params.radians("azi")?.unwrap_or(0.0);
            Ok(Some(finish(
                frame,
                height,
                true,
                gamma.cos(),
                gamma.sin(),
                omega.cos(),
                omega.sin(),
            )?))
        }
        _ => Ok(None),
    }
}

#[cfg(kani)]
#[path = "../../formal/kani/proj_nsper.rs"]
mod kani_proofs;
