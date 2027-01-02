use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::sin ](value: f64) -> f64;

pub assume_specification[ <f64>::cos ](value: f64) -> f64;

pub assume_specification[ <f64>::tan ](value: f64) -> f64;

pub assume_specification[ <f64>::atan ](value: f64) -> f64;

pub assume_specification[ <f64>::asin ](value: f64) -> f64;

pub assume_specification[ <f64>::acos ](value: f64) -> f64;

pub assume_specification[ <f64>::sqrt ](value: f64) -> f64;

pub assume_specification[ <f64>::exp ](value: f64) -> f64;

pub assume_specification[ <f64>::ln ](value: f64) -> f64;

pub assume_specification[ <f64>::abs ](value: f64) -> f64;

pub assume_specification[ <f64>::hypot ](a: f64, b: f64) -> f64;

pub assume_specification[ <f64>::atan2 ](a: f64, b: f64) -> f64;

pub assume_specification[ <f64>::powf ](a: f64, b: f64) -> f64;

pub assume_specification[ <f64>::max ](a: f64, b: f64) -> f64;

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn epsilon() -> f64 {
    f64::EPSILON
}

#[verifier::external_body]
fn sinh(value: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn atanh(value: f64) -> f64 {
    unimplemented!()
}

const PI: f64 = 3.141592653589793;

const FRAC_PI_2: f64 = 1.5707963267948966;

enum TransformError {
    OutsideDomain,
}

mod bipc {
    use super::*;

    const F: f64 = 1.89724742567461030582;
    const N: f64 = 0.63055844881274687180;
    const T: f64 = 1.27246578267089012270;
    const R104: f64 = 1.81514242207410275904;
    const EPS: f64 = 1e-10;

    fn unroll(neg: bool, rp: f64, az: f64, faz: f64, mut r: f64, mut previous: f64, mut z: f64) -> Result<f64, TransformError> {
        // verus-mirror:start bipc_unroll_loop
        let mut guard = 50;
        while guard != 0
            // verus-begin
            invariant
                0 <= guard,
            decreases guard,
            // verus-end
        {
            z = 2.0 * (r / F).powf(1.0 / N).atan();
            let al = (((0.5 * z).tan().powf(N) + (0.5 * (R104 - z)).tan().powf(N)) / T).acos();
            r = if faz < al {
                // prod: rp * (al + if neg { az } else { -az }).cos()
                rp * (al + if neg { az } else { minus(az) }).cos() // verus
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
        Ok(z)
    }
}

mod gnom {
    use super::*;

    struct GeodesicLine;

    impl GeodesicLine {
        #[verifier::external_body]
        fn position(&self, distance: f64) -> (f64, f64, f64, f64, f64) {
            unimplemented!()
        }
    }

    fn ellipsoid_inverse(line: &GeodesicLine, little: bool, rho: f64, eps: f64, mut distance: f64) -> (bool, f64, f64) {
        // verus-mirror:start gnom_ellipsoid_inverse_loop
        let mut count = 10;
        let mut trip = false;
        let mut lat = 0.0;
        let mut lon = 0.0;
        while count > 0
            // verus-begin
            decreases count,
            // verus-end
        {
            count -= 1;
            let (lat1, lon1, _along, reduced, scale) = line.position(distance);
            lat = lat1;
            lon = lon1;
            if trip {
                break;
            }
            let step = if little {
                (reduced - rho * scale) * scale
            } else {
                (rho * reduced - scale) * reduced
            };
            distance -= step;
            if !(step.abs() >= eps) {
                trip = true;
            }
        }
        // verus-mirror:end gnom_ellipsoid_inverse_loop
        (trip, lat, lon)
    }
}

mod natearth {
    use super::*;

    const B0: f64 = 1.007_226;
    const B1: f64 = 0.015_085;
    const B2: f64 = 0.044_475;
    const B3: f64 = 0.028_874;
    const B4: f64 = 0.005_916;
    const C1: f64 = 0.045_255;
    const C2: f64 = 0.311_325;
    const C3: f64 = 0.259_866;
    const C4: f64 = 0.065_076;

    fn inverse(y: f64, mut yc: f64) -> Result<f64, TransformError> {
        // verus-mirror:start natearth_inverse_loop
        let mut guard = 100;
        while guard != 0
            // verus-begin
            invariant
                0 <= guard,
            decreases guard,
            // verus-end
        {
            let y2 = yc * yc;
            let y4 = y2 * y2;
            let f = yc * (B0 + y2 * (B1 + y4 * (B2 + B3 * y2 + B4 * y4))) - y;
            let slope = B0 + y2 * (C1 + y4 * (C2 + C3 * y2 + C4 * y4));
            let tol = f / slope;
            yc -= tol;
            if tol.abs() < 1e-11 {
                break;
            }
            guard -= 1;
        }
        if guard == 0 {
            return Err(TransformError::OutsideDomain);
        }
        // verus-mirror:end natearth_inverse_loop
        Ok(yc)
    }
}

mod natearth2 {
    use super::*;

    const B0: f64 = 1.011_83;
    const B1: f64 = 0.026_25;
    const B2: f64 = 0.019_26;
    const B3: f64 = 0.003_96;
    const C1: f64 = 0.236_25;
    const C2: f64 = 0.211_86;
    const C3: f64 = 0.051_48;

    fn inverse(y: f64, mut yc: f64) -> Result<f64, TransformError> {
        // verus-mirror:start natearth2_inverse_loop
        let mut guard = 100;
        while guard != 0
            // verus-begin
            invariant
                0 <= guard,
            decreases guard,
            // verus-end
        {
            let y2 = yc * yc;
            let y4 = y2 * y2;
            let f = yc * (B0 + y4 * y4 * (B1 + B2 * y2 + B3 * y4)) - y;
            let slope = B0 + y4 * y4 * (C1 + C2 * y2 + C3 * y4);
            let tol = f / slope;
            yc -= tol;
            if tol.abs() < 1e-11 {
                break;
            }
            guard -= 1;
        }
        if guard == 0 {
            return Err(TransformError::OutsideDomain);
        }
        // verus-mirror:end natearth2_inverse_loop
        Ok(yc)
    }
}

mod som {
    use super::*;

    const TOL: f64 = 1e-7;

    const TWOPI_HALFPI: f64 = 7.853981633974483;

    struct Som {
        a2: f64,
        a4: f64,
        b: f64,
        c1: f64,
        c3: f64,
        q: f64,
        t: f64,
        w: f64,
        xj: f64,
        p22: f64,
        sa: f64,
        ca: f64,
        one_es: f64,
        rlm: f64,
        rlm2: f64,
    }

    impl Som {
        fn forward(&self, lam: f64, tanphi: f64, mut lampp: f64) -> (bool, f64, f64) {
            // verus-mirror:start som_forward_loops
            let mut lamt;
            let mut lamdp;
            let mut converged;
            let mut nn = 0;
            loop
                // verus-begin
                invariant_except_break
                    0 <= nn < 3,
                ensures
                    nn <= 3,
                decreases 3 - nn,
                // verus-end
            {
                let lamtp = lam + self.p22 * lampp;
                let cl = lamtp.cos();
                let fac = if cl < 0.0 {
                    lampp + lampp.sin() * FRAC_PI_2
                } else {
                    lampp - lampp.sin() * FRAC_PI_2
                };
                let mut sav = lampp;
                converged = false;
                let mut left = 51;
                loop
                    // verus-begin
                    invariant_except_break
                        0 < left <= 51,
                    ensures
                        left >= 0,
                    decreases left,
                    // verus-end
                {
                    lamt = lam + self.p22 * sav;
                    let c = lamt.cos();
                    let lamt_sin = if c.abs() < TOL { lamt - TOL } else { lamt };
                    let xlam = (self.one_es * tanphi * self.sa + lamt_sin.sin() * self.ca) / c;
                    lamdp = xlam.atan() + fac;
                    if (sav.abs() - lamdp.abs()).abs() < TOL {
                        converged = true;
                        break;
                    }
                    sav = lamdp;
                    left -= 1;
                    if left == 0 {
                        break;
                    }
                }
                nn += 1;
                if !converged || nn >= 3 || (lamdp > self.rlm && lamdp < self.rlm2) {
                    break;
                }
                if lamdp <= self.rlm {
                    lampp = TWOPI_HALFPI;
                } else if lamdp >= self.rlm2 {
                    lampp = FRAC_PI_2;
                }
            }
            // verus-mirror:end som_forward_loops
            (converged, lamt, lamdp)
        }

        fn inverse(&self, x: f64, y: f64) -> (f64, f64) {
            // verus-mirror:start som_inverse_loop
            let mut lamdp = x / self.b;
            let mut s;
            let mut nn = 50;
            // prod: #[cfg_attr(kani, kani::loop_invariant(0 < nn && nn <= 50))]
            // prod: #[cfg_attr(kani, kani::loop_decreases(nn))]
            loop
                // verus-begin
                invariant_except_break
                    0 < nn <= 50,
                ensures
                    nn >= 0,
                decreases nn,
                // verus-end
            {
                let sav = lamdp;
                let sd = lamdp.sin();
                let sdsq = sd * sd;
                s = self.p22
                    * self.sa
                    * lamdp.cos()
                    * ((1.0 + self.t * sdsq) / ((1.0 + self.w * sdsq) * (1.0 + self.q * sdsq))).sqrt();
                lamdp = x + y * s / self.xj
                    - self.a2 * (2.0 * lamdp).sin()
                    - self.a4 * (lamdp * 4.0).sin()
                    - s / self.xj * (self.c1 * lamdp.sin() + self.c3 * (lamdp * 3.0).sin());
                lamdp /= self.b;
                nn -= 1;
                if (lamdp - sav).abs() < TOL || nn == 0 {
                    break;
                }
            }
            // verus-mirror:end som_inverse_loop
            (lamdp, s)
        }
    }
}

mod geodesic {
    use super::*;

    const MAXIT1: u32 = 20;

    const MAXIT2: u32 = 83;

    const TOL0: f64 = 2.220446049250313e-16;

    const TOLB: f64 = 3.308722450212111e-24;

    enum Slope {
        Compute,
        Skip,
    }

    struct Lambda {
        lam12: f64,
        dlam12: f64,
        salp2: f64,
        calp2: f64,
    }

    struct Geodesic;

    #[verifier::external_body]
    fn tiny() -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn norm2(sine: &mut f64, cosine: &mut f64) {
    }

    impl Geodesic {
        #[verifier::external_body]
        fn lambda12(
            &self,
            sbet1: f64,
            cbet1: f64,
            dn1: f64,
            sbet2: f64,
            cbet2: f64,
            dn2: f64,
            salp1: f64,
            calp1: f64,
            slam120: f64,
            clam120: f64,
            slope: Slope,
            ca: &mut [f64; 7],
        ) -> Lambda {
            unimplemented!()
        }

        #[verifier::loop_isolation(false)]
        fn inverse_solution(
            &self,
            sbet1: f64,
            cbet1: f64,
            dn1: f64,
            sbet2: f64,
            cbet2: f64,
            dn2: f64,
            slam12: f64,
            clam12: f64,
            mut salp1: f64,
            mut calp1: f64,
            mut ca: [f64; 7],
        ) -> Lambda {
                // verus-mirror:start geodesic_inverse_solution_loop
                let mut numit = 0_u32;
                // prod: let (mut salp1a, mut calp1a, mut salp1b, mut calp1b) = (tiny(), 1.0, tiny(), -1.0);
                let (mut salp1a, mut calp1a, mut salp1b, mut calp1b) = (tiny(), 1.0, tiny(), minus(1.0)); // verus
                let mut tripn = false;
                let mut tripb = false;
                let lam = loop
                    // verus-begin
                    invariant
                        numit <= MAXIT2,
                    decreases MAXIT2 - numit,
                    // verus-end
                {
                    let lam = self.lambda12(
                        sbet1,
                        cbet1,
                        dn1,
                        sbet2,
                        cbet2,
                        dn2,
                        salp1,
                        calp1,
                        slam12,
                        clam12,
                        if numit < MAXIT1 {
                            Slope::Compute
                        } else {
                            Slope::Skip
                        },
                        &mut ca,
                    );
                    let v = lam.lam12;
                    let dv = lam.dlam12;
                    if tripb
                        || !(v.abs() >= (if tripn { 8.0 } else { 1.0 }) * TOL0)
                        || numit == MAXIT2
                    {
                        break lam;
                    }
                    if v > 0.0 && (numit > MAXIT1 || calp1 / salp1 > calp1b / salp1b) {
                        salp1b = salp1;
                        calp1b = calp1;
                    } else if v < 0.0 && (numit > MAXIT1 || calp1 / salp1 < calp1a / salp1a) {
                        salp1a = salp1;
                        calp1a = calp1;
                    }
                    if numit < MAXIT1 && dv > 0.0 {
                        // prod: let dalp1 = -v / dv;
                        let dalp1 = minus(v) / dv; // verus
                        if dalp1.abs() < PI {
                            let sdalp1 = dalp1.sin();
                            let cdalp1 = dalp1.cos();
                            let nsalp1 = salp1 * cdalp1 + calp1 * sdalp1;
                            if nsalp1 > 0.0 {
                                calp1 = calp1 * cdalp1 - salp1 * sdalp1;
                                salp1 = nsalp1;
                                norm2(&mut salp1, &mut calp1);
                                tripn = v.abs() <= 16.0 * TOL0;
                                numit += 1;
                                continue;
                            }
                        }
                    }
                    // The midpoint of the bracket is the next estimate.
                    salp1 = (salp1a + salp1b) / 2.0;
                    calp1 = (calp1a + calp1b) / 2.0;
                    norm2(&mut salp1, &mut calp1);
                    tripn = false;
                    tripb = (salp1a - salp1).abs() + (calp1a - calp1).abs() < TOLB
                        || (salp1 - salp1b).abs() + (calp1 - calp1b).abs() < TOLB;
                    numit += 1;
                };
                // verus-mirror:end geodesic_inverse_solution_loop
            lam
        }
    }
}

mod imw_p {
    use super::*;

    const TOL: f64 = 1e-10;

    #[verifier::external_body]
    fn on_globe(lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        unimplemented!()
    }

    struct Imw {
        phi1: f64,
        phi2: f64,
    }

    impl Imw {
        #[verifier::external_body]
        fn locate(&self, lam: f64, phi: f64) -> (f64, f64, f64) {
            unimplemented!()
        }

        // verus-mirror:start imw_p_inverse
        fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
            let mut phi = self.phi2;
            let mut lam = x / phi.cos();
            let mut yc;
            let mut tx;
            let mut ty;
            let mut i = 0;
            // prod: #[cfg_attr(kani, kani::loop_invariant(0 <= i && i < 1000))]
            loop
                // verus-begin
                invariant_except_break
                    0 <= i < 1000,
                ensures
                    i <= 1000,
                decreases 1000 - i,
                // verus-end
            {
                let located = self.locate(lam, phi);
                tx = located.0;
                ty = located.1;
                yc = located.2;
                let denom = ty - yc;
                if denom != 0.0 || (ty - y).abs() > TOL {
                    if denom == 0.0 {
                        return Err(TransformError::OutsideDomain);
                    }
                    phi = ((phi - self.phi1) * (y - yc) / denom) + self.phi1;
                }
                if tx != 0.0 && (tx - x).abs() > TOL {
                    lam = lam * x / tx;
                }
                i += 1;
                if i >= 1000 || ((tx - x).abs() <= TOL && (ty - y).abs() <= TOL) {
                    break;
                }
            }
            if i == 1000 {
                Err(TransformError::OutsideDomain)
            } else {
                on_globe(lam, phi)
            }
        }
        // verus-mirror:end imw_p_inverse
    }
}

mod deformation {
    use super::*;

    const TOL: f64 = 1e-8;

    #[derive(Clone, Copy)]
    struct Coord {
        x: f64,
        y: f64,
        z: f64,
        t: f64,
    }

    struct Deformation;

    impl Deformation {
        #[verifier::external_body]
        fn shift(&self, coord: Coord) -> Result<(f64, f64, f64), TransformError> {
            unimplemented!()
        }
    }

    // verus-mirror:start deformation_reverse
    fn reverse(step: &Deformation, input: Coord, dt: f64) -> Result<(f64, f64, f64), TransformError> {
        let delta = step.shift(input)?;
        let mut x = input.x - dt * delta.0;
        let mut y = input.y - dt * delta.1;
        let mut z = input.z - dt * delta.2;
        let mut left = 10i32;
        loop
            // verus-begin
            invariant_except_break
                0 < left <= 10,
            ensures
                left >= 0,
            decreases left,
            // verus-end
        {
            let at = Coord {
                x,
                y,
                z,
                t: input.t,
            };
            let delta = step.shift(at)?;
            let dif_x = x + dt * delta.0 - input.x;
            let dif_y = y + dt * delta.1 - input.y;
            let dif_z = z + dt * delta.2 - input.z;
            x -= dif_x;
            y -= dif_y;
            z -= dif_z;
            left -= 1;
            if left == 0 || dif_x.hypot(dif_y).hypot(dif_z) <= TOL {
                break;
            }
        }
        Ok((x, y, z))
    }
    // verus-mirror:end deformation_reverse
}

mod projmath {
    use super::*;

    // verus-mirror:start projmath_sinhpsi2tanphi
    pub(crate) fn sinhpsi2tanphi(taup: f64, e: f64) -> Result<f64, ()> {
        // prod: let rooteps = f64::EPSILON.sqrt();
        let rooteps = epsilon().sqrt(); // verus
        let tol = rooteps / 10.0;
        let tmax = 2.0 / rooteps;
        let e2m = 1.0 - e * e;
        let stol = tol * 1.0_f64.max(taup.abs());
        let mut tau = if taup.abs() > 70.0 {
            taup * (e * atanh(e)).exp()
        } else {
            taup / e2m
        };
        if !(tau.abs() < tmax) {
            return Ok(tau);
        }
        let mut i = 5;
        loop
            // verus-begin
            invariant
                0 <= i <= 5,
            decreases i,
            // verus-end
        {
            if i == 0 {
                return Err(());
            }
            let tau1 = (1.0 + tau * tau).sqrt();
            // prod: let sig = crate::fmath::sinh(e * atanh(e * tau / tau1));
            let sig = sinh(e * atanh(e * tau / tau1)); // verus
            let taupa = (1.0 + sig * sig).sqrt() * tau - sig * tau1;
            let dtau = ((taup - taupa) * (1.0 + e2m * (tau * tau)))
                / (e2m * tau1 * (1.0 + taupa * taupa).sqrt());
            tau += dtau;
            if !(dtau.abs() >= stol) {
                break;
            }
            i -= 1;
        }
        Ok(tau)
    }
    // verus-mirror:end projmath_sinhpsi2tanphi
}

fn main() {
}

} // verus!
