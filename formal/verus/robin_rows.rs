use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone, Copy)]
struct Coefs {
    c0: f32,
    c1: f32,
    c2: f32,
    c3: f32,
}

enum TransformError {
    OutsideDomain,
}

const NODES: i64 = 18;

#[verifier::external_body]
const X: [Coefs; 19] = [Coefs { c0: 0.0, c1: 0.0, c2: 0.0, c3: 0.0 }; 19];

#[verifier::external_body]
const Y: [Coefs; 19] = [Coefs { c0: 0.0, c1: 0.0, c2: 0.0, c3: 0.0 }; 19];

#[verifier::external_body]
const FXC: f64 = 0.8487;

#[verifier::external_body]
const FYC: f64 = 1.3523;

#[verifier::external_body]
const ONEEPS: f64 = 1.000_001;

uninterp spec fn greater(node: f32, phi: f64) -> bool;

#[verifier::external_body]
fn is_greater(node: f32, phi: f64) -> (result: bool)
    ensures
        result == greater(node, phi),
{
    f64::from(node) > phi
}

#[verifier::external_body]
fn is_at_most(node: f32, phi: f64) -> (result: bool)
    ensures
        result ==> !greater(node, phi),
{
    f64::from(node) <= phi
}

#[verifier::external_body]
fn size(value: f64) -> f64 {
    value.abs()
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn less(left: f64, right: f64) -> bool {
    left < right
}

#[verifier::external_body]
fn past_the_pole(phi: f64) -> bool {
    phi >= 1.0
}

#[verifier::external_body]
fn pole(y: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn wide(value: f32) -> f64 {
    f64::from(value)
}

#[verifier::external_body]
fn half_turn(lam: f64) -> Result<f64, ()> {
    unimplemented!()
}

#[verifier::external_body]
fn node_below(phi: f64) -> i64 {
    (phi * NODES as f64).floor() as i64
}

#[verifier::external_body]
fn start_in(phi: f64, row: Coefs, next: Coefs) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn newton_step(row: Coefs, t: f64, phi: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn latitude(index: i64, t: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn poly(coef: Coefs, z: f64) -> f64 {
    unimplemented!()
}

struct Robin;

impl Robin {
    // verus-mirror:start robin_inverse
    // prod: fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
    // verus-begin
    fn inverse(&self, x: f64, y: f64) -> (result: Result<(f64, f64), TransformError>)
    {
    // verus-end
        let mut lam = x / FXC;
        // prod: let mut phi = (y / FYC).abs();
        let mut phi = size(y / FYC); // verus
        // prod: if phi >= 1.0 {
        if past_the_pole(phi) { // verus
            // prod: if phi > ONEEPS {
            if less(ONEEPS, phi) { // verus
                return Err(TransformError::OutsideDomain);
            }
            // prod: phi = if y < 0.0 { -FRAC_PI_2 } else { FRAC_PI_2 };
            phi = pole(y); // verus
            // prod: lam /= f64::from(X[NODES as usize].c0);
            lam = lam / wide(X[NODES as usize].c0); // verus
            // prod: let lam = half_turn(lam).map_err(|()| TransformError::OutsideDomain)?;
            let lam = match half_turn(lam) { Ok(lam) => lam, Err(_) => return Err(TransformError::OutsideDomain) }; // verus
            return Ok((lam, phi));
        }
        // prod: let mut index = (phi * NODES as f64).floor() as i64;
        let mut index = node_below(phi); // verus
        if index < 0 || index >= NODES {
            return Err(TransformError::OutsideDomain);
        }
        // verus-begin
        let ghost mut way = 0int;
        // verus-end
        loop
            // verus-begin
            invariant
                0 <= index < NODES,
                -1 <= way <= 1,
                way == -1 ==> greater(Y@[index + 1].c0, phi),
                way == 1 ==> !greater(Y@[index as int].c0, phi),
            ensures
                0 <= index < NODES,
            decreases
                if way == 0 { 40int } else if way == -1 { index as int } else { NODES - index },
            // verus-end
        {
            // prod: if f64::from(Y[index as usize].c0) > phi {
            if is_greater(Y[index as usize].c0, phi) { // verus
                index -= 1;
                proof { way = -1; } // verus
            // prod: } else if f64::from(Y[(index + 1) as usize].c0) <= phi {
            } else if is_at_most(Y[(index + 1) as usize].c0, phi) { // verus
                index += 1;
                proof { way = 1; } // verus
            } else {
                break;
            }
            // prod: if !(0..NODES).contains(&index) {
            if index < 0 || index >= NODES { // verus
                return Err(TransformError::OutsideDomain);
            }
        }
        let row = Y[index as usize];
        // prod: let mut t = 5.0 * (phi - f64::from(row.c0))
        // prod: / (f64::from(Y[(index + 1) as usize].c0) - f64::from(row.c0));
        let mut t = start_in(phi, row, Y[(index + 1) as usize]); // verus
        let mut guard = 100;
        while guard != 0
            // verus-begin
            invariant
                0 <= guard <= 100,
            decreases guard,
            // verus-end
        {
            // prod: let step = (poly(row, t) - phi) / slope(row, t);
            let step = newton_step(row, t, phi); // verus
            // prod: t -= step;
            t = t - step; // verus
            // prod: if step.abs() < 1e-10 {
            if less(size(step), 1e-10) { // verus
                break;
            }
            guard -= 1;
        }
        if guard == 0 {
            return Err(TransformError::OutsideDomain);
        }
        // prod: phi = (5.0 * index as f64 + t) * DEG;
        phi = latitude(index, t); // verus
        // prod: if y < 0.0 {
        if less(y, 0.0) { // verus
            // prod: phi = -phi;
            phi = minus(phi); // verus
        }
        // prod: lam /= poly(X[index as usize], t);
        lam = lam / poly(X[index as usize], t); // verus
        // prod: let lam = half_turn(lam).map_err(|()| TransformError::OutsideDomain)?;
        let lam = match half_turn(lam) { Ok(lam) => lam, Err(_) => return Err(TransformError::OutsideDomain) }; // verus
        Ok((lam, phi))
    }
    // verus-mirror:end robin_inverse
}

} // verus!

fn main() {}
