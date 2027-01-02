use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::abs ](value: f64) -> f64
;

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

spec fn triangle(count: nat) -> nat
    decreases count,
{
    if count == 0 {
        0
    } else {
        count + triangle((count - 1) as nat)
    }
}

proof fn triangle_is(count: nat)
    ensures
        2 * triangle(count) == count * (count + 1),
    decreases count,
{
    if count > 0 {
        triangle_is((count - 1) as nat);
        assert(2 * count + (count - 1) * count == count * (count + 1)) by (nonlinear_arith);
    }
}

proof fn triangle_grows(small: nat, count: nat)
    requires
        small <= count,
    ensures
        triangle(small) <= triangle(count),
        small <= triangle(small),
        count > 0 ==> triangle(count) >= 1,
    decreases count,
{
    if small < count {
        triangle_grows(small, (count - 1) as nat);
    } else if count > 0 {
        triangle_grows((count - 1) as nat, (count - 1) as nat);
    }
}

#[derive(Clone, Copy)]
enum TransformError {
    OutsideDomain,
    NoInverse,
    InvalidCoord,
}

struct RealCoefficients {
    fwd_u: Vec<f64>,
    fwd_v: Vec<f64>,
    inv_u: Vec<f64>,
    inv_v: Vec<f64>,
}

struct ComplexCoefficients {
    fwd_c: Vec<f64>,
    inv_c: Vec<f64>,
}

struct Polynomials {
    order: u32,
    range: f64,
    inverse_tolerance: f64,
    uneg: bool,
    vneg: bool,
    fwd_origin: (f64, f64),
    inv_origin: (f64, f64),
    real: Option<RealCoefficients>,
    complex: Option<ComplexCoefficients>,
    has_inv: bool,
}

// verus-mirror:start horner_index
// prod: fn index(value: u32) -> usize {
// verus-begin
fn index(value: u32) -> (at: usize)
    ensures
        at == value,
{
// verus-end
    usize::try_from(value).unwrap_or(usize::MAX)
}
// verus-mirror:end horner_index

// verus-mirror:start horner_real_count
// prod: fn real_count(order: u32) -> usize {
// verus-begin
fn real_count(order: u32) -> (count: usize)
    requires
        order <= 10_000,
    ensures
        count == triangle(order as nat + 1),
{
// verus-end
    let n = index(order);
    // verus-begin
    proof {
        triangle_is(n as nat + 1);
        assert((n + 1) * (n + 2) <= 10_001 * 10_002) by (nonlinear_arith)
            requires
                0 <= n <= 10_000,
        ;
    }
    // verus-end
    (n + 1) * (n + 2) / 2
}
// verus-mirror:end horner_real_count

// verus-mirror:start horner_complex_count
// prod: fn complex_count(order: u32) -> usize {
// verus-begin
fn complex_count(order: u32) -> (count: usize)
    requires
        order <= 10_000,
    ensures
        count == 2 * order + 2,
{
// verus-end
    2 * index(order) + 2
}
// verus-mirror:end horner_complex_count

// verus-mirror:start horner_double_real_eval
fn double_real_eval(
    order: u32,
    cx: &[f64],
    cy: &[f64],
    e: f64,
    n: f64,
    order_offset: u32,
// prod: ) -> (f64, f64) {
// verus-begin
) -> (sums: (f64, f64))
    requires
        order <= 10_000,
        cx@.len() == triangle(order as nat + 1),
        cy@.len() == triangle(order as nat + 1),
{
    proof {
        triangle_grows(1, order as nat + 1);
        assert(triangle(1) == 1) by {
            reveal_with_fuel(triangle, 2);
        }
    }
// verus-end
    let sz = real_count(order);
    let mut ix = sz;
    let mut iy = sz;
    iy -= 1;
    let mut big_n = cy[iy];
    ix -= 1;
    let mut big_e = cx[ix];
    let mut r = order;
    while r > order_offset
        // verus-begin
        invariant
            order <= 10_000,
            cx@.len() == triangle(order as nat + 1),
            cy@.len() == triangle(order as nat + 1),
            r <= order,
            ix == iy,
            ix + triangle((order - r + 1) as nat) == triangle(order as nat + 1),
        decreases r,
        // verus-end
    {
        // verus-begin
        proof {
            triangle_grows((order - r + 2) as nat, order as nat + 1);
        }
        let ghost row = ix;
        // verus-end
        iy -= 1;
        let mut u = cy[iy];
        ix -= 1;
        let mut v = cx[ix];
        // prod: for _c in (r..=order).rev() {
        // verus-begin
        for _c in it: r..order + 1
            invariant
                r <= order <= 10_000,
                cx@.len() == triangle(order as nat + 1),
                cy@.len() == triangle(order as nat + 1),
                ix == iy,
                ix + 1 + it.index() == row,
                row <= cx@.len(),
                order - r + 2 <= row,
                0 <= it.index() <= order + 1 - r,
        {
        // verus-end
            iy -= 1;
            u = n * u + cy[iy];
            ix -= 1;
            v = e * v + cx[ix];
        }
        big_n = e * big_n + u;
        big_e = n * big_e + v;
        r -= 1;
    }
    // verus-begin
    assert(order_offset == 0 ==> ix == 0) by {
        assert(order_offset == 0 ==> r == 0);
    }
    // verus-end
    (big_e, big_n)
}
// verus-mirror:end horner_double_real_eval

// verus-mirror:start horner_single_real_eval
// prod: fn single_real_eval(order: u32, cx: &[f64], x: f64, order_offset: u32) -> f64 {
// verus-begin
fn single_real_eval(order: u32, cx: &[f64], x: f64, order_offset: u32) -> (sum: f64)
    requires
        order <= 10_000,
        cx@.len() == triangle(order as nat + 1),
{
    proof {
        triangle_is(order as nat + 1);
        assert((order + 1) * (order + 2) >= 2 * (order + 1)) by (nonlinear_arith);
    }
// verus-end
    let sz = index(order) + 1;
    let mut ix = sz;
    ix -= 1;
    let mut u = cx[ix];
    let mut r = order;
    while r > order_offset
        // verus-begin
        invariant
            order <= 10_000,
            cx@.len() >= order + 1,
            r <= order,
            ix == r,
        decreases r,
        // verus-end
    {
        ix -= 1;
        u = x * u + cx[ix];
        r -= 1;
    }
    u
}
// verus-mirror:end horner_single_real_eval

// verus-mirror:start horner_complex_eval
// prod: fn complex_eval(order: u32, c: &[f64], e: f64, n: f64, order_offset: u32) -> (f64, f64) {
// verus-begin
fn complex_eval(order: u32, c: &[f64], e: f64, n: f64, order_offset: u32) -> (sum: (f64, f64))
    requires
        order <= 10_000,
        order_offset <= 1,
        c@.len() == 2 * order + 2,
{
// verus-end
    let sz = complex_count(order);
    let beg = index(order_offset) * 2;
    let mut idx = sz;
    idx -= 1;
    let mut big_e = c[idx];
    idx -= 1;
    let mut big_n = c[idx];
    while idx > beg
        // verus-begin
        invariant
            c@.len() == 2 * order + 2,
            idx <= 2 * order,
            idx % 2 == 0,
            beg == 2 * order_offset,
            order_offset <= 1,
        decreases idx,
        // verus-end
    {
        idx -= 1;
        let w = n * big_e + e * big_n + c[idx];
        idx -= 1;
        big_n = n * big_n - e * big_e + c[idx];
        big_e = w;
    }
    (big_e, big_n)
}
// verus-mirror:end horner_complex_eval

// verus-mirror:start horner_cdiv
fn cdiv(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    let d = b.0 * b.0 + b.1 * b.1;
    ((a.0 * b.0 + a.1 * b.1) / d, (a.1 * b.0 - a.0 * b.1) / d)
}
// verus-mirror:end horner_cdiv

impl Polynomials {
    spec fn whole(self) -> bool {
        &&& self.order <= 10_000
        &&& self.real matches Some(r) ==> {
            let count = triangle(self.order as nat + 1);
            r.fwd_u@.len() == count && r.fwd_v@.len() == count && r.inv_u@.len() == count && r.inv_v@.len() == count
        }
        &&& self.complex matches Some(c) ==> {
            let count = 2 * self.order + 2;
            c.fwd_c@.len() == count && c.inv_c@.len() == count
        }
    }

    // verus-mirror:start horner_in_range
    fn in_range(&self, n: f64, e: f64) -> Result<(), TransformError> {
        if n.abs() > self.range || e.abs() > self.range {
            Err(TransformError::OutsideDomain)
        } else {
            Ok(())
        }
    }
    // verus-mirror:end horner_in_range

    // verus-mirror:start horner_direct
    // prod: fn direct(&self, forward: bool, u: f64, v: f64) -> Result<(f64, f64), TransformError> {
    // verus-begin
    fn direct(&self, forward: bool, u: f64, v: f64) -> Result<(f64, f64), TransformError>
        requires
            self.whole(),
    {
    // verus-end
        let origin = if forward {
            self.fwd_origin
        } else {
            self.inv_origin
        };
        let mut e = u - origin.0;
        let mut n = v - origin.1;
        if let Some(c) = &self.complex {
            if self.uneg {
                // prod: e = -e;
                e = minus(e); // verus
            }
            if self.vneg {
                // prod: n = -n;
                n = minus(n); // verus
            }
            self.in_range(n, e)?;
            let coefs = if forward { &c.fwd_c } else { &c.inv_c };
            return Ok(complex_eval(self.order, coefs, e, n, 0));
        }
        self.in_range(n, e)?;
        let Some(r) = &self.real else {
            return Err(TransformError::NoInverse);
        };
        let (cx, cy) = if forward {
            (&r.fwd_u, &r.fwd_v)
        } else {
            (&r.inv_u, &r.inv_v)
        };
        Ok(double_real_eval(self.order, cx, cy, e, n, 0))
    }
    // verus-mirror:end horner_direct

    // verus-mirror:start horner_iterative_real
    // prod: fn iterative_real(&self, u: f64, v: f64) -> Result<(f64, f64), TransformError> {
    // verus-begin
    fn iterative_real(&self, u: f64, v: f64) -> Result<(f64, f64), TransformError>
        requires
            self.whole(),
    {
    // verus-end
        self.in_range(v, u)?;
        let r = self.real.as_ref().ok_or(TransformError::NoInverse)?;
        let order = self.order;
        proof { triangle_grows(1, order as nat + 1); } // verus
        let tol = self.inverse_tolerance;
        let de = u - r.fwd_u[0];
        let dn = v - r.fwd_v[0];
        let (mut x0, mut y0) = (0.0_f64, 0.0_f64);
        let mut loops = 32;
        let mut converged = false;
        while loops > 0 && !converged
            // verus-begin
            invariant
                self.whole(),
                0 <= loops <= 32,
                self.real == Some(*r),
                order == self.order,
            decreases loops,
            // verus-end
        {
            loops -= 1;
            let (mb, mc) = double_real_eval(order, &r.fwd_u, &r.fwd_v, x0, y0, 1);
            let ma = single_real_eval(order, &r.fwd_u, x0, 1);
            let md = single_real_eval(order, &r.fwd_v, y0, 1);
            let idet = 1.0 / (ma * md - mb * mc);
            let x = idet * (md * de - mb * dn);
            let y = idet * (ma * dn - mc * de);
            converged = (x - x0).abs() < tol && (y - y0).abs() < tol;
            x0 = x;
            y0 = y;
        }
        if !converged {
            return Err(TransformError::InvalidCoord);
        }
        Ok((x0 + self.fwd_origin.0, y0 + self.fwd_origin.1))
    }
    // verus-mirror:end horner_iterative_real

    // verus-mirror:start horner_iterative_complex
    // prod: fn iterative_complex(&self, u: f64, v: f64) -> Result<(f64, f64), TransformError> {
    // verus-begin
    fn iterative_complex(&self, u: f64, v: f64) -> Result<(f64, f64), TransformError>
        requires
            self.whole(),
    {
    // verus-end
        self.in_range(v, u)?;
        let c = self.complex.as_ref().ok_or(TransformError::NoInverse)?;
        let tol = self.inverse_tolerance;
        // Real part is northing, imaginary part easting.
        let dz = (v - c.fwd_c[0], u - c.fwd_c[1]);
        let mut w0 = (0.0_f64, 0.0_f64);
        let mut loops = 32;
        let mut converged = false;
        while loops > 0 && !converged
            // verus-begin
            invariant
                self.whole(),
                0 <= loops <= 32,
                self.complex == Some(*c),
            decreases loops,
            // verus-end
        {
            loops -= 1;
            // The argument is (imag w0, real w0), as in the C++ code.
            let (det_e, det_n) = complex_eval(self.order, &c.fwd_c, w0.1, w0.0, 1);
            let w1 = cdiv(dz, (det_n, det_e));
            converged = (w1.0 - w0.0).abs() < tol && (w1.1 - w0.1).abs() < tol;
            w0 = w1;
        }
        if !converged {
            return Err(TransformError::InvalidCoord);
        }
        let mut big_e = w0.1;
        let mut big_n = w0.0;
        if self.uneg {
            // prod: big_e = -big_e;
            big_e = minus(big_e); // verus
        }
        if self.vneg {
            // prod: big_n = -big_n;
            big_n = minus(big_n); // verus
        }
        Ok((big_e + self.fwd_origin.0, big_n + self.fwd_origin.1))
    }
    // verus-mirror:end horner_iterative_complex
}

} // verus!

fn main() {}
