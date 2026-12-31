use std::ops::{Add, Div, Mul, Neg, Sub};

use super::*;

#[derive(Clone, Copy)]
struct NoToken;

impl SimdToken for NoToken {
    fn vectorize<F: pulp::NullaryFnOnce>(self, f: F) -> F::Output {
        f.call()
    }
}

#[derive(Clone, Copy)]
struct Pair([f64; 2]);

#[derive(Clone, Copy)]
struct PairMask([bool; 2]);

impl super::super::Mask for PairMask {
    fn and(self, other: Self) -> Self {
        Self([self.0[0] && other.0[0], self.0[1] && other.0[1]])
    }
    fn or(self, other: Self) -> Self {
        Self([self.0[0] || other.0[0], self.0[1] || other.0[1]])
    }
    fn not(self) -> Self {
        Self([!self.0[0], !self.0[1]])
    }
    fn bits(self) -> u32 {
        u32::from(self.0[0]) | u32::from(self.0[1]) << 1
    }
    fn any(self) -> bool {
        self.0[0] || self.0[1]
    }
    fn all(self) -> bool {
        self.0[0] && self.0[1]
    }
}

impl Pair {
    fn each(self, other: Self, f: impl Fn(f64, f64) -> f64) -> Self {
        Self([f(self.0[0], other.0[0]), f(self.0[1], other.0[1])])
    }
    fn test(self, other: Self, f: impl Fn(f64, f64) -> bool) -> PairMask {
        PairMask([f(self.0[0], other.0[0]), f(self.0[1], other.0[1])])
    }
}

macro_rules! operators {
    ($($name:ident $method:ident $op:tt),*) => {
        $(impl $name for Pair {
            type Output = Self;
            fn $method(self, other: Self) -> Self {
                self.each(other, |a, b| a $op b)
            }
        })*
    };
}

operators!(Add add +, Sub sub -, Mul mul *, Div div /);

impl Neg for Pair {
    type Output = Self;
    fn neg(self) -> Self {
        Self([-self.0[0], -self.0[1]])
    }
}

impl Vector<2> for Pair {
    type Token = NoToken;
    type Mask = PairMask;

    fn splat(_tok: NoToken, value: f64) -> Self {
        Self([value; 2])
    }
    fn zero(_tok: NoToken) -> Self {
        Self([0.0; 2])
    }
    fn load(_tok: NoToken, lanes: &[f64; 2]) -> Self {
        Self(*lanes)
    }
    fn store(self, lanes: &mut [f64; 2]) {
        *lanes = self.0;
    }
    fn to_array(self) -> [f64; 2] {
        self.0
    }
    fn splat_like(self, value: f64) -> Self {
        Self([value; 2])
    }
    fn reload(self, lanes: &[f64; 2]) -> Self {
        Self(*lanes)
    }
    fn select(mask: PairMask, if_true: Self, if_false: Self) -> Self {
        let pick = |lane: usize| {
            if mask.0[lane] {
                if_true.0[lane]
            } else {
                if_false.0[lane]
            }
        };
        Self([pick(0), pick(1)])
    }
    fn eq(self, other: Self) -> PairMask {
        self.test(other, |a, b| a == b)
    }
    fn lt(self, other: Self) -> PairMask {
        self.test(other, |a, b| a < b)
    }
    fn le(self, other: Self) -> PairMask {
        self.test(other, |a, b| a <= b)
    }
    fn gt(self, other: Self) -> PairMask {
        self.test(other, |a, b| a > b)
    }
    fn ge(self, other: Self) -> PairMask {
        self.test(other, |a, b| a >= b)
    }
    fn abs(self) -> Self {
        self.each(self, |a, _| a.abs())
    }
    fn sqrt(self) -> Self {
        self.each(self, |a, _| a.sqrt())
    }
    fn floor(self) -> Self {
        self.each(self, |a, _| a.floor())
    }
    fn max(self, other: Self) -> Self {
        self.each(other, |a, b| if a > b { a } else { b })
    }
    fn min(self, other: Self) -> Self {
        self.each(other, |a, b| if a < b { a } else { b })
    }
    fn round(self) -> Self {
        self.each(self, |a, _| a.round_ties_even())
    }
    fn copysign(self, sign: Self) -> Self {
        self.each(sign, f64::copysign)
    }
    fn mul_add(self, a: Self, b: Self) -> Self {
        self * a + b
    }
    fn is_finite(self) -> PairMask {
        self.test(self, |a, _| a.is_finite())
    }
    fn sign_mask(self) -> PairMask {
        self.test(self, |a, _| a.is_sign_negative())
    }
    fn scale_pow2(self, _k: Self) -> Self {
        unreachable!()
    }
    fn integer_bit_mask<const SHIFT: i32>(self) -> PairMask {
        unreachable!()
    }
    fn split_exponent(self) -> (Self, Self) {
        unreachable!()
    }
}

struct Marked;

fn same(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits()
}

impl Lanes for Marked {
    fn point(&self, a: f64, b: f64) -> (f64, f64) {
        (b, -a)
    }
    fn lanes<V: Vector<N>, const N: usize>(&self, tok: V::Token, a: V, b: V) -> Option<(V, V)> {
        a.gt(V::zero(tok)).any().then(|| (b, -a))
    }
}

impl Lanes3 for Marked {
    fn point(&self, a: f64, b: f64, c: f64) -> (f64, f64, f64) {
        (b, c, -a)
    }
    fn lanes<V: Vector<N>, const N: usize>(
        &self,
        tok: V::Token,
        a: V,
        b: V,
        c: V,
    ) -> Option<(V, V, V)> {
        a.gt(V::zero(tok)).any().then(|| (b, c, -a))
    }
}

use super::super::Mask as _;

#[kani::proof]
#[kani::unwind(7)]
fn each_point_is_written_once_at_its_own_place_for_any_length() {
    let (a, b): ([f64; 5], [f64; 5]) = (kani::any(), kani::any());
    let (mut x, mut y) = ([0.0; 5], [0.0; 5]);
    let len: usize = kani::any();
    kani::assume(len <= 5);
    run_simd::<Pair, _, 2>(
        NoToken,
        &Marked,
        &a[..len],
        &b[..len],
        &mut x[..len],
        &mut y[..len],
    );
    let slot: usize = kani::any();
    kani::assume(slot < 5);
    if slot < len {
        assert!(same(x[slot], b[slot]) && same(y[slot], -a[slot]));
    } else {
        assert!(same(x[slot], 0.0) && same(y[slot], 0.0));
    }
    kani::cover!(len == 5 && slot == 4);
    kani::cover!(slot == 3 && len == 5 && a[2].is_nan() && a[3].is_nan());
}

#[kani::proof]
#[kani::unwind(7)]
fn each_point_of_three_is_written_once_at_its_own_place_for_any_length() {
    let (a, b, c): ([f64; 5], [f64; 5], [f64; 5]) = (kani::any(), kani::any(), kani::any());
    let (mut x, mut y, mut z) = ([0.0; 5], [0.0; 5], [0.0; 5]);
    let len: usize = kani::any();
    kani::assume(len <= 5);
    run3_simd::<Pair, _, 2>(
        NoToken,
        &Marked,
        [&a[..len], &b[..len], &c[..len]],
        [&mut x[..len], &mut y[..len], &mut z[..len]],
    );
    let slot: usize = kani::any();
    kani::assume(slot < 5);
    if slot < len {
        assert!(same(x[slot], b[slot]) && same(y[slot], c[slot]) && same(z[slot], -a[slot]));
    } else {
        assert!(same(x[slot], 0.0) && same(y[slot], 0.0) && same(z[slot], 0.0));
    }
    kani::cover!(len == 5 && slot == 4);
}
