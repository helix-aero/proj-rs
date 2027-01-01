use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::simd::{Mask, SimdToken, Vector};

#[derive(Clone, Copy)]
pub(crate) struct NoToken;

impl SimdToken for NoToken {
    fn vectorize<F: pulp::NullaryFnOnce>(self, f: F) -> F::Output {
        f.call()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Pair(pub(crate) [f64; 2]);

#[derive(Clone, Copy)]
pub(crate) struct PairMask(pub(crate) [bool; 2]);

impl Mask for PairMask {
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
