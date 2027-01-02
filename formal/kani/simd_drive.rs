use super::*;
use crate::kani_support::lanes::{NoToken, Pair};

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
