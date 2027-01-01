use super::*;
use crate::kani_support::lanes::{NoToken, Pair};

#[kani::proof]
fn the_lanes_of_a_helmert_read_inside_its_matrix_every_f64() {
    let fixed = Fixed {
        matrix: kani::any(),
        factor: kani::any(),
        translation: kani::any(),
        reference: kani::any(),
    };
    let any = || Pair(kani::any());
    let _ = Forward(fixed).lanes::<Pair, 2>(NoToken, any(), any(), any());
    let _ = Inverse(fixed).lanes::<Pair, 2>(NoToken, any(), any(), any());
}
