use super::*;
use crate::kani_support::lanes::{Pair, PairMask};

fn any_lanes() -> Pair {
    Pair(kani::any())
}

#[kani::proof]
#[kani::unwind(4)]
fn a_patch_takes_the_lanes_it_is_told_and_no_other_every_f64() {
    let marks: [bool; 2] = kani::any();
    let (first, second, result) = (any_lanes(), any_lanes(), any_lanes());
    let one = patch_lanes(first, result, PairMask(marks), |value| -value);
    let two = patch2_lanes(first, second, result, PairMask(marks), |_, other| -other);
    for lane in 0..2 {
        let (of_one, of_two) = if marks[lane] {
            (-first.0[lane], -second.0[lane])
        } else {
            (result.0[lane], result.0[lane])
        };
        assert!(one.0[lane].to_bits() == of_one.to_bits());
        assert!(two.0[lane].to_bits() == of_two.to_bits());
    }
}
