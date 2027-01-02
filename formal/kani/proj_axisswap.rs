use super::*;

fn same(left: f64, right: f64) -> bool {
    left == right || left.is_nan() && right.is_nan()
}

fn swap_as_built(count: usize) -> AxisSwap {
    let mut axis: [usize; 4] = [4, 5, 6, 7];
    let mut sign = [1.0; 4];
    for slot in 0..count {
        axis[slot] = kani::any_where(|index: &usize| *index < count);
        sign[slot] = if kani::any() { 1.0 } else { -1.0 };
        for earlier in 0..slot {
            kani::assume(axis[earlier] != axis[slot]);
        }
    }
    kani::cover!(axis[0] == 1 && sign[0] < 0.0);
    AxisSwap {
        axis,
        sign,
        count,
        plain_swap: count == 2 && axis[0] == 1 && sign[0] == 1.0 && sign[1] == 1.0,
    }
}

fn assert_same_point(left: Coord, right: Coord) {
    assert!(same(left.x, right.x));
    assert!(same(left.y, right.y));
    assert!(same(left.z, right.z));
    assert!(same(left.t, right.t));
}

fn any_point() -> Coord {
    Coord {
        x: kani::any(),
        y: kani::any(),
        z: kani::any(),
        t: kani::any(),
    }
}

fn assert_there_and_back(count: usize) {
    let step = swap_as_built(count);
    let point = any_point();
    assert_same_point(step.permute(step.permute(point, false), true), point);
}

fn assert_folded(count: usize) {
    let step = swap_as_built(count);
    let inverse = kani::any();
    let point = any_point();
    let folded = step.affine(inverse).unwrap();
    assert_same_point(folded.apply(point), step.permute(point, inverse));
}

#[kani::proof]
#[kani::unwind(5)]
fn axisswap_of_two_axes_there_and_back_is_exact() {
    assert_there_and_back(2);
}

#[kani::proof]
#[kani::unwind(5)]
fn axisswap_of_three_axes_there_and_back_is_exact() {
    assert_there_and_back(3);
}

#[kani::proof]
#[kani::unwind(5)]
fn axisswap_of_two_axes_folded_gives_the_same_point() {
    assert_folded(2);
}

#[kani::proof]
#[kani::unwind(5)]
fn axisswap_of_three_axes_folded_gives_the_same_point() {
    assert_folded(3);
}
