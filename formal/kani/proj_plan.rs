use super::*;

fn same(left: f64, right: f64) -> bool {
    left == right || left.is_nan() && right.is_nan()
}

fn assert_same_point(left: Coord, right: Coord) {
    assert!(same(left.x, right.x));
    assert!(same(left.y, right.y));
    assert!(same(left.z, right.z));
    assert!(same(left.t, right.t));
}

#[kani::proof]
#[kani::unwind(5)]
fn a_batch_push_then_pop_gives_each_point_its_own_values() {
    let axis = kani::any_where(|axis: &usize| *axis < 4);
    let mut axes = [false; 4];
    axes[axis] = true;
    let saved: [Coord; 2] = [kani::any(), kani::any()];
    let mut points = saved;
    let failed = [
        None,
        kani::any::<bool>().then_some(TransformError::OutsideGrid),
    ];
    let mut stack = BatchStack::default();
    stack.apply(StackOp::new(axes, true), &mut points, &failed);
    let moved: [Coord; 2] = [kani::any(), kani::any()];
    points = moved;
    stack.apply(StackOp::new(axes, false), &mut points, &failed);
    for slot in 0..2 {
        let mut expected = moved[slot];
        if failed[slot].is_none() {
            set_axis(&mut expected, axis, axis_of(&saved[slot], axis));
        }
        assert_same_point(points[slot], expected);
    }
    assert!(stack.axes[axis].is_empty());
}
