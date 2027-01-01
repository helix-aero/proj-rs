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

#[kani::proof]
#[kani::unwind(6)]
fn two_steps_in_one_read_the_four_axes_every_f64() {
    let four = |src: &[usize; 4]| src.iter().all(|index| *index < 4);
    let first = Affine::new(kani::any_where(four), kani::any());
    let next = Affine::new(kani::any_where(four), kani::any());
    let both = first.then(next);
    for axis in 0..4 {
        assert!(both.src[axis] == first.src[next.src[axis]]);
    }
}

#[kani::proof]
fn a_folded_step_reads_the_four_axes_whatever_its_order_every_f64() {
    let step = Affine {
        src: kani::any(),
        mul: kani::any(),
        shape: Shape::Any,
    };
    let out = step.apply(Coord {
        x: 1.0,
        y: 2.0,
        z: 3.0,
        t: 4.0,
    });
    kani::cover!(step.src[0] > 3 && out.x == 2.0);
}
