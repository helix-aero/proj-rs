use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

spec fn axis(coord: Coord, index: int) -> f64 {
    if index == 0 {
        coord.x
    } else if index == 1 {
        coord.y
    } else if index == 2 {
        coord.z
    } else {
        coord.t
    }
}

#[derive(Clone, Copy)]
enum TransformError {
    OutsideGrid,
}

#[derive(Clone, Copy)]
struct StackOp {
    axes: [bool; 4],
    push: bool,
}

struct Affine {
    scale: u8,
}

impl Affine {
    uninterp spec fn scales(self, before: Coord, after: Coord) -> bool;

    #[verifier::external_body]
    fn apply(&self, coord: Coord) -> (out: Coord)
        ensures
            self.scales(coord, out),
    {
        unimplemented!()
    }
}

struct Step {
    kind: u8,
}

impl Step {
    uninterp spec fn goes(self, inverse: bool, before: Coord, after: Coord) -> bool;

    uninterp spec fn op(self, inverse: bool) -> Option<StackOp>;

    uninterp spec fn reads_stack(self) -> bool;

    #[verifier::external_body]
    fn stack_op(&self, inverse: bool) -> (op: Option<StackOp>)
        ensures
            op == self.op(inverse),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn needs_pipeline_stack(&self) -> (needs: bool)
        ensures
            needs == self.reads_stack(),
            !needs ==> forall|inverse: bool| (#[trigger] self.op(inverse)) matches Some(op) ==>
                forall|a: int| 0 <= a < 4 ==> !(#[trigger] op.axes@[a]),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && (#[trigger] final(failed)@[i]) is None ==>
                old(failed)@[i] is None && self.goes(false, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && (#[trigger] final(failed)@[i]) is None ==>
                old(failed)@[i] is None && self.goes(true, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }
}

enum Exec {
    Forward(Step),
    Inverse(Step),
    Affine(Affine),
}

spec fn stack_op(exec: Exec) -> Option<StackOp> {
    match exec {
        Exec::Forward(step) => step.op(false),
        Exec::Inverse(step) => step.op(true),
        Exec::Affine(_) => None,
    }
}

spec fn readable(exec: Exec) -> bool {
    match exec {
        Exec::Forward(step) => step.reads_stack() ==> step.op(false) is Some,
        Exec::Inverse(step) => step.reads_stack() ==> step.op(true) is Some,
        Exec::Affine(_) => true,
    }
}

spec fn change(exec: Exec, a: int) -> int {
    match stack_op(exec) {
        Some(op) => if !op.axes@[a] {
            0
        } else if op.push {
            1
        } else {
            -1
        },
        None => 0,
    }
}

spec fn height(plan: Seq<Exec>, n: int, a: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        height(plan, n - 1, a) + change(plan[n - 1], a)
    }
}

spec fn balances(plan: Seq<Exec>) -> bool {
    &&& forall|n: int| 0 <= n < plan.len() ==> #[trigger] readable(plan[n])
    &&& forall|n: int, a: int| 0 <= n <= plan.len() && 0 <= a < 4 ==> #[trigger] height(plan, n, a) >= 0
    &&& forall|a: int| 0 <= a < 4 ==> #[trigger] height(plan, plan.len() as int, a) == 0
}

spec fn popped(op: StackOp, a: int, coord: Coord, stack: Seq<Seq<f64>>) -> f64 {
    if op.axes@[a] && !op.push && stack[a].len() > 0 {
        stack[a].last()
    } else {
        axis(coord, a)
    }
}

spec fn stacked(op: StackOp, a: int, coord: Coord, stack: Seq<Seq<f64>>) -> Seq<f64> {
    if !op.axes@[a] {
        stack[a]
    } else if op.push {
        stack[a].push(axis(coord, a))
    } else if stack[a].len() > 0 {
        stack[a].drop_last()
    } else {
        stack[a]
    }
}

spec fn moves(exec: Exec, before: Coord, stack: Seq<Seq<f64>>, after: Coord, next: Seq<Seq<f64>>) -> bool {
    match stack_op(exec) {
        Some(op) => {
            &&& next.len() == 4
            &&& forall|a: int| 0 <= a < 4 ==> #[trigger] axis(after, a) == popped(op, a, before, stack)
            &&& forall|a: int| 0 <= a < 4 ==> #[trigger] next[a] == stacked(op, a, before, stack)
        },
        None => next == stack && match exec {
            Exec::Forward(step) => step.goes(false, before, after),
            Exec::Inverse(step) => step.goes(true, before, after),
            Exec::Affine(affine) => affine.scales(before, after),
        },
    }
}

spec fn reaches(plan: Seq<Exec>, n: int, start: Coord, now: Coord, stack: Seq<Seq<f64>>) -> bool
    decreases n,
{
    if n <= 0 {
        now == start && stack == Seq::new(4, |a: int| Seq::<f64>::empty())
    } else {
        exists|was: Coord, below: Seq<Seq<f64>>|
            reaches(plan, n - 1, start, was, below) && #[trigger] moves(plan[n - 1], was, below, now, stack)
    }
}

proof fn one_more(
    plan: Seq<Exec>,
    n: int,
    start: Coord,
    was: Coord,
    below: Seq<Seq<f64>>,
    now: Coord,
    stack: Seq<Seq<f64>>,
)
    requires
        0 <= n,
        reaches(plan, n, start, was, below),
        moves(plan[n], was, below, now, stack),
    ensures
        reaches(plan, n + 1, start, now, stack),
{
    assert(plan[n + 1 - 1] == plan[n]);
}

spec fn alone(plan: Seq<Exec>, before: Coord, after: Coord) -> bool {
    exists|stack: Seq<Seq<f64>>| #[trigger] reaches(plan, plan.len() as int, before, after, stack)
}

proof fn a_balanced_plan_leaves_nothing(plan: Seq<Exec>, n: int, before: Coord, now: Coord, stack: Seq<Seq<f64>>)
    requires
        balances(plan),
        0 <= n <= plan.len(),
        reaches(plan, n, before, now, stack),
    ensures
        stack.len() == 4,
        forall|a: int| 0 <= a < 4 ==> (#[trigger] stack[a]).len() == height(plan, n, a),
        n == plan.len() ==> forall|a: int| 0 <= a < 4 ==> (#[trigger] stack[a]).len() == 0,
    decreases n,
{
    if n > 0 {
        let (was, below) = choose|was: Coord, below: Seq<Seq<f64>>|
            reaches(plan, n - 1, before, was, below) && #[trigger] moves(plan[n - 1], was, below, now, stack);
        a_balanced_plan_leaves_nothing(plan, n - 1, before, was, below);
        assert forall|a: int| 0 <= a < 4 implies (#[trigger] stack[a]).len() == height(plan, n, a) by {
            assert(below[a].len() == height(plan, n - 1, a));
            assert(height(plan, n, a) == height(plan, n - 1, a) + change(plan[n - 1], a));
            assert(height(plan, n, a) >= 0);
        }
    }
}

struct BatchStack {
    axes: [Vec<f64>; 4],
}

spec fn left(op: StackOp, a: int, saved: Seq<f64>, coords: Seq<Coord>) -> Seq<f64> {
    if !op.axes@[a] {
        saved
    } else if op.push {
        saved + Seq::new(coords.len(), |i: int| axis(coords[i], a))
    } else if saved.len() >= coords.len() {
        saved.take(saved.len() - coords.len())
    } else {
        saved
    }
}

spec fn taken(op: StackOp, a: int, saved: Seq<f64>, coords: Seq<Coord>, i: int) -> f64 {
    if op.axes@[a] && !op.push && saved.len() >= coords.len() {
        saved[saved.len() - coords.len() + i]
    } else {
        axis(coords[i], a)
    }
}

spec fn after(op: StackOp, a: int, height: int) -> int {
    if !op.axes@[a] {
        height
    } else if op.push {
        height + 1
    } else if height > 0 {
        height - 1
    } else {
        height
    }
}

spec fn in_layers(axes: Seq<Vec<f64>>, heights: Seq<int>, count: int) -> bool {
    &&& heights.len() == 4
    &&& axes.len() == 4
    &&& forall|a: int| 0 <= a < 4 ==> #[trigger] heights[a] >= 0 && axes[a]@.len() == heights[a] * count
}

spec fn own(axes: Seq<Vec<f64>>, heights: Seq<int>, count: int, i: int) -> Seq<Seq<f64>> {
    Seq::new(4, |a: int| Seq::new(heights[a] as nat, |k: int| axes[a]@[k * count + i]))
}

proof fn layers_after(
    op: StackOp,
    axes: Seq<Vec<f64>>,
    axes_next: Seq<Vec<f64>>,
    heights: Seq<int>,
    next: Seq<int>,
    coords: Seq<Coord>,
)
    requires
        in_layers(axes, heights, coords.len() as int),
        axes_next.len() == 4,
        next == Seq::new(4, |a: int| after(op, a, heights[a])),
        forall|a: int| 0 <= a < 4 ==> (#[trigger] axes_next[a])@ == left(op, a, axes[a]@, coords),
    ensures
        in_layers(axes_next, next, coords.len() as int),
{
    let count = coords.len() as int;
    assert forall|a: int| 0 <= a < 4 implies #[trigger] next[a] >= 0 && axes_next[a]@.len() == next[a] * count by {
        let h = heights[a];
        assert(h >= 0 && axes[a]@.len() == h * count);
        assert((h + 1) * count == h * count + count) by (nonlinear_arith);
        assert((h - 1) * count == h * count - count) by (nonlinear_arith);
        assert(h >= 1 ==> h * count >= count) by (nonlinear_arith)
            requires
                count >= 0,
        ;
        assert(axes_next[a]@ == left(op, a, axes[a]@, coords));
        assert(h == 0 ==> h * count == 0);
    }
}

proof fn point_after(
    op: StackOp,
    axes: Seq<Vec<f64>>,
    axes_next: Seq<Vec<f64>>,
    heights: Seq<int>,
    next: Seq<int>,
    coords: Seq<Coord>,
    coords_next: Seq<Coord>,
    i: int,
)
    requires
        in_layers(axes, heights, coords.len() as int),
        in_layers(axes_next, next, coords.len() as int),
        0 <= i < coords.len(),
        coords_next.len() == coords.len(),
        next == Seq::new(4, |a: int| after(op, a, heights[a])),
        forall|a: int| 0 <= a < 4 ==> (#[trigger] axes_next[a])@ == left(op, a, axes[a]@, coords),
        forall|a: int| 0 <= a < 4 ==> #[trigger] axis(coords_next[i], a) == taken(op, a, axes[a]@, coords, i),
    ensures
        ({
            let count = coords.len() as int;
            let stack = own(axes, heights, count, i);
            &&& forall|a: int| 0 <= a < 4 ==> #[trigger] axis(coords_next[i], a) == popped(op, a, coords[i], stack)
            &&& forall|a: int| 0 <= a < 4 ==>
                #[trigger] own(axes_next, next, count, i)[a] == stacked(op, a, coords[i], stack)
        }),
{
    let count = coords.len() as int;
    let stack = own(axes, heights, count, i);
    assert forall|a: int| 0 <= a < 4 implies #[trigger] axis(coords_next[i], a) == popped(op, a, coords[i], stack)
        && own(axes_next, next, count, i)[a] == stacked(op, a, coords[i], stack) by {
        let h = heights[a];
        assert(h >= 0 && axes[a]@.len() == h * count);
        assert((h - 1) * count == h * count - count) by (nonlinear_arith);
        assert(h >= 1 ==> h * count >= count) by (nonlinear_arith)
            requires
                count >= 0,
        ;
        assert(h == 0 ==> h * count == 0);
        assert(next[a] == after(op, a, h));
        assert(axes_next[a]@ == left(op, a, axes[a]@, coords));
        assert forall|k: int| 0 <= k < h implies 0 <= #[trigger] (k * count) + i < h * count
            && (k < h - 1 ==> k * count + i < (h - 1) * count) by {
            assert(0 <= k * count && k * count + count <= h * count) by (nonlinear_arith)
                requires
                    0 <= k < h,
                    count >= 0,
            ;
            assert(k < h - 1 ==> k * count + count <= (h - 1) * count) by (nonlinear_arith)
                requires
                    0 <= k < h,
                    count >= 0,
            ;
        }
        assert(own(axes_next, next, count, i)[a] =~= stacked(op, a, coords[i], stack));
    }
    assert forall|a: int| 0 <= a < 4 implies
        #[trigger] own(axes_next, next, count, i)[a] == stacked(op, a, coords[i], stack) by {
        assert(axis(coords_next[i], a) == popped(op, a, coords[i], stack));
    }
}

fn op_of(step: Option<&Step>, inverse: bool) -> (op: Option<StackOp>)
    ensures
        op == (match step {
            Some(step) => step.op(inverse),
            None => None,
        }),
{
    match step {
        Some(step) => step.stack_op(inverse),
        None => None,
    }
}

fn all_zero(depth: &[i64; 4]) -> (zero: bool)
    ensures
        zero <==> forall|a: int| 0 <= a < 4 ==> #[trigger] depth@[a] == 0,
{
    let zero = depth[0] == 0 && depth[1] == 0 && depth[2] == 0 && depth[3] == 0;
    assert(zero ==> forall|a: int| 0 <= a < 4 ==> #[trigger] depth@[a] == 0);
    zero
}

fn empty_stack() -> (stack: BatchStack)
    ensures
        forall|a: int| 0 <= a < 4 ==> (#[trigger] stack.axes@[a])@.len() == 0,
{
    BatchStack { axes: [Vec::new(), Vec::new(), Vec::new(), Vec::new()] }
}

fn save(saved: &mut Vec<f64>, coords: &[Coord], index: usize)
    requires
        index < 4,
    ensures
        final(saved)@ =~= old(saved)@ + Seq::new(coords@.len(), |i: int| axis(coords@[i], index as int)),
{
    let ghost start = saved@;
    for slot in 0..coords.len()
        invariant
            index < 4,
            saved@ =~= start + Seq::new(slot as nat, |i: int| axis(coords@[i], index as int)),
    {
        saved.push(axis_of(&coords[slot], index));
    }
}

impl BatchStack {
    // verus-mirror:start plan_stack_apply
    // prod: fn apply(&mut self, op: StackOp, coords: &mut [Coord], failed: &[Option<TransformError>]) {
    // verus-begin
    fn apply(&mut self, op: StackOp, coords: &mut [Coord], failed: &[Option<TransformError>])
        requires
            old(coords)@.len() == failed@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            forall|a: int| 0 <= a < 4 ==> (#[trigger] final(self).axes@[a])@ == left(op, a, old(self).axes@[a]@, old(coords)@),
            forall|i: int, a: int| 0 <= i < old(coords)@.len() && 0 <= a < 4 ==>
                #[trigger] axis(final(coords)@[i], a) == (if failed@[i] is None {
                    taken(op, a, old(self).axes@[a]@, old(coords)@, i)
                } else {
                    axis(old(coords)@[i], a)
                }),
    {
        let ghost stack = self.axes@; // verus
        let ghost all = coords@; // verus
    // verus-end
        let count = coords.len();
        // prod: for (index, saved) in self.axes.iter_mut().enumerate() {
        // verus-begin
        for index in 0..4usize
            invariant
                count == all.len(),
                coords@.len() == count,
                failed@.len() == count,
                forall|a: int| 0 <= a < 4 ==>
                    (#[trigger] self.axes@[a])@ == (if a < index { left(op, a, stack[a]@, all) } else { stack[a]@ }),
                forall|i: int, a: int| 0 <= i < count && 0 <= a < 4 ==>
                    #[trigger] axis(coords@[i], a) == (if failed@[i] is None && a < index {
                        taken(op, a, stack[a]@, all, i)
                    } else {
                        axis(all[i], a)
                    }),
        {
            assert(self.axes@[index as int]@ == stack[index as int]@);
        // verus-end
            if !op.axes[index] {
                continue;
            }
            let saved = &mut self.axes[index]; // verus
            if op.push {
                // prod: saved.extend(coords.iter().map(|coord| axis_of(coord, index)));
                // verus-begin
                save(saved, coords, index);
                assert(saved@ =~= left(op, index as int, stack[index as int]@, all));
                // verus-end
            } else if saved.len() >= count {
                let from = saved.len() - count;
                // prod: for ((coord, failed), value) in
                // prod: coords.iter_mut().zip(failed).zip(saved.drain(from..))
                // prod: {
                // verus-begin
                let ghost before = coords@;
                let values = saved.split_off(from);
                assert(saved@ =~= left(op, index as int, stack[index as int]@, all));
                for slot in 0..count
                    invariant
                        index < 4,
                        coords@.len() == count,
                        failed@.len() == count,
                        before.len() == count,
                        values@.len() == count,
                        forall|i: int| 0 <= i < count ==> #[trigger] coords@[i] == before[i] || i < slot,
                        forall|i: int, a: int| 0 <= i < slot && 0 <= a < 4 ==>
                            #[trigger] axis(coords@[i], a) == (if failed@[i] is None && a == index {
                                values@[i]
                            } else {
                                axis(before[i], a)
                            }),
                {
                    let value = values[slot];
                    let failed = &failed[slot];
                    let coord = &mut coords[slot];
                // verus-end
                    if failed.is_none() {
                        set_axis(coord, index, value);
                    }
                }
            }
        }
    }
    // verus-mirror:end plan_stack_apply
}

// verus-mirror:start plan_axis_of
// prod: fn axis_of(coord: &Coord, index: usize) -> f64 {
// verus-begin
fn axis_of(coord: &Coord, index: usize) -> (value: f64)
    requires
        index < 4,
    ensures
        value == axis(*coord, index as int),
{
// verus-end
    match index {
        0 => coord.x,
        1 => coord.y,
        2 => coord.z,
        _ => coord.t,
    }
}
// verus-mirror:end plan_axis_of

// verus-mirror:start plan_set_axis
// prod: fn set_axis(coord: &mut Coord, index: usize, value: f64) {
// verus-begin
fn set_axis(coord: &mut Coord, index: usize, value: f64)
    requires
        index < 4,
    ensures
        forall|a: int| 0 <= a < 4 ==> #[trigger] axis(*final(coord), a) == (if a == index { value } else { axis(*old(coord), a) }),
{
// verus-end
    match index {
        0 => coord.x = value,
        1 => coord.y = value,
        2 => coord.z = value,
        _ => coord.t = value,
    }
}
// verus-mirror:end plan_set_axis

// verus-mirror:start plan_stack_balanced
// prod: pub(super) fn stack_balanced(plan: &[Exec]) -> bool {
// verus-begin
#[verifier::loop_isolation(false)]
fn stack_balanced(plan: &[Exec]) -> (balanced: bool)
    requires
        plan@.len() <= i64::MAX,
    ensures
        balanced <==> balances(plan@),
{
// verus-end
    let mut depth = [0_i64; 4];
    // prod: for exec in plan {
    // verus-begin
    for exec in it: plan.iter()
        invariant
            it.seq() == plan@.as_ref(),
            forall|a: int| 0 <= a < 4 ==> #[trigger] depth@[a] == height(plan@, it.index(), a),
            forall|a: int| 0 <= a < 4 ==> -it.index() <= #[trigger] depth@[a] <= it.index(),
            forall|n: int, a: int| 0 <= n <= it.index() && 0 <= a < 4 ==> #[trigger] height(plan@, n, a) >= 0,
            forall|n: int| 0 <= n < it.index() ==> #[trigger] readable(plan@[n]),
    {
        let ghost at = it.index();
        assert(*exec == plan@[at]);
        assert forall|a: int| 0 <= a < 4 implies
            #[trigger] height(plan@, at + 1, a) == height(plan@, at, a) + change(plan@[at], a) by {}
        let ghost was = depth@;
    // verus-end
        let (step, inverse) = match exec {
            Exec::Forward(step) => (step, false),
            Exec::Inverse(step) => (step, true),
            Exec::Affine(_) => continue,
        };
        if !step.needs_pipeline_stack() {
            continue;
        }
        let Some(op) = step.stack_op(inverse) else {
            assert(!readable(plan@[at])); // verus
            return false;
        };
        // prod: for (axis, selected) in op.axes.iter().enumerate() {
        // verus-begin
        for axis in 0..4usize
            invariant
                forall|a: int| 0 <= a < 4 ==> #[trigger] depth@[a] == was[a] + (if a < axis { change(plan@[at], a) } else { 0 }),
                forall|a: int| 0 <= a < axis ==> #[trigger] depth@[a] >= 0,
        {
            let selected = &op.axes[axis];
            assert(depth@[axis as int] == was[axis as int]);
        // verus-end
            if *selected {
                depth[axis] += if op.push { 1 } else { -1 };
                assert(height(plan@, at + 1, axis as int) == depth@[axis as int]); // verus
                if depth[axis] < 0 {
                    return false;
                }
            }
        }
        // verus-begin
        proof {
            assert forall|a: int| 0 <= a < 4 implies
                #[trigger] height(plan@, at + 1, a) == depth@[a] && depth@[a] >= 0 by {
                assert(depth@[a] == was[a] + change(plan@[at], a));
            }
        }
        // verus-end
    }
    // prod: depth == [0; 4]
    // verus-begin
    proof {
        assert forall|a: int| 0 <= a < 4 implies #[trigger] height(plan@, plan@.len() as int, a) == depth@[a] by {
            assert(depth@[a] == depth@[a]);
        }
    }
    all_zero(&depth)
    // verus-end
}
// verus-mirror:end plan_stack_balanced

// verus-mirror:start plan_run_batch
// prod: pub(super) fn run_batch(
// verus-begin
#[verifier::rlimit(60)]
fn run_batch(
// verus-end
    plan: &[Exec],
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
// prod: ) {
// verus-begin
)
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() && (#[trigger] final(failed)@[i]) is None ==>
            old(failed)@[i] is None && alone(plan@, old(coords)@[i], final(coords)@[i]),
{
    let ghost all = coords@;
    let ghost count = coords@.len() as int;
    let ghost refused = failed@;
    let ghost mut heights = Seq::new(4, |a: int| 0int);
// verus-end
    // prod: let mut stack = BatchStack::default();
    let mut stack = empty_stack(); // verus
    // prod: for exec in plan {
    // verus-begin
    proof {
        assert forall|i: int| 0 <= i < count implies
            reaches(plan@, 0, all[i], coords@[i], #[trigger] own(stack.axes@, heights, count, i)) by {
            let mine = own(stack.axes@, heights, count, i);
            assert forall|a: int| 0 <= a < 4 implies #[trigger] mine[a] == Seq::<f64>::empty() by {
                assert(heights[a] == 0);
                assert(mine[a] =~= Seq::<f64>::empty());
            }
            assert(mine =~= Seq::new(4, |a: int| Seq::<f64>::empty()));
        }
        assert forall|a: int| 0 <= a < 4 implies
            #[trigger] heights[a] >= 0 && stack.axes@[a]@.len() == heights[a] * count by {
            assert(stack.axes@[a]@.len() == 0);
            assert(0 * count == 0);
        }
    }
    for exec in it: plan.iter()
        invariant
            it.seq() == plan@.as_ref(),
            coords@.len() == count,
            failed@.len() == count,
            all.len() == count,
            refused.len() == count,
            in_layers(stack.axes@, heights, count),
            forall|i: int| 0 <= i < count && (#[trigger] failed@[i]) is None ==>
                refused[i] is None && reaches(plan@, it.index(), all[i], coords@[i], own(stack.axes@, heights, count, i)),
    {
        let ghost at = it.index();
        assert(*exec == plan@[at]);
        let ghost coords_was = coords@;
        let ghost failed_was = failed@;
    // verus-end
        let (step, inverse) = match exec {
            Exec::Forward(step) => (Some(step), false),
            Exec::Inverse(step) => (Some(step), true),
            Exec::Affine(_) => (None, false),
        };
        // prod: if let Some(op) = step.and_then(|step| step.stack_op(inverse)) {
        if let Some(op) = op_of(step, inverse) { // verus
            let ghost axes_was = stack.axes@; // verus
            stack.apply(op, coords, failed);
            // verus-begin
            proof {
                let next = Seq::new(4, |a: int| after(op, a, heights[a]));
                layers_after(op, axes_was, stack.axes@, heights, next, coords_was);
                assert forall|i: int| 0 <= i < count && (#[trigger] failed@[i]) is None implies
                    refused[i] is None && reaches(plan@, at + 1, all[i], coords@[i], own(stack.axes@, next, count, i)) by {
                    point_after(op, axes_was, stack.axes@, heights, next, coords_was, coords@, i);
                    let below = own(axes_was, heights, count, i);
                    let mine = own(stack.axes@, next, count, i);
                    assert(failed_was[i] is None);
                    assert(stack_op(plan@[at]) == Some(op));
                    assert(moves(plan@[at], coords_was[i], below, coords@[i], mine));
                    one_more(plan@, at, all[i], coords_was[i], below, coords@[i], mine);
                }
                heights = next;
            }
            // verus-end
            continue;
        }
        match exec {
            Exec::Forward(step) => step.forward_batch(coords, failed),
            Exec::Inverse(step) => step.inverse_batch(coords, failed),
            Exec::Affine(affine) => {
                // prod: for (coord, failed) in coords.iter_mut().zip(failed.iter()) {
                // verus-begin
                let slots = coords.iter_mut();
                let ghost slots_left = slots.remaining();
                let both = slots.zip(failed.iter());
                let ghost both_left = both.remaining();
                for (coord, failed) in pairs: both
                    invariant
                        pairs.seq() == both_left,
                        slots_left.len() == count,
                        failed_was.len() == count,
                        coords_was.len() == count,
                        both_left.len() == count,
                        forall|i: int| 0 <= i < count ==>
                            (#[trigger] both_left[i]).0 == slots_left[i] && *slots_left[i] == coords_was[i]
                                && *both_left[i].1 == failed_was[i],
                        forall|i: int| 0 <= i < pairs.index() && failed_was[i] is None ==>
                            affine.scales(coords_was[i], *final(#[trigger] slots_left[i])),
                {
                    assert(both_left[pairs.index()].0 == slots_left[pairs.index()]);
                // verus-end
                    if failed.is_none() {
                        *coord = affine.apply(*coord);
                    }
                }
                // verus-begin
                proof {
                    assert forall|i: int| 0 <= i < count && (#[trigger] failed@[i]) is None implies
                        affine.scales(coords_was[i], coords@[i]) by {
                        assert(*final(slots_left[i]) == coords@[i]);
                    }
                }
                // verus-end
            }
        }
        // verus-begin
        proof {
            assert forall|i: int| 0 <= i < count && (#[trigger] failed@[i]) is None implies
                refused[i] is None && reaches(plan@, at + 1, all[i], coords@[i], own(stack.axes@, heights, count, i)) by {
                assert(failed_was[i] is None);
                let mine = own(stack.axes@, heights, count, i);
                assert(stack_op(plan@[at]) is None);
                assert(moves(plan@[at], coords_was[i], mine, coords@[i], mine));
                one_more(plan@, at, all[i], coords_was[i], mine, coords@[i], mine);
            }
        }
        // verus-end
    }
    // verus-begin
    proof {
        assert forall|i: int| 0 <= i < count && (#[trigger] failed@[i]) is None implies
            refused[i] is None && alone(plan@, all[i], coords@[i]) by {
            assert(reaches(plan@, plan@.len() as int, all[i], coords@[i], own(stack.axes@, heights, count, i)));
        }
    }
    // verus-end
}
// verus-mirror:end plan_run_batch

} // verus!

fn main() {}
