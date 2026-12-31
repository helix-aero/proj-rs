use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use vstd::std_specs::ops::*;

verus! {

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

enum TransformError {
    NonFinite,
    OutsideGrid,
}

#[derive(Clone, Copy)]
struct Fixed {
    matrix: [[f64; 3]; 3],
    factor: f64,
    translation: [f64; 3],
    reference: [f64; 3],
}

trait Lanes3 {
    spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

struct Forward(Fixed);

struct Inverse(Fixed);

impl Lanes3 for Forward {
    uninterp spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

impl Lanes3 for Inverse {
    uninterp spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

const CHUNK: usize = 256;

#[verifier::external_body]
fn run3<K: Lanes3>(kernel: &K, input: [&[f64]; 3], output: [&mut [f64]; 3])
    requires
        input@[1]@.len() == input@[0]@.len(),
        input@[2]@.len() == input@[0]@.len(),
        forall|lane: int| 0 <= lane < 3 ==> #[trigger] output@[lane]@.len() == input@[0]@.len(),
    ensures
        final(output@[0])@.len() == input@[0]@.len(),
        final(output@[1])@.len() == input@[0]@.len(),
        final(output@[2])@.len() == input@[0]@.len(),
        forall|i: int| 0 <= i < input@[0]@.len() ==> #[trigger] kernel.gives(
            input@[0]@[i],
            input@[1]@[i],
            input@[2]@[i],
            final(output@[0])@[i],
            final(output@[1])@[i],
            final(output@[2])@[i],
        ),
{
    unimplemented!()
}

spec fn by_kernel(fixed: Fixed, forward: bool, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool {
    if forward { Forward(fixed).gives(a, b, c, x, y, z) } else { Inverse(fixed).gives(a, b, c, x, y, z) }
}

spec fn metres(forward: bool, to_meter: f64, point: Coord, x: f64, y: f64, z: f64) -> bool {
    let meter = if forward { 1.0f64 } else { to_meter };
    mul_ensures(meter, point.x, x) && mul_ensures(meter, point.y, y) && mul_ensures(meter, point.z, z)
}

spec fn shifted(
    fixed: Fixed,
    forward: bool,
    to_meter: f64,
    fr_meter: f64,
    before: Coord,
    failed: Option<TransformError>,
    after: Coord,
) -> bool {
    if failed is Some {
        after == before
    } else {
        let unit = if forward { fr_meter } else { 1.0f64 };
        exists|a: f64, b: f64, c: f64, x: f64, y: f64, z: f64|
            {
                &&& #[trigger] by_kernel(fixed, forward, a, b, c, x, y, z)
                &&& metres(forward, to_meter, before, a, b, c)
                &&& mul_ensures(unit, x, after.x)
                &&& mul_ensures(unit, y, after.y)
                &&& mul_ensures(unit, z, after.z)
                &&& after.t == before.t
            }
    }
}

// verus-mirror:start helmert_run
// prod: pub(super) fn run(
fn run( // verus
    fixed: Fixed,
    forward: bool,
    to_meter: f64,
    fr_meter: f64,
    coords: &mut [Coord],
    failed: &[Option<TransformError>],
)
    // verus-begin
    requires
        old(coords)@.len() == failed@.len(),
    ensures
        final(coords)@.len() == failed@.len(),
        forall|i: int| 0 <= i < failed@.len() ==> shifted(
            fixed,
            forward,
            to_meter,
            fr_meter,
            #[trigger] old(coords)@[i],
            failed@[i],
            final(coords)@[i],
        ),
    // verus-end
{
    // prod: for (coords, failed) in coords.chunks_mut(CHUNK).zip(failed.chunks(CHUNK)) {
    // verus-begin
    let ghost all_points = coords@;
    let ghost all_held = failed@;
    let ghost end_points = final(coords)@;
    let ghost mut settled = Seq::<Coord>::empty();
    let mut points_rest = coords;
    let mut failed_rest = failed;
    while points_rest.len() > 0
        invariant
            settled.len() <= all_points.len(),
            all_held.len() == all_points.len(),
            points_rest@ == all_points.skip(settled.len() as int),
            failed_rest@ == all_held.skip(settled.len() as int),
            end_points == settled + final(points_rest)@,
            forall|i: int| 0 <= i < settled.len() ==> shifted(fixed, forward, to_meter, fr_meter, #[trigger] all_points[i], all_held[i], settled[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < CHUNK { points_rest.len() } else { CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        let count = coords.len();
        let (mut x, mut y, mut z) = ([0.0; CHUNK], [0.0; CHUNK], [0.0; CHUNK]);
        // prod: for (slot, coord) in coords.iter().enumerate() {
        // verus-begin
        for (slot, coord) in it: coords.iter().enumerate()
            invariant
                points.len() <= CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==>
                    (#[trigger] it.seq()[j]).0 == j && *it.seq()[j].1 == points[j],
                forall|j: int| 0 <= j < it.index() ==>
                    #[trigger] metres(forward, to_meter, points[j], x@[j], y@[j], z@[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
            }
        // verus-end
            // Forward reads metres as they are: the scalar multiplies by exactly 1.
            let meter = if forward { 1.0 } else { to_meter };
            (x[slot], y[slot], z[slot]) = (meter * coord.x, meter * coord.y, meter * coord.z);
        }
        let (mut ox, mut oy, mut oz) = ([0.0; CHUNK], [0.0; CHUNK], [0.0; CHUNK]);
        let input = [&x[..count], &y[..count], &z[..count]];
        let output = [&mut ox[..count], &mut oy[..count], &mut oz[..count]];
        if forward {
            run3(&Forward(fixed), input, output);
        } else {
            run3(&Inverse(fixed), input, output);
        }
        // verus-begin
        proof {
            assert forall|j: int| 0 <= j < points.len() implies
                #[trigger] by_kernel(fixed, forward, x@[j], y@[j], z@[j], ox@[j], oy@[j], oz@[j]) by {
                let n = count as int;
                assert(by_kernel(
                    fixed,
                    forward,
                    x@.subrange(0, n)[j],
                    y@.subrange(0, n)[j],
                    z@.subrange(0, n)[j],
                    ox@.subrange(0, n)[j],
                    oy@.subrange(0, n)[j],
                    oz@.subrange(0, n)[j],
                ));
            }
        }
        // verus-end
        let out = if forward { fr_meter } else { 1.0 };
        // prod: for (slot, (coord, failed)) in coords.iter_mut().zip(failed).enumerate() {
        // verus-begin
        let points_mut = coords.iter_mut();
        let ghost points_left = points_mut.remaining();
        for (slot, (coord, failed)) in it: points_mut.zip(failed).enumerate()
            invariant
                points.len() <= CHUNK,
                out == (if forward { fr_meter } else { 1.0f64 }),
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j] && item.1.0 == points_left[j]
                },
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] metres(forward, to_meter, points[j], x@[j], y@[j], z@[j]),
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] by_kernel(fixed, forward, x@[j], y@[j], z@[j], ox@[j], oy@[j], oz@[j]),
                forall|j: int| 0 <= j < it.index() ==> shifted(
                    fixed,
                    forward,
                    to_meter,
                    fr_meter,
                    points[j],
                    held[j],
                    *final(#[trigger] points_left[j]),
                ),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
                assert(metres(forward, to_meter, points[j], x@[j], y@[j], z@[j]));
                assert(by_kernel(fixed, forward, x@[j], y@[j], z@[j], ox@[j], oy@[j], oz@[j]));
            }
        // verus-end
            if failed.is_none() {
                *coord = Coord {
                    x: out * ox[slot],
                    y: out * oy[slot],
                    z: out * oz[slot],
                    t: coord.t,
                };
            }
        }
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies shifted(fixed, forward, to_meter, fr_meter, #[trigger] all_points[i], all_held[i], (settled + coords@)[i]) by {
                if i >= done {
                    let j = i - done;
                    assert(points[j] == all_points[i] && held[j] == all_held[i]);
                }
            }
            settled = settled + coords@;
        }
        points_rest = points_next;
        failed_rest = failed_next;
        // verus-end
    }
}
// verus-mirror:end helmert_run

} // verus!

fn main() {}
