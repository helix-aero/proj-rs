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
struct Ellipsoid {
    a: f64,
}

impl Ellipsoid {
    fn a(self) -> f64 {
        self.a
    }
}

struct Frame {
    earth: Ellipsoid,
    fr_meter: f64,
    to_meter: f64,
    from_greenwich: f64,
    lam0: f64,
    over: bool,
    geoc: bool,
    factor_one_es: f64,
}

trait Lanes3 {
    spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

struct CartStep {
    frame: Frame,
}

struct Forward(Ellipsoid);

struct Inverse(Ellipsoid);

impl Lanes3 for Forward {
    uninterp spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

impl Lanes3 for Inverse {
    uninterp spec fn gives(&self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;
}

const BATCH_CHUNK: usize = 256;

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

uninterp spec fn prepared(frame: Frame, x: f64, y: f64, out: Result<(f64, f64), TransformError>) -> bool;

#[verifier::external_body]
fn prepare_forward(frame: &Frame, x: f64, y: f64) -> (out: Result<(f64, f64), TransformError>)
    ensures
        prepared(*frame, x, y, out),
{
    unimplemented!()
}

fn same(value: f64) -> (result: f64)
    ensures
        result == value,
{
    value
}

#[verifier::external_body]
fn adjlon(lon: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn geographic_to_geocentric(phi: f64, one_es: f64) -> f64 {
    unimplemented!()
}

spec fn entered(
    frame: Frame,
    point: Coord,
    held: Option<TransformError>,
    failed: Option<TransformError>,
    lam: f64,
    phi: f64,
    height: f64,
) -> bool {
    if held is Some {
        failed == held
    } else {
        exists|out: Result<(f64, f64), TransformError>| #[trigger] prepared(frame, point.x, point.y, out) && match out {
            Ok((l, p)) => failed is None && l == lam && p == phi && height == point.z,
            Err(error) => failed == Some(error),
        }
    }
}

spec fn to_cartesian(
    frame: Frame,
    kernel: Forward,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    if held is Some {
        after == before && failed == held
    } else {
        exists|out: Result<(f64, f64), TransformError>|
            #[trigger] prepared(frame, before.x, before.y, out) && match out {
                Err(error) => after == before && failed == Some(error),
                Ok((l, p)) => exists|x: f64, y: f64, z: f64| #[trigger] kernel.gives(l, p, before.z, x, y, z)
                    && failed is None && mul_ensures(frame.fr_meter, x, after.x)
                    && mul_ensures(frame.fr_meter, y, after.y) && mul_ensures(frame.fr_meter, z, after.z)
                    && after.t == before.t,
            }
    }
}

spec fn metres(frame: Frame, point: Coord, held: Option<TransformError>, x: f64, y: f64, z: f64) -> bool {
    held is None ==> mul_ensures(frame.to_meter, point.x, x) && mul_ensures(frame.to_meter, point.y, y)
        && mul_ensures(frame.to_meter, point.z, z)
}

spec fn to_geodetic(
    frame: Frame,
    kernel: Inverse,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    &&& failed == held
    &&& if held is Some {
        after == before
    } else {
        exists|x: f64, y: f64, z: f64, lam: f64, phi: f64|
            {
                &&& #[trigger] kernel.gives(x, y, z, lam, phi, after.z)
                &&& metres(frame, before, held, x, y, z)
                &&& (!frame.geoc ==> after.y == phi)
                &&& after.t == before.t
            }
    }
}

// verus-mirror:start cart_forward
// prod: pub(super) fn forward(
fn forward( // verus
    step: &CartStep,
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> to_cartesian(
            step.frame,
            Forward(step.frame.earth),
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    let frame = &step.frame;
    let kernel = Forward(frame.earth);
    // prod: for (coords, failed) in coords
    // prod: .chunks_mut(BATCH_CHUNK)
    // prod: .zip(failed.chunks_mut(BATCH_CHUNK))
    // prod: {
    // verus-begin
    let ghost all_points = coords@;
    let ghost all_held = failed@;
    let ghost end_points = final(coords)@;
    let ghost end_failed = final(failed)@;
    let ghost mut settled = Seq::<Coord>::empty();
    let ghost mut settled_failed = Seq::<Option<TransformError>>::empty();
    let mut points_rest = coords;
    let mut failed_rest = failed;
    while points_rest.len() > 0
        invariant
            *frame == step.frame,
            kernel == Forward(step.frame.earth),
            settled.len() <= all_points.len(),
            all_held.len() == all_points.len(),
            points_rest@ == all_points.skip(settled.len() as int),
            failed_rest@ == all_held.skip(settled.len() as int),
            end_points == settled + final(points_rest)@,
            settled_failed.len() == settled.len(),
            end_failed == settled_failed + final(failed_rest)@,
            forall|i: int| 0 <= i < settled.len() ==> to_cartesian(*frame, kernel, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < BATCH_CHUNK { points_rest.len() } else { BATCH_CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        let count = coords.len();
        let (mut lam, mut phi, mut height) =
            ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        // prod: for (slot, (coord, failed)) in coords.iter().zip(failed.iter_mut()).enumerate() {
        // verus-begin
        let failures = failed.iter_mut();
        let ghost failures_left = failures.remaining();
        for (slot, (coord, failed)) in it: coords.iter().zip(failures).enumerate()
            invariant
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j] && item.1.1 == failures_left[j]
                },
                forall|j: int| 0 <= j < it.index() ==>
                    entered(*frame, points[j], held[j], *final(#[trigger] failures_left[j]), lam@[j], phi@[j], height@[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
            }
        // verus-end
            if failed.is_some() {
                continue;
            }
            match prepare_forward(frame, coord.x, coord.y) {
                // prod: Ok((l, p)) => (lam[slot], phi[slot], height[slot]) = (l, p, coord.z),
                Ok((l, p)) => (lam[slot], phi[slot], height[slot]) = (l, p, same(coord.z)), // verus
                Err(error) => *failed = Some(error),
            }
            // verus-begin
            proof {
                let j = it.index();
                assert(lam@.len() == BATCH_CHUNK && phi@.len() == BATCH_CHUNK && height@.len() == BATCH_CHUNK);
                assert(*failed is None ==> height@[j] == points[j].z);
                assert(entered(*frame, points[j], held[j], *failed, lam@[j], phi@[j], height@[j]));
            }
            // verus-end
        }
        // verus-begin
        proof {
            assert forall|j: int| 0 <= j < points.len() implies
                #[trigger] entered(*frame, points[j], held[j], failed@[j], lam@[j], phi@[j], height@[j]) by {
                assert(*final(failures_left[j]) == failed@[j]);
            }
        }
        let ghost entries = failed@;
        // verus-end
        let (mut x, mut y, mut z) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        run3(
            &kernel,
            [&lam[..count], &phi[..count], &height[..count]],
            [&mut x[..count], &mut y[..count], &mut z[..count]],
        );
        // verus-begin
        proof {
            assert forall|j: int| 0 <= j < points.len() implies
                #[trigger] kernel.gives(lam@[j], phi@[j], height@[j], x@[j], y@[j], z@[j]) by {
                let n = count as int;
                assert(kernel.gives(
                    lam@.subrange(0, n)[j],
                    phi@.subrange(0, n)[j],
                    height@.subrange(0, n)[j],
                    x@.subrange(0, n)[j],
                    y@.subrange(0, n)[j],
                    z@.subrange(0, n)[j],
                ));
            }
        }
        // verus-end
        // prod: for (slot, (coord, failed)) in coords.iter_mut().zip(failed.iter()).enumerate() {
        // verus-begin
        let points_mut = coords.iter_mut();
        let ghost points_left = points_mut.remaining();
        for (slot, (coord, failed)) in it: points_mut.zip(failed.iter()).enumerate()
            invariant
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == entries[j] && item.1.0 == points_left[j]
                },
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], height@[j]),
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] kernel.gives(lam@[j], phi@[j], height@[j], x@[j], y@[j], z@[j]),
                forall|j: int| 0 <= j < it.index() ==>
                    to_cartesian(*frame, kernel, points[j], held[j], *final(#[trigger] points_left[j]), entries[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
                assert(entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], height@[j]));
                assert(kernel.gives(lam@[j], phi@[j], height@[j], x@[j], y@[j], z@[j]));
            }
        // verus-end
            if failed.is_none() {
                *coord = Coord {
                    x: frame.fr_meter * x[slot],
                    y: frame.fr_meter * y[slot],
                    z: frame.fr_meter * z[slot],
                    t: coord.t,
                };
            }
        }
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies to_cartesian(*frame, kernel, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
                if i >= done {
                    let j = i - done;
                    assert(points[j] == all_points[i] && held[j] == all_held[i]);
                }
            }
            settled = settled + coords@;
            settled_failed = settled_failed + failed@;
        }
        points_rest = points_next;
        failed_rest = failed_next;
        // verus-end
    }
}
// verus-mirror:end cart_forward

// verus-mirror:start cart_inverse
// prod: pub(super) fn inverse(
fn inverse( // verus
    step: &CartStep,
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> to_geodetic(
            step.frame,
            Inverse(step.frame.earth),
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    let frame = &step.frame;
    let kernel = Inverse(frame.earth);
    // A point already failed gets an ordinary one, so it does not send its group to the scalar.
    let on_surface = frame.earth.a();
    // prod: for (coords, failed) in coords
    // prod: .chunks_mut(BATCH_CHUNK)
    // prod: .zip(failed.chunks_mut(BATCH_CHUNK))
    // prod: {
    // verus-begin
    let ghost all_points = coords@;
    let ghost all_held = failed@;
    let ghost end_points = final(coords)@;
    let ghost end_failed = final(failed)@;
    let ghost mut settled = Seq::<Coord>::empty();
    let ghost mut settled_failed = Seq::<Option<TransformError>>::empty();
    let mut points_rest = coords;
    let mut failed_rest = failed;
    while points_rest.len() > 0
        invariant
            *frame == step.frame,
            kernel == Inverse(step.frame.earth),
            settled.len() <= all_points.len(),
            all_held.len() == all_points.len(),
            points_rest@ == all_points.skip(settled.len() as int),
            failed_rest@ == all_held.skip(settled.len() as int),
            end_points == settled + final(points_rest)@,
            settled_failed.len() == settled.len(),
            end_failed == settled_failed + final(failed_rest)@,
            forall|i: int| 0 <= i < settled.len() ==> to_geodetic(*frame, kernel, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < BATCH_CHUNK { points_rest.len() } else { BATCH_CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        let count = coords.len();
        let (mut x, mut y, mut z) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        // prod: for (slot, (coord, failed)) in coords.iter().zip(failed.iter()).enumerate() {
        // verus-begin
        for (slot, (coord, failed)) in it: coords.iter().zip(failed.iter()).enumerate()
            invariant
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j]
                },
                forall|j: int| 0 <= j < it.index() ==> #[trigger] metres(*frame, points[j], held[j], x@[j], y@[j], z@[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
            }
        // verus-end
            if failed.is_some() {
                x[slot] = on_surface;
                continue;
            }
            x[slot] = frame.to_meter * coord.x;
            y[slot] = frame.to_meter * coord.y;
            z[slot] = frame.to_meter * coord.z;
        }
        let (mut lam, mut phi, mut height) =
            ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        run3(
            &kernel,
            [&x[..count], &y[..count], &z[..count]],
            [&mut lam[..count], &mut phi[..count], &mut height[..count]],
        );
        // verus-begin
        proof {
            assert forall|j: int| 0 <= j < points.len() implies
                #[trigger] kernel.gives(x@[j], y@[j], z@[j], lam@[j], phi@[j], height@[j]) by {
                let n = count as int;
                assert(kernel.gives(
                    x@.subrange(0, n)[j],
                    y@.subrange(0, n)[j],
                    z@.subrange(0, n)[j],
                    lam@.subrange(0, n)[j],
                    phi@.subrange(0, n)[j],
                    height@.subrange(0, n)[j],
                ));
            }
        }
        // verus-end
        // prod: for (slot, (coord, failed)) in coords.iter_mut().zip(failed.iter()).enumerate() {
        // verus-begin
        let points_mut = coords.iter_mut();
        let ghost points_left = points_mut.remaining();
        for (slot, (coord, failed)) in it: points_mut.zip(failed.iter()).enumerate()
            invariant
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j] && item.1.0 == points_left[j]
                },
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] metres(*frame, points[j], held[j], x@[j], y@[j], z@[j]),
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] kernel.gives(x@[j], y@[j], z@[j], lam@[j], phi@[j], height@[j]),
                forall|j: int| 0 <= j < it.index() ==>
                    to_geodetic(*frame, kernel, points[j], held[j], *final(#[trigger] points_left[j]), held[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
                assert(metres(*frame, points[j], held[j], x@[j], y@[j], z@[j]));
                assert(kernel.gives(x@[j], y@[j], z@[j], lam@[j], phi@[j], height@[j]));
            }
        // verus-end
            if failed.is_some() {
                continue;
            }
            let mut lon = lam[slot] + frame.from_greenwich + frame.lam0;
            if !frame.over {
                lon = adjlon(lon);
            }
            let mut latitude = phi[slot];
            if frame.geoc {
                latitude = geographic_to_geocentric(latitude, frame.factor_one_es);
            }
            *coord = Coord {
                x: lon,
                y: latitude,
                z: height[slot],
                t: coord.t,
            };
            // verus-begin
            proof {
                let j = it.index();
                assert(coord.z == height@[j] && coord.t == points[j].t);
                assert(!frame.geoc ==> coord.y == phi@[j]);
                assert(kernel.gives(x@[j], y@[j], z@[j], lam@[j], phi@[j], coord.z));
                assert(to_geodetic(*frame, kernel, points[j], held[j], *coord, held[j]));
            }
            // verus-end
        }
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies to_geodetic(*frame, kernel, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
                if i >= done {
                    let j = i - done;
                    assert(points[j] == all_points[i] && held[j] == all_held[i]);
                }
            }
            settled = settled + coords@;
            settled_failed = settled_failed + failed@;
        }
        points_rest = points_next;
        failed_rest = failed_next;
        // verus-end
    }
}
// verus-mirror:end cart_inverse

} // verus!

fn main() {}
