use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use vstd::std_specs::ops::*;

verus! {

pub assume_specification[ <f64>::is_nan ](value: f64) -> (result: bool)
    ensures
        result == value.is_nan_spec(),
;

pub assume_specification[ <f64>::is_finite ](value: f64) -> (result: bool)
    ensures
        result == value.is_finite_spec(),
;

pub assume_specification[ <f64>::is_infinite ](value: f64) -> (result: bool)
    ensures
        result == value.is_infinite_spec(),
;

pub assume_specification[ <f64>::to_radians ](value: f64) -> f64
;

pub assume_specification<'a, T>[ <&'a mut [T] as core::iter::IntoIterator>::into_iter ](slice: &'a mut [T]) -> (iter:
    core::slice::IterMut<'a, T>)
    ensures
        IteratorSpec::remaining(&iter).len() == old(slice)@.len() == final(slice)@.len(),
        IteratorSpec::remaining(&iter).len() == old(slice).len(),
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            0 <= i < old(slice)@.len() ==> *(IteratorSpec::remaining(&iter)[i]) == old(slice)@[i],
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            #![trigger final(slice)@[i]]
            0 <= i < old(slice)@.len() ==> *final(IteratorSpec::remaining(&iter)[i]) == final(slice)@[i],
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter).all(|p: bool| p),
        IteratorSpec::decrease(&iter) is Some,
;

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

enum TransformError {
    OutsideDomain,
    NonFinite,
    OutsideGrid,
}

struct Frame {
    x0: f64,
    y0: f64,
    z0: f64,
    fr_meter: f64,
    to_meter: f64,
    vfr_meter: f64,
    vto_meter: f64,
    from_greenwich: f64,
    lam0: f64,
    geoc: bool,
    factor_one_es: f64,
}

trait Step {
    spec fn goes(&self, coord: Coord, out: Result<Coord, TransformError>) -> bool;

    spec fn comes(&self, coord: Coord, out: Result<Coord, TransformError>) -> bool;

    fn forward(&self, coord: Coord) -> (out: Result<Coord, TransformError>)
        ensures
            self.goes(coord, out),
    ;

    fn inverse(&self, coord: Coord) -> (out: Result<Coord, TransformError>)
        ensures
            self.comes(coord, out),
    ;
}

trait ProjectedBatch {
    spec fn goes(&self, lon: f64, lat: f64, east: f64, north: f64) -> bool;

    spec fn comes(&self, east: f64, north: f64, lon: f64, lat: f64) -> bool;

    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_rad@.len() <= BATCH_CHUNK,
            lat_rad@.len() == lon_rad@.len(),
            old(east)@.len() == lon_rad@.len(),
            old(north)@.len() == lon_rad@.len(),
        ensures
            final(east)@.len() == lon_rad@.len(),
            final(north)@.len() == lon_rad@.len(),
            forall|i: int| 0 <= i < lon_rad@.len() ==>
                #[trigger] self.goes(lon_rad@[i], lat_rad@[i], final(east)@[i], final(north)@[i]),
    ;

    fn inverse(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64])
        requires
            east@.len() <= BATCH_CHUNK,
            north@.len() == east@.len(),
            old(lon_deg)@.len() == east@.len(),
            old(lat_deg)@.len() == east@.len(),
        ensures
            final(lon_deg)@.len() == east@.len(),
            final(lat_deg)@.len() == east@.len(),
            forall|i: int| 0 <= i < east@.len() ==>
                #[trigger] self.comes(east@[i], north@[i], final(lon_deg)@[i], final(lat_deg)@[i]),
    ;
}

const BATCH_CHUNK: usize = 256;

struct Vectorized<'a> {
    frame: &'a Frame,
    scalar: &'a dyn Step,
    batch: &'a dyn ProjectedBatch,
}

uninterp spec fn prepared(frame: Frame, x: f64, y: f64, out: Result<(f64, f64), TransformError>) -> bool;

#[verifier::external_body]
fn prepare_forward(frame: &Frame, x: f64, y: f64) -> (out: Result<(f64, f64), TransformError>)
    ensures
        prepared(*frame, x, y, out),
{
    unimplemented!()
}

#[verifier::external_body]
fn adjlon(lon: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn geographic_to_geocentric(phi: f64, one_es: f64) -> f64 {
    unimplemented!()
}

spec fn scaled(factor: f64, value: f64, origin: f64, out: f64) -> bool {
    exists|scaled: f64| #[trigger] mul_ensures(factor, value, scaled) && sub_ensures(scaled, origin, out)
}

spec fn metres(frame: Frame, point: Coord, east: f64, north: f64) -> bool {
    scaled(frame.to_meter, point.x, frame.x0, east) && scaled(frame.to_meter, point.y, frame.y0, north)
}

spec fn moved(factor: f64, value: f64, origin: f64, out: f64) -> bool {
    exists|sum: f64| #[trigger] add_ensures(value, origin, sum) && mul_ensures(factor, sum, out)
}

spec fn kept(
    out: Result<Coord, TransformError>,
    before: Coord,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    match out {
        Ok(coord) => after == coord && failed is None,
        Err(error) => after == before && failed == Some(error),
    }
}

#[verifier::prophetic]
spec fn stepped<F: Fn(Coord) -> Result<Coord, TransformError>>(
    step: F,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    if held is Some {
        after == before && failed == held
    } else {
        exists|out: Result<Coord, TransformError>| #[trigger] call_ensures(step, (before,), out) && kept(out, before, after, failed)
    }
}

spec fn has_infinity(point: Coord) -> bool {
    point.x.is_infinite_spec() || point.y.is_infinite_spec() || point.z.is_infinite_spec()
}

fn refuse_infinite(coord: Coord) -> (out: Result<(), TransformError>)
    ensures
        out is Err <==> has_infinity(coord),
        out is Err ==> out == Err::<(), TransformError>(TransformError::OutsideDomain),
{
    if coord.x.is_infinite() || coord.y.is_infinite() || coord.z.is_infinite() {
        return Err(TransformError::OutsideDomain);
    }
    Ok(())
}

spec fn entered(
    frame: Frame,
    point: Coord,
    held: Option<TransformError>,
    failed: Option<TransformError>,
    lam: f64,
    phi: f64,
    scalar: bool,
) -> bool {
    if held is Some {
        failed == held
    } else if point.x.is_nan_spec() || point.y.is_nan_spec() || has_infinity(point) {
        failed is None && scalar
    } else {
        exists|out: Result<(f64, f64), TransformError>| #[trigger] prepared(frame, point.x, point.y, out) && match out {
            Ok((l, p)) => failed is None && !scalar && l == lam && p == phi,
            Err(error) => failed == Some(error),
        }
    }
}

spec fn by_scalar_forward(step: Vectorized, before: Coord, after: Coord, failed: Option<TransformError>) -> bool {
    exists|out: Result<Coord, TransformError>| #[trigger] step.scalar.goes(before, out) && kept(out, before, after, failed)
}

spec fn by_scalar_inverse(step: Vectorized, before: Coord, after: Coord, failed: Option<TransformError>) -> bool {
    exists|out: Result<Coord, TransformError>| #[trigger] step.scalar.comes(before, out) && kept(out, before, after, failed)
}

spec fn projected(
    step: Vectorized,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    if held is Some {
        after == before && failed == held
    } else if before.x.is_nan_spec() || before.y.is_nan_spec() || has_infinity(before) {
        by_scalar_forward(step, before, after, failed)
    } else {
        exists|out: Result<(f64, f64), TransformError>|
            #[trigger] prepared(*step.frame, before.x, before.y, out) && match out {
                Err(error) => after == before && failed == Some(error),
                Ok((l, p)) => exists|e: f64, n: f64| #[trigger] step.batch.goes(l, p, e, n) && if e.is_finite_spec()
                    && n.is_finite_spec() {
                    &&& failed is None
                    &&& moved(step.frame.fr_meter, e, step.frame.x0, after.x)
                    &&& moved(step.frame.fr_meter, n, step.frame.y0, after.y)
                    &&& moved(step.frame.vfr_meter, before.z, step.frame.z0, after.z)
                    &&& after.t == before.t
                } else {
                    by_scalar_forward(step, before, after, failed)
                },
            }
    }
}

spec fn unprojected(
    step: Vectorized,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    failed: Option<TransformError>,
) -> bool {
    if held is Some {
        after == before && failed == held
    } else {
        exists|e: f64, n: f64, lon: f64, lat: f64|
            {
                &&& #[trigger] step.batch.comes(e, n, lon, lat)
                &&& metres(*step.frame, before, e, n)
                &&& if !has_infinity(before) && lon.is_finite_spec() && lat.is_finite_spec() {
                    &&& failed is None
                    &&& scaled(step.frame.vto_meter, before.z, step.frame.z0, after.z)
                    &&& after.t == before.t
                } else {
                    by_scalar_inverse(step, before, after, failed)
                }
            }
    }
}

// verus-mirror:start classic_forward_chunk
fn forward_chunk(
    step: &Vectorized<'_>,
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len() <= BATCH_CHUNK,
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> projected(
            *step,
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    // verus-begin
    let ghost points = coords@;
    let ghost held = failed@;
    // verus-end
    let count = coords.len();
    let frame = step.frame;
    let (mut lam, mut phi) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
    let (mut east, mut north) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
    let mut scalar = [false; BATCH_CHUNK];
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
                entered(*frame, points[j], held[j], *final(#[trigger] failures_left[j]), lam@[j], phi@[j], scalar@[j]),
            forall|j: int| it.index() <= j < BATCH_CHUNK ==> !(#[trigger] scalar@[j]),
    {
        proof {
            let j = it.index();
            assert(it.seq()[j].0 == j);
        }
    // verus-end
        if failed.is_some() {
            continue;
        }
        if coord.x.is_nan() || coord.y.is_nan() || refuse_infinite(*coord).is_err() {
            scalar[slot] = true;
            continue;
        }
        match prepare_forward(frame, coord.x, coord.y) {
            Ok((l, p)) => (lam[slot], phi[slot]) = (l, p),
            Err(error) => *failed = Some(error),
        }
    }
    // verus-begin
    proof {
        assert forall|j: int| 0 <= j < points.len() implies
            #[trigger] entered(*frame, points[j], held[j], failed@[j], lam@[j], phi@[j], scalar@[j]) by {
            assert(*final(failures_left[j]) == failed@[j]);
        }
    }
    let ghost entries = failed@;
    // verus-end
    step.batch.forward(
        &lam[..count],
        &phi[..count],
        &mut east[..count],
        &mut north[..count],
    );
    // verus-begin
    proof {
        assert forall|j: int| 0 <= j < points.len() implies
            #[trigger] step.batch.goes(lam@[j], phi@[j], east@[j], north@[j]) by {
            let n = count as int;
            assert(step.batch.goes(
                lam@.subrange(0, n)[j],
                phi@.subrange(0, n)[j],
                east@.subrange(0, n)[j],
                north@.subrange(0, n)[j],
            ));
        }
    }
    // verus-end
    // prod: for (slot, (coord, failed)) in coords.iter_mut().zip(failed.iter_mut()).enumerate() {
    // verus-begin
    let points_mut = coords.iter_mut();
    let failures = failed.iter_mut();
    let ghost points_left = points_mut.remaining();
    let ghost failures_left = failures.remaining();
    for (slot, (coord, failed)) in it: points_mut.zip(failures).enumerate()
        invariant
            *frame == *step.frame,
            points.len() <= BATCH_CHUNK,
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==> {
                let item = #[trigger] it.seq()[j];
                item.0 == j && *item.1.0 == points[j] && *item.1.1 == entries[j]
                    && item.1.0 == points_left[j] && item.1.1 == failures_left[j]
            },
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], scalar@[j]),
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] step.batch.goes(lam@[j], phi@[j], east@[j], north@[j]),
            forall|j: int| 0 <= j < it.index() ==> projected(
                *step,
                points[j],
                held[j],
                *final(#[trigger] points_left[j]),
                *final(failures_left[j]),
            ),
    {
        proof {
            let j = it.index();
            assert(it.seq()[j].0 == j);
            assert(entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], scalar@[j]));
            assert(step.batch.goes(lam@[j], phi@[j], east@[j], north@[j]));
        }
    // verus-end
        if failed.is_some() {
            continue;
        }
        if scalar[slot] || !east[slot].is_finite() || !north[slot].is_finite() {
            match step.scalar.forward(*coord) {
                Ok(out) => *coord = out,
                Err(error) => *failed = Some(error),
            }
            continue;
        }
        *coord = Coord {
            x: frame.fr_meter * (east[slot] + frame.x0),
            y: frame.fr_meter * (north[slot] + frame.y0),
            z: frame.vfr_meter * (coord.z + frame.z0),
            t: coord.t,
        };
    }
}
// verus-mirror:end classic_forward_chunk

// verus-mirror:start classic_one_by_one
// prod: pub(super) fn one_by_one(
fn one_by_one( // verus
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
    step: impl Fn(Coord) -> Result<Coord, TransformError>,
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
        forall|point: Coord| #[trigger] call_requires(step, (point,)),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==>
            stepped(step, #[trigger] old(coords)@[i], old(failed)@[i], final(coords)@[i], final(failed)@[i]),
    // verus-end
{
    // verus-begin
    let ghost points = coords@;
    let ghost held = failed@;
    // verus-end
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
    // verus-begin
    let points_mut = coords.iter_mut();
    let ghost points_left = points_mut.remaining();
    let ghost ended = final(failed)@;
    for (coord, failed) in it: points_mut.zip(failed)
        invariant
            forall|point: Coord| #[trigger] call_requires(step, (point,)),
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==>
                *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                    && *final(it.seq()[j].1) == ended[j],
            forall|j: int| 0 <= j < it.index() ==>
                stepped(step, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
    {
        assert(*it.seq()[it.index()].0 == points[it.index()]);
    // verus-end
        if failed.is_none() {
            match step(*coord) {
                Ok(out) => *coord = out,
                Err(error) => *failed = Some(error),
            }
        }
    }
}
// verus-mirror:end classic_one_by_one

// verus-mirror:start classic_forward
// prod: pub(super) fn forward(
fn forward( // verus
    step: &Vectorized<'_>,
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> projected(
            *step,
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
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
            settled.len() <= all_points.len(),
            all_held.len() == all_points.len(),
            points_rest@ == all_points.skip(settled.len() as int),
            failed_rest@ == all_held.skip(settled.len() as int),
            end_points == settled + final(points_rest)@,
            settled_failed.len() == settled.len(),
            end_failed == settled_failed + final(failed_rest)@,
            forall|i: int| 0 <= i < settled.len() ==> projected(*step, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < BATCH_CHUNK { points_rest.len() } else { BATCH_CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        forward_chunk(step, coords, failed);
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies projected(*step, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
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
// verus-mirror:end classic_forward

// verus-mirror:start classic_inverse
// prod: pub(super) fn inverse(
fn inverse( // verus
    step: &Vectorized<'_>,
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
)
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> unprojected(
            *step,
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    let frame = step.frame;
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
            *frame == *step.frame,
            settled.len() <= all_points.len(),
            all_held.len() == all_points.len(),
            points_rest@ == all_points.skip(settled.len() as int),
            failed_rest@ == all_held.skip(settled.len() as int),
            end_points == settled + final(points_rest)@,
            settled_failed.len() == settled.len(),
            end_failed == settled_failed + final(failed_rest)@,
            forall|i: int| 0 <= i < settled.len() ==> unprojected(*step, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < BATCH_CHUNK { points_rest.len() } else { BATCH_CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        let count = coords.len();
        let (mut east, mut north) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        let (mut lon, mut lat) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        // prod: for (slot, coord) in coords.iter().enumerate() {
        // verus-begin
        for (slot, coord) in it: coords.iter().enumerate()
            invariant
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==>
                    (#[trigger] it.seq()[j]).0 == j && *it.seq()[j].1 == points[j],
                forall|j: int| 0 <= j < it.index() ==>
                    #[trigger] metres(*frame, points[j], east@[j], north@[j]),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
            }
        // verus-end
            east[slot] = frame.to_meter * coord.x - frame.x0;
            north[slot] = frame.to_meter * coord.y - frame.y0;
        }
        step.batch.inverse(
            &east[..count],
            &north[..count],
            &mut lon[..count],
            &mut lat[..count],
        );
        // verus-begin
        proof {
            assert forall|j: int| 0 <= j < points.len() implies
                #[trigger] step.batch.comes(east@[j], north@[j], lon@[j], lat@[j]) by {
                let n = count as int;
                assert(step.batch.comes(
                    east@.subrange(0, n)[j],
                    north@.subrange(0, n)[j],
                    lon@.subrange(0, n)[j],
                    lat@.subrange(0, n)[j],
                ));
            }
        }
        // verus-end
        // prod: for (slot, (coord, failed)) in coords.iter_mut().zip(failed.iter_mut()).enumerate() {
        // verus-begin
        let points_mut = coords.iter_mut();
        let failures = failed.iter_mut();
        let ghost points_left = points_mut.remaining();
        let ghost failures_left = failures.remaining();
        for (slot, (coord, failed)) in it: points_mut.zip(failures).enumerate()
            invariant
                *frame == *step.frame,
                points.len() <= BATCH_CHUNK,
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==> {
                    let item = #[trigger] it.seq()[j];
                    item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j]
                        && item.1.0 == points_left[j] && item.1.1 == failures_left[j]
                },
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] metres(*frame, points[j], east@[j], north@[j]),
                forall|j: int| 0 <= j < points.len() ==>
                    #[trigger] step.batch.comes(east@[j], north@[j], lon@[j], lat@[j]),
                forall|j: int| 0 <= j < it.index() ==> unprojected(
                    *step,
                    points[j],
                    held[j],
                    *final(#[trigger] points_left[j]),
                    *final(failures_left[j]),
                ),
        {
            proof {
                let j = it.index();
                assert(it.seq()[j].0 == j);
                assert(metres(*frame, points[j], east@[j], north@[j]));
                assert(step.batch.comes(east@[j], north@[j], lon@[j], lat@[j]));
            }
        // verus-end
            if failed.is_some() {
                continue;
            }
            let placed = refuse_infinite(*coord).is_ok();
            if !placed || !lon[slot].is_finite() || !lat[slot].is_finite() {
                match step.scalar.inverse(*coord) {
                    Ok(out) => *coord = out,
                    Err(error) => *failed = Some(error),
                }
                continue;
            }
            // `with_batch` keeps no vector path under `+over`: the longitude is wrapped.
            let lam = adjlon(lon[slot].to_radians() + frame.from_greenwich + frame.lam0);
            let mut phi = lat[slot].to_radians();
            if frame.geoc {
                phi = geographic_to_geocentric(phi, frame.factor_one_es);
            }
            *coord = Coord {
                x: lam,
                y: phi,
                z: frame.vto_meter * coord.z - frame.z0,
                t: coord.t,
            };
        }
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies unprojected(*step, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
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
// verus-mirror:end classic_inverse

} // verus!

fn main() {}
