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

struct Ellipsoid {
    a: f64,
}

uninterp spec fn inverse_axis(earth: Ellipsoid) -> f64;

impl Ellipsoid {
    #[verifier::external_body]
    fn ra(&self) -> (result: f64)
        ensures
            result == inverse_axis(*self),
    {
        unimplemented!()
    }
}

struct Frame {
    earth: Ellipsoid,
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

#[verifier::external_body]
struct Mercator;

impl Mercator {
    uninterp spec fn goes(&self, lon: f64, lat: f64, east: f64, north: f64) -> bool;

    uninterp spec fn comes(&self, east: f64, north: f64, lon: f64, lat: f64) -> bool;

    #[verifier::external_body]
    fn forward_rad_batch(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64])
        requires
            lon_rad@.len() <= CHUNK,
            lat_rad@.len() == lon_rad@.len(),
            old(east)@.len() == lon_rad@.len(),
            old(north)@.len() == lon_rad@.len(),
        ensures
            final(east)@.len() == lon_rad@.len(),
            final(north)@.len() == lon_rad@.len(),
            forall|i: int| 0 <= i < lon_rad@.len() ==>
                #[trigger] self.goes(lon_rad@[i], lat_rad@[i], final(east)@[i], final(north)@[i]),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse_unit_batch(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64])
        requires
            east@.len() <= CHUNK,
            north@.len() == east@.len(),
            old(lon_deg)@.len() == east@.len(),
            old(lat_deg)@.len() == east@.len(),
        ensures
            final(lon_deg)@.len() == east@.len(),
            final(lat_deg)@.len() == east@.len(),
            forall|i: int| 0 <= i < east@.len() ==>
                #[trigger] self.comes(east@[i], north@[i], final(lon_deg)@[i], final(lat_deg)@[i]),
    {
        unimplemented!()
    }
}

const CHUNK: usize = 256;

struct WebMercStep {
    frame: Frame,
    scalar: Box<dyn Step>,
    merc: Mercator,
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

spec fn in_axes(frame: Frame, value: f64, origin: f64, out: f64) -> bool {
    exists|scaled: f64, moved: f64|
        {
            &&& #[trigger] mul_ensures(frame.to_meter, value, scaled)
            &&& #[trigger] sub_ensures(scaled, origin, moved)
            &&& mul_ensures(moved, inverse_axis(frame.earth), out)
        }
}

spec fn metres(frame: Frame, point: Coord, x: f64, y: f64) -> bool {
    &&& in_axes(frame, point.x, frame.x0, x)
    &&& in_axes(frame, point.y, frame.y0, y)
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

spec fn by_scalar_forward(step: WebMercStep, before: Coord, after: Coord, failed: Option<TransformError>) -> bool {
    exists|out: Result<Coord, TransformError>| #[trigger] step.scalar.goes(before, out) && kept(out, before, after, failed)
}

spec fn by_scalar_inverse(step: WebMercStep, before: Coord, after: Coord, failed: Option<TransformError>) -> bool {
    exists|out: Result<Coord, TransformError>| #[trigger] step.scalar.comes(before, out) && kept(out, before, after, failed)
}

spec fn projected(
    step: WebMercStep,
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
            #[trigger] prepared(step.frame, before.x, before.y, out) && match out {
                Err(error) => after == before && failed == Some(error),
                Ok((l, p)) => exists|e: f64, n: f64| #[trigger] step.merc.goes(l, p, e, n) && if e.is_finite_spec()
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
    step: WebMercStep,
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
                &&& #[trigger] step.merc.comes(e, n, lon, lat)
                &&& metres(step.frame, before, e, n)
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

impl WebMercStep {
// verus-mirror:start webmerc_forward_chunk
fn forward_chunk(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len() <= CHUNK,
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> projected(
            *self,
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
    let frame = &self.frame;
    let (mut lam, mut phi) = ([0.0; CHUNK], [0.0; CHUNK]);
    let (mut east, mut north) = ([0.0; CHUNK], [0.0; CHUNK]);
    let mut use_scalar = [false; CHUNK];
    // prod: for (slot, (coord, failed)) in coords.iter().zip(failed.iter_mut()).enumerate() {
    // verus-begin
    let failures = failed.iter_mut();
    let ghost failures_left = failures.remaining();
    for (slot, (coord, failed)) in it: coords.iter().zip(failures).enumerate()
        invariant
            points.len() <= CHUNK,
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==> {
                let item = #[trigger] it.seq()[j];
                item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j] && item.1.1 == failures_left[j]
            },
            forall|j: int| 0 <= j < it.index() ==>
                entered(*frame, points[j], held[j], *final(#[trigger] failures_left[j]), lam@[j], phi@[j], use_scalar@[j]),
            forall|j: int| it.index() <= j < CHUNK ==> !(#[trigger] use_scalar@[j]),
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
            use_scalar[slot] = true;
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
            #[trigger] entered(*frame, points[j], held[j], failed@[j], lam@[j], phi@[j], use_scalar@[j]) by {
            assert(*final(failures_left[j]) == failed@[j]);
        }
    }
    let ghost entries = failed@;
    // verus-end
    self.merc.forward_rad_batch(
        &lam[..count],
        &phi[..count],
        &mut east[..count],
        &mut north[..count],
    );
    // verus-begin
    proof {
        assert forall|j: int| 0 <= j < points.len() implies
            #[trigger] self.merc.goes(lam@[j], phi@[j], east@[j], north@[j]) by {
            let n = count as int;
            assert(self.merc.goes(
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
            *frame == self.frame,
            points.len() <= CHUNK,
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==> {
                let item = #[trigger] it.seq()[j];
                item.0 == j && *item.1.0 == points[j] && *item.1.1 == entries[j]
                    && item.1.0 == points_left[j] && item.1.1 == failures_left[j]
            },
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], use_scalar@[j]),
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] self.merc.goes(lam@[j], phi@[j], east@[j], north@[j]),
            forall|j: int| 0 <= j < it.index() ==> projected(
                *self,
                points[j],
                held[j],
                *final(#[trigger] points_left[j]),
                *final(failures_left[j]),
            ),
    {
        proof {
            let j = it.index();
            assert(it.seq()[j].0 == j);
            assert(entered(*frame, points[j], held[j], entries[j], lam@[j], phi@[j], use_scalar@[j]));
            assert(self.merc.goes(lam@[j], phi@[j], east@[j], north@[j]));
        }
    // verus-end
        if failed.is_some() {
            continue;
        }
        if use_scalar[slot] || !east[slot].is_finite() || !north[slot].is_finite() {
            match self.scalar.forward(*coord) {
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
// verus-mirror:end webmerc_forward_chunk

// verus-mirror:start webmerc_inverse_chunk
fn inverse_chunk(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len() <= CHUNK,
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> unprojected(
            *self,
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
    let frame = &self.frame;
    let ra = frame.earth.ra();
    let (mut x, mut y) = ([0.0; CHUNK], [0.0; CHUNK]);
    let (mut lam, mut phi) = ([0.0; CHUNK], [0.0; CHUNK]);
    // prod: for (slot, coord) in coords.iter().enumerate() {
    // verus-begin
    for (slot, coord) in it: coords.iter().enumerate()
        invariant
            points.len() <= CHUNK,
            ra == inverse_axis(frame.earth),
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==>
                (#[trigger] it.seq()[j]).0 == j && *it.seq()[j].1 == points[j],
            forall|j: int| 0 <= j < it.index() ==>
                #[trigger] metres(*frame, points[j], x@[j], y@[j]),
    {
        proof {
            let j = it.index();
            assert(it.seq()[j].0 == j);
        }
    // verus-end
        x[slot] = (frame.to_meter * coord.x - frame.x0) * ra;
        y[slot] = (frame.to_meter * coord.y - frame.y0) * ra;
    }
    self.merc.inverse_unit_batch(
        &x[..count],
        &y[..count],
        &mut lam[..count],
        &mut phi[..count],
    );
    // verus-begin
    proof {
        assert forall|j: int| 0 <= j < points.len() implies
            #[trigger] self.merc.comes(x@[j], y@[j], lam@[j], phi@[j]) by {
            let n = count as int;
            assert(self.merc.comes(
                x@.subrange(0, n)[j],
                y@.subrange(0, n)[j],
                lam@.subrange(0, n)[j],
                phi@.subrange(0, n)[j],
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
            *frame == self.frame,
            points.len() <= CHUNK,
            ra == inverse_axis(frame.earth),
            it.seq().len() == points.len(),
            forall|j: int| 0 <= j < points.len() ==> {
                let item = #[trigger] it.seq()[j];
                item.0 == j && *item.1.0 == points[j] && *item.1.1 == held[j]
                    && item.1.0 == points_left[j] && item.1.1 == failures_left[j]
            },
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] metres(*frame, points[j], x@[j], y@[j]),
            forall|j: int| 0 <= j < points.len() ==>
                #[trigger] self.merc.comes(x@[j], y@[j], lam@[j], phi@[j]),
            forall|j: int| 0 <= j < it.index() ==> unprojected(
                *self,
                points[j],
                held[j],
                *final(#[trigger] points_left[j]),
                *final(failures_left[j]),
            ),
    {
        proof {
            let j = it.index();
            assert(it.seq()[j].0 == j);
            assert(metres(*frame, points[j], x@[j], y@[j]));
            assert(self.merc.comes(x@[j], y@[j], lam@[j], phi@[j]));
        }
    // verus-end
        if failed.is_some() {
            continue;
        }
        let placed = refuse_infinite(*coord).is_ok();
        if !placed || !lam[slot].is_finite() || !phi[slot].is_finite() {
            match self.scalar.inverse(*coord) {
                Ok(out) => *coord = out,
                Err(error) => *failed = Some(error),
            }
            continue;
        }
        let mut latitude = phi[slot];
        if frame.geoc {
            latitude = geographic_to_geocentric(latitude, frame.factor_one_es);
        }
        *coord = Coord {
            x: adjlon(lam[slot] + frame.from_greenwich + frame.lam0),
            y: latitude,
            z: frame.vto_meter * coord.z - frame.z0,
            t: coord.t,
        };
    }
}
// verus-mirror:end webmerc_inverse_chunk

// verus-mirror:start webmerc_forward
fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> projected(
            *self,
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    // prod: for (coords, failed) in coords.chunks_mut(CHUNK).zip(failed.chunks_mut(CHUNK)) {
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
            forall|i: int| 0 <= i < settled.len() ==> projected(*self, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < CHUNK { points_rest.len() } else { CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        self.forward_chunk(coords, failed);
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies projected(*self, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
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
// verus-mirror:end webmerc_forward

// verus-mirror:start webmerc_inverse
fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
    // verus-begin
    requires
        old(failed)@.len() == old(coords)@.len(),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==> unprojected(
            *self,
            #[trigger] old(coords)@[i],
            old(failed)@[i],
            final(coords)@[i],
            final(failed)@[i],
        ),
    // verus-end
{
    assert_eq!(coords.len(), failed.len(), "one slot per point");
    // prod: for (coords, failed) in coords.chunks_mut(CHUNK).zip(failed.chunks_mut(CHUNK)) {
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
            forall|i: int| 0 <= i < settled.len() ==> unprojected(*self, #[trigger] all_points[i], all_held[i], settled[i], settled_failed[i]),
        decreases points_rest@.len(),
    {
        let size = if points_rest.len() < CHUNK { points_rest.len() } else { CHUNK };
        let (coords, points_next) = points_rest.split_at_mut(size);
        let (failed, failed_next) = failed_rest.split_at_mut(size);
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        self.inverse_chunk(coords, failed);
        // verus-begin
        proof {
            let done = settled.len() as int;
            assert forall|i: int| 0 <= i < done + size implies unprojected(*self, #[trigger] all_points[i], all_held[i], (settled + coords@)[i], (settled_failed + failed@)[i]) by {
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
// verus-mirror:end webmerc_inverse
}

} // verus!

fn main() {}
