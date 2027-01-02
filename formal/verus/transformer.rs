use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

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

#[derive(Clone, Copy)]
struct Point {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Swap {
    Kept,
    Swapped,
}

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Inverse,
}

#[derive(Clone, Copy)]
enum StepError {
    OutsideGrid,
}

enum Error {
    InvalidCoordinate,
    Refused(StepError),
}

#[verifier::external_body]
fn stated(error: StepError) -> Error {
    unimplemented!()
}

#[verifier::external_body]
fn none_failed(count: usize) -> (failed: Vec<Option<StepError>>)
    ensures
        failed@ == Seq::new(count as nat, |i: int| None::<StepError>),
{
    vec![None; count]
}

#[verifier::external_body]
fn first_of(failed: &Vec<Option<StepError>>) -> (first: Option<StepError>)
    ensures
        first is None <==> forall|i: int| 0 <= i < failed@.len() ==> #[trigger] failed@[i] is None,
{
    unimplemented!()
}

const SLICE_CHUNK: usize = 4096;

#[derive(Clone, Copy)]
enum Backend {
    Auto,
    Scalar,
}

struct Operation {
    steps: u8,
}

impl Operation {
    uninterp spec fn goes(self, way: Direction, before: Coord, after: Coord) -> bool;

    #[verifier::external_body]
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<StepError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && old(failed)@[i] is None && (#[trigger] final(failed)@[i]) is None ==>
                self.goes(Direction::Forward, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<StepError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && old(failed)@[i] is None && (#[trigger] final(failed)@[i]) is None ==>
                self.goes(Direction::Inverse, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }
}

struct Alternatives {
    steps: u8,
}

enum Route {
    Single(Operation, u8),
    Several(Alternatives),
    Unavailable(u8),
}

struct Transformer {
    route: Route,
    backend: Backend,
}

spec fn read(point: Point, swap: Swap, coord: Coord) -> bool {
    &&& coord.x == (if swap == Swap::Swapped { point.y } else { point.x })
    &&& coord.y == (if swap == Swap::Swapped { point.x } else { point.y })
    &&& coord.z == point.z
    &&& coord.t == (if point.t.is_infinite_spec() { 0.0f64 } else { point.t })
}

spec fn written(coord: Coord, time_in: f64, swap: Swap, point: Point) -> bool {
    &&& point.x == (if swap == Swap::Swapped { coord.y } else { coord.x })
    &&& point.y == (if swap == Swap::Swapped { coord.x } else { coord.y })
    &&& point.z == coord.z
    &&& point.t == (if time_in.is_infinite_spec() { time_in } else { coord.t })
}

impl Transformer {
    uninterp spec fn by_map(self, way: Direction, before: Coord, after: Coord) -> bool;

    uninterp spec fn axes(self, way: Direction) -> (Swap, Swap);

    spec fn maps(self, way: Direction, before: Coord, after: Coord) -> bool {
        self.by_map(way, before, after) || (self.route matches Route::Single(operation, _)
            && operation.goes(way, before, after))
    }

    spec fn answers(self, way: Direction, before: Point, after: Point) -> bool {
        let (from, to) = self.axes(way);
        exists|asked: Coord, given: Coord| #[trigger] self.maps(way, asked, given) && read(before, from, asked)
            && written(given, before.t, to, after)
    }

    #[verifier::external_body]
    fn swaps(&self, way: Direction) -> (axes: (Swap, Swap))
        ensures
            axes == self.axes(way),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn map(&self, coord: Coord, way: Direction) -> (result: Result<Coord, Error>)
        ensures
            result matches Ok(out) ==> self.by_map(way, coord, out),
    {
        unimplemented!()
    }

    // verus-mirror:start transformer_run_slice
    // prod: fn run_slice(&self, points: &mut [Point], way: Direction) -> Result<(), Error> {
    // verus-begin
    #[verifier::loop_isolation(false)]
    fn run_slice(&self, points: &mut [Point], way: Direction) -> (result: Result<(), Error>)
        ensures
            final(points)@.len() == old(points)@.len(),
            result is Ok ==> forall|i: int| 0 <= i < old(points)@.len() ==>
                self.answers(way, #[trigger] old(points)@[i], final(points)@[i]),
    {
    // verus-end
        let (from, to) = self.swaps(way);
        // prod: for point in &*points {
        // verus-begin
        let ghost all = points@;
        let ghost ended = final(points)@;
        for point in points.iter()
            invariant
                points@ == all,
        {
        // verus-end
            to_coord(*point, from)?;
        }
        let mut block: Vec<Coord> = Vec::with_capacity(SLICE_CHUNK.min(points.len()));
        // prod: crate::network::with_context(&self.context.net, || {
            // prod: for window in points.chunks_mut(SLICE_CHUNK) {
            // verus-begin
            let ghost mut settled = Seq::<Point>::empty();
            let mut left = points;
            while left.len() > 0
                invariant
                    settled.len() <= all.len(),
                    left@ == all.skip(settled.len() as int),
                    ended == settled + final(left)@,
                    (from, to) == self.axes(way),
                    forall|i: int| 0 <= i < settled.len() ==> self.answers(way, #[trigger] all[i], settled[i]),
                decreases left@.len(),
            {
                let size = if left.len() < SLICE_CHUNK { left.len() } else { SLICE_CHUNK };
                let (window, next) = left.split_at_mut(size);
                let ghost before = window@;
            // verus-end
                block.clear();
                // prod: for point in &*window {
                // verus-begin
                for point in it: window.iter()
                    invariant
                        window@ == before,
                        it.seq() == before.as_ref(),
                        block@.len() == it.index(),
                        forall|i: int| 0 <= i < it.index() ==> read(before[i], from, #[trigger] block@[i]),
                {
                    assert(*point == before[it.index()]);
                // verus-end
                    block.push(to_coord(*point, from)?);
                }
                let ghost asked = block@; // verus
                self.map_slice(&mut block, way)?;
                // prod: for (point, coord) in window.iter_mut().zip(&block) {
                // verus-begin
                let points_mut = window.iter_mut();
                let ghost points_left = points_mut.remaining();
                for (point, coord) in it: points_mut.zip(block.iter())
                    invariant
                        block@.len() == before.len(),
                        it.seq().len() == before.len(),
                        forall|i: int| 0 <= i < before.len() ==>
                            (#[trigger] it.seq()[i]).0 == points_left[i] && *it.seq()[i].0 == before[i]
                                && *it.seq()[i].1 == block@[i],
                        forall|i: int| 0 <= i < it.index() ==>
                            written(block@[i], before[i].t, to, *final(#[trigger] points_left[i])),
                {
                    assert(*it.seq()[it.index()].0 == before[it.index()]);
                // verus-end
                    *point = from_coord(*coord, point.t, to);
                }
                // verus-begin
                proof {
                    let done = settled.len() as int;
                    assert forall|i: int| 0 <= i < done + size implies
                        self.answers(way, #[trigger] all[i], (settled + window@)[i]) by {
                        if i >= done {
                            let j = i - done;
                            assert(before[j] == all[i]);
                            assert(*final(points_left[j]) == window@[j]);
                            assert(read(before[j], from, asked[j]));
                            assert(self.maps(way, asked[j], block@[j]));
                        }
                    }
                    settled = settled + window@;
                }
                left = next;
                // verus-end
            }
            Ok(())
        // prod: })
    }
    // verus-mirror:end transformer_run_slice

    // verus-mirror:start transformer_map_slice
    // prod: fn map_slice(&self, coords: &mut [Coord], way: Direction) -> Result<(), Error> {
    // verus-begin
    fn map_slice(&self, coords: &mut [Coord], way: Direction) -> (result: Result<(), Error>)
        ensures
            final(coords)@.len() == old(coords)@.len(),
            result is Ok ==> forall|i: int| 0 <= i < old(coords)@.len() ==>
                self.maps(way, old(coords)@[i], #[trigger] final(coords)@[i]),
    {
    // verus-end
        match (&self.route, self.backend) {
            (Route::Single(operation, _), Backend::Auto) => {
                // prod: let mut failed: Vec<Option<StepError>> = vec![None; coords.len()];
                let mut failed: Vec<Option<StepError>> = none_failed(coords.len()); // verus
                match way {
                    Direction::Forward => operation.forward_batch(coords, &mut failed),
                    Direction::Inverse => operation.inverse_batch(coords, &mut failed),
                }
                // prod: match failed.into_iter().flatten().next() {
                match first_of(&failed) { // verus
                    // prod: Some(error) => Err(error.into()),
                    Some(error) => Err(stated(error)), // verus
                    // prod: None => Ok(()),
                    // verus-begin
                    None => {
                        proof {
                            assert forall|i: int| 0 <= i < coords@.len() implies
                                self.maps(way, old(coords)@[i], #[trigger] coords@[i]) by {
                                assert(failed@[i] is None);
                                assert(operation.goes(way, old(coords)@[i], coords@[i]));
                            }
                        }
                        Ok(())
                    },
                    // verus-end
                }
            }
            _ => {
                // prod: for coord in coords {
                // verus-begin
                let ghost asked = coords@;
                let ghost ended = final(coords)@;
                for coord in it: coords
                    invariant
                        it.seq().len() == asked.len(),
                        forall|i: int| 0 <= i < asked.len() ==>
                            *(#[trigger] it.seq()[i]) == asked[i] && *final(it.seq()[i]) == ended[i],
                        forall|i: int| 0 <= i < it.index() ==> self.maps(way, asked[i], #[trigger] ended[i]),
                {
                    assert(*it.seq()[it.index()] == asked[it.index()]);
                // verus-end
                    *coord = self.map(*coord, way)?;
                }
                Ok(())
            }
        }
    }
    // verus-mirror:end transformer_map_slice
}

// verus-mirror:start transformer_to_coord
// prod: fn to_coord(point: Point, swap: Swap) -> Result<Coord, Error> {
// verus-begin
fn to_coord(point: Point, swap: Swap) -> (result: Result<Coord, Error>)
    ensures
        result matches Ok(coord) ==> read(point, swap, coord),
        result is Ok <==> point.x.is_finite_spec() && point.y.is_finite_spec() && point.z.is_finite_spec()
            && !point.t.is_nan_spec(),
{
// verus-end
    if !(point.x.is_finite() && point.y.is_finite() && point.z.is_finite() && !point.t.is_nan()) {
        return Err(Error::InvalidCoordinate);
    }
    let (x, y) = if swap == Swap::Swapped {
        (point.y, point.x)
    } else {
        (point.x, point.y)
    };
    Ok(Coord {
        x,
        y,
        z: point.z,
        t: if point.t.is_infinite() { 0.0 } else { point.t },
    })
}
// verus-mirror:end transformer_to_coord

// verus-mirror:start transformer_from_coord
// prod: fn from_coord(coord: Coord, time_in: f64, swap: Swap) -> Point {
// verus-begin
fn from_coord(coord: Coord, time_in: f64, swap: Swap) -> (point: Point)
    ensures
        written(coord, time_in, swap, point),
{
// verus-end
    let (x, y) = if swap == Swap::Swapped {
        (coord.y, coord.x)
    } else {
        (coord.x, coord.y)
    };
    Point {
        x,
        y,
        z: coord.z,
        t: if time_in.is_infinite() {
            time_in
        } else {
            coord.t
        },
    }
}
// verus-mirror:end transformer_from_coord

} // verus!

fn main() {}
