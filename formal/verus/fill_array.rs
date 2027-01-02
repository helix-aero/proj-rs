use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

#[derive(Clone, Copy)]
struct Xyzt {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

uninterp spec fn flat(x: f64, y: f64) -> Xyzt;

impl Xyzt {
    #[verifier::external_body]
    fn xy(x: f64, y: f64) -> (point: Self)
        ensures
            point == flat(x, y),
    {
        unimplemented!()
    }
}

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Inverse,
}

#[derive(Clone, Copy)]
enum TransformError {
    OutsideGrid,
}

#[derive(Clone, Copy)]
enum Report {
    Conversion,
}

enum ProjError {
    NotATransform,
    Conversion(TransformError),
}

trait CoordinateType: Copy {
    spec fn value(self) -> f64;

    spec fn nearest(value: f64) -> Self;

    fn into_f64(self) -> (result: Result<f64, ProjError>)
        ensures
            result matches Ok(value) ==> value == self.value(),
    ;

    fn from_f64(value: f64) -> (result: Result<Self, ProjError>)
        ensures
            result matches Ok(near) ==> near == Self::nearest(value),
    ;
}

trait Coord<F: CoordinateType>: Copy {
    spec fn first(self) -> F;

    spec fn second(self) -> F;

    spec fn of(x: F, y: F) -> Self;

    fn x(&self) -> (x: F)
        ensures
            x == self.first(),
    ;

    fn y(&self) -> (y: F)
        ensures
            y == self.second(),
    ;

    fn from_xy(x: F, y: F) -> (point: Self)
        ensures
            point == Self::of(x, y),
    ;
}

#[verifier::external_body]
fn first_of(failed: &mut Vec<Option<TransformError>>) -> (first: Option<TransformError>)
    ensures
        first is None <==> forall|i: int| 0 <= i < old(failed)@.len() ==> #[trigger] old(failed)@[i] is None,
{
    failed.drain(..).flatten().next()
}

const FILL_CHUNK: usize = 1024;

const SMALL_BATCH: usize = 8;

struct Operation {
    steps: u8,
}

impl Operation {
    uninterp spec fn goes(self, way: Direction, before: Xyzt, after: Xyzt) -> bool;

    #[verifier::external_body]
    fn forward_batch(&self, coords: &mut [Xyzt], failed: &mut [Option<TransformError>])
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
    fn inverse_batch(&self, coords: &mut [Xyzt], failed: &mut [Option<TransformError>])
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

    #[verifier::external_body]
    fn forward(&self, coord: Xyzt) -> (result: Result<Xyzt, TransformError>)
        ensures
            result matches Ok(out) ==> self.goes(Direction::Forward, coord, out),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse(&self, coord: Xyzt) -> (result: Result<Xyzt, TransformError>)
        ensures
            result matches Ok(out) ==> self.goes(Direction::Inverse, coord, out),
    {
        unimplemented!()
    }
}

struct Pipeline {
    steps: u8,
}

impl Pipeline {
    uninterp spec fn goes(self, way: Direction, before: Xyzt, after: Xyzt) -> bool;

    #[verifier::external_body]
    fn map_batch(&self, coords: &mut [Xyzt], way: Direction, failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && old(failed)@[i] is None && (#[trigger] final(failed)@[i]) is None ==>
                self.goes(way, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn map(&self, coord: Xyzt, way: Direction) -> (result: Result<Xyzt, TransformError>)
        ensures
            result matches Ok(out) ==> self.goes(way, coord, out),
    {
        unimplemented!()
    }
}

enum Body {
    Native(Operation),
    Iso(Pipeline),
    Single,
}

struct Proj {
    body: Body,
}

spec fn asked<C: Coord<F>, F: CoordinateType>(point: C, coord: Xyzt) -> bool {
    coord == flat(point.first().value(), point.second().value())
}

spec fn stored<C: Coord<F>, F: CoordinateType>(coord: Xyzt, point: C) -> bool {
    point == C::of(F::nearest(coord.x), F::nearest(coord.y))
}

impl Proj {
    spec fn maps(self, way: Direction, before: Xyzt, after: Xyzt) -> bool {
        match self.body {
            Body::Native(operation) => operation.goes(way, before, after),
            Body::Iso(pipeline) => pipeline.goes(way, before, after),
            Body::Single => false,
        }
    }

    spec fn converts<C: Coord<F>, F: CoordinateType>(self, way: Direction, before: C, given: Xyzt) -> bool {
        self.maps(way, flat(before.first().value(), before.second().value()), given)
    }

    spec fn answers<C: Coord<F>, F: CoordinateType>(self, way: Direction, before: C, after: C) -> bool {
        exists|given: Xyzt| #[trigger] self.converts::<C, F>(way, before, given) && stored::<C, F>(given, after)
    }

    #[verifier::external_body]
    fn facade_error(error: TransformError, report: Report) -> ProjError {
        unimplemented!()
    }

    // verus-mirror:start proj_fill_array
    pub(crate) fn fill_array<'a, C, F>(
        &self,
        points: &'a mut [C],
        way: Direction,
    // prod: ) -> Result<&'a mut [C], ProjError>
    ) -> (result: Result<&'a mut [C], ProjError>) // verus
    where
        C: Coord<F>,
        F: CoordinateType,
    // verus-begin
        requires
            old(points)@.len() <= usize::MAX,
        ensures
            result matches Ok(filled) ==> {
                &&& filled@.len() == old(points)@.len()
                &&& forall|i: int| 0 <= i < filled@.len() ==>
                    self.answers::<C, F>(way, #[trigger] old(points)@[i], filled@[i])
            },
    // verus-end
    {
        let ghost all = points@; // verus
        if points.is_empty() {
            return Ok(points);
        }
        if matches!(self.body, Body::Single) {
            return Err(ProjError::NotATransform);
        }
        // prod: for point in &*points {
        for point in points.iter() { // verus
            point.x().into_f64()?;
            point.y().into_f64()?;
        }
        if points.len() < SMALL_BATCH {
            return self.fill_small(points, way);
        }
        // One block of `Xyzt` is alive at a time and the results go straight back into the
        // slice. A block with a failing point is not written back and ends the call, so a slice
        // that fails early does not go on to download grids or choose candidates for every
        // later point.
        let mut block = Vec::with_capacity(FILL_CHUNK.min(points.len()));
        // prod: let mut failed = Vec::with_capacity(block.capacity());
        let mut failed = Vec::with_capacity(FILL_CHUNK.min(points.len())); // verus
        let mut narrowing = None;
        // prod: for window in points.chunks_mut(FILL_CHUNK) {
        // verus-begin
        let ghost mut settled = Seq::<C>::empty();
        let mut left = &mut *points;
        let ghost ended = final(left)@;
        while left.len() > 0
            invariant
                settled.len() <= all.len(),
                left@ == all.skip(settled.len() as int),
                ended == settled + final(left)@,
                !(self.body is Single),
                narrowing is None ==> forall|i: int| 0 <= i < settled.len() ==>
                    self.answers::<C, F>(way, #[trigger] all[i], settled[i]),
            decreases left@.len(),
        {
            let size = if left.len() < FILL_CHUNK { left.len() } else { FILL_CHUNK };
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
                    forall|i: int| 0 <= i < it.index() ==> asked::<C, F>(before[i], #[trigger] block@[i]),
            {
                assert(*point == before[it.index()]);
            // verus-end
                block.push(Xyzt::xy(point.x().into_f64()?, point.y().into_f64()?));
            }
            let ghost request = block@; // verus
            failed.clear();
            failed.resize(block.len(), None);
            match &self.body {
                Body::Native(op) => match way {
                    Direction::Forward => op.forward_batch(&mut block, &mut failed),
                    Direction::Inverse => op.inverse_batch(&mut block, &mut failed),
                },
                Body::Iso(pipeline) => pipeline.map_batch(&mut block, way, &mut failed),
                Body::Single => {}
            }
            // The first failing point of the block, as the points one at a time would report it.
            let ghost errors = failed@; // verus
            // prod: if let Some(error) = failed.drain(..).flatten().next() {
            if let Some(error) = first_of(&mut failed) { // verus
                return Err(Self::facade_error(error, Report::Conversion));
            }
            // A value that does not fit the type of the slice leaves its point as it was and is
            // reported once every block has been transformed, after any transform error.
            // prod: for (point, coord) in window.iter_mut().zip(&block) {
            // verus-begin
            let ghost wrong = narrowing is Some;
            let points_mut = window.iter_mut();
            let ghost points_left = points_mut.remaining();
            for (point, coord) in it: points_mut.zip(block.iter())
                invariant
                    block@.len() >= before.len(),
                    it.seq().len() == before.len(),
                    forall|i: int| 0 <= i < before.len() ==>
                        (#[trigger] it.seq()[i]).0 == points_left[i] && *it.seq()[i].0 == before[i]
                            && *it.seq()[i].1 == block@[i],
                    wrong ==> narrowing is Some,
                    narrowing is None ==> forall|i: int| 0 <= i < it.index() ==>
                        stored::<C, F>(block@[i], *final(#[trigger] points_left[i])),
            {
                assert(*it.seq()[it.index()].0 == before[it.index()]);
            // verus-end
                match (F::from_f64(coord.x), F::from_f64(coord.y)) {
                    (Ok(x), Ok(y)) => *point = C::from_xy(x, y),
                    (Err(error), _) | (_, Err(error)) => {
                        // prod: narrowing.get_or_insert(error);
                        if narrowing.is_none() { narrowing = Some(error); } // verus
                    }
                }
            }
            // verus-begin
            proof {
                let done = settled.len() as int;
                if narrowing is None {
                    assert forall|i: int| 0 <= i < done + size implies
                        self.answers::<C, F>(way, #[trigger] all[i], (settled + window@)[i]) by {
                        if i >= done {
                            let j = i - done;
                            assert(before[j] == all[i]);
                            assert(*final(points_left[j]) == window@[j]);
                            assert(errors[j] is None);
                            assert(asked::<C, F>(before[j], request[j]));
                            assert(self.maps(way, request[j], block@[j]));
                            assert(self.converts::<C, F>(way, all[i], block@[j]));
                            assert(stored::<C, F>(block@[j], *final(points_left[j])));
                        }
                    }
                }
                settled = settled + window@;
            }
            left = next;
            // verus-end
        }
        assert(points@ == settled); // verus
        match narrowing {
            Some(error) => Err(error),
            None => Ok(points),
        }
    }
    // verus-mirror:end proj_fill_array

    // verus-mirror:start proj_fill_small
    fn fill_small<'a, C, F>(
        &self,
        points: &'a mut [C],
        way: Direction,
    // prod: ) -> Result<&'a mut [C], ProjError>
    ) -> (result: Result<&'a mut [C], ProjError>) // verus
    where
        C: Coord<F>,
        F: CoordinateType,
    // verus-begin
        requires
            old(points)@.len() <= usize::MAX,
            old(points)@.len() < SMALL_BATCH,
        ensures
            result matches Ok(filled) ==> {
                &&& filled@.len() == old(points)@.len()
                &&& forall|i: int| 0 <= i < filled@.len() ==>
                    self.answers::<C, F>(way, #[trigger] old(points)@[i], filled@[i])
            },
    // verus-end
    {
        let ghost all = points@; // verus
        let mut done = [Xyzt::xy(0.0, 0.0); SMALL_BATCH];
        // prod: for (slot, point) in done.iter_mut().zip(&*points) {
        // verus-begin
        let ghost before = points@;
        let slots = done.iter_mut();
        let ghost slots_left = slots.remaining();
        for (slot, point) in it: slots.zip(points.iter())
            invariant
                points@ == before,
                it.seq().len() == before.len(),
                forall|i: int| 0 <= i < before.len() ==>
                    (#[trigger] it.seq()[i]).0 == slots_left[i] && *it.seq()[i].1 == before[i],
                forall|i: int| 0 <= i < it.index() ==>
                    self.converts::<C, F>(way, before[i], *final(#[trigger] slots_left[i])),
        {
            assert(*it.seq()[it.index()].1 == before[it.index()]);
        // verus-end
            let coord = Xyzt::xy(point.x().into_f64()?, point.y().into_f64()?);
            *slot = match &self.body {
                Body::Native(op) => match way {
                    Direction::Forward => op.forward(coord),
                    Direction::Inverse => op.inverse(coord),
                },
                Body::Iso(pipeline) => pipeline.map(coord, way),
                Body::Single => return Err(ProjError::NotATransform),
            }
            .map_err(|error| Self::facade_error(error, Report::Conversion))?;
        }
        // verus-begin
        proof {
            assert forall|i: int| 0 <= i < before.len() implies self.converts::<C, F>(way, before[i], #[trigger] done@[i]) by {
                assert(*final(slots_left[i]) == done@[i]);
            }
        }
        // verus-end
        let mut narrowing = None;
        // prod: for (point, coord) in points.iter_mut().zip(&done) {
        // verus-begin
        let ghost wrong = narrowing is Some;
        let points_mut = points.iter_mut();
        let ghost points_left = points_mut.remaining();
        for (point, coord) in it: points_mut.zip(done.iter())
            invariant
                done@.len() >= before.len(),
                it.seq().len() == before.len(),
                forall|i: int| 0 <= i < before.len() ==>
                    (#[trigger] it.seq()[i]).0 == points_left[i] && *it.seq()[i].0 == before[i]
                        && *it.seq()[i].1 == done@[i],
                wrong ==> narrowing is Some,
                narrowing is None ==> forall|i: int| 0 <= i < it.index() ==>
                    stored::<C, F>(done@[i], *final(#[trigger] points_left[i])),
        {
            assert(*it.seq()[it.index()].0 == before[it.index()]);
        // verus-end
            match (F::from_f64(coord.x), F::from_f64(coord.y)) {
                (Ok(x), Ok(y)) => *point = C::from_xy(x, y),
                (Err(error), _) | (_, Err(error)) => {
                    // prod: narrowing.get_or_insert(error);
                    if narrowing.is_none() { narrowing = Some(error); } // verus
                }
            }
        }
        // verus-begin
        proof {
            if narrowing is None {
                assert forall|i: int| 0 <= i < points@.len() implies
                    self.answers::<C, F>(way, #[trigger] all[i], points@[i]) by {
                    assert(*final(points_left[i]) == points@[i]);
                    assert(self.converts::<C, F>(way, before[i], done@[i]));
                }
            }
        }
        // verus-end
        match narrowing {
            Some(error) => Err(error),
            None => Ok(points),
        }
    }
    // verus-mirror:end proj_fill_small
}

} // verus!

fn main() {}
