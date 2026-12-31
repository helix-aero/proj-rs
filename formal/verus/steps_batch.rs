use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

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
enum TransformError {
    OutsideGrid,
}

spec fn left_alone(
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    told: Option<TransformError>,
) -> bool {
    held is Some && after == before && told == held
}

spec fn told_as(
    result: Result<Coord, TransformError>,
    before: Coord,
    after: Coord,
    told: Option<TransformError>,
) -> bool {
    match result {
        Ok(out) => after == out && told is None,
        Err(error) => after == before && told == Some(error),
    }
}

struct Step {
    kind: u8,
}

impl Step {
    uninterp spec fn gives(self, inverse: bool, coord: Coord, result: Result<Coord, TransformError>) -> bool;

    #[verifier::external_body]
    fn forward(&self, coord: Coord) -> (result: Result<Coord, TransformError>)
        ensures
            self.gives(false, coord, result),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse(&self, coord: Coord) -> (result: Result<Coord, TransformError>)
        ensures
            self.gives(true, coord, result),
    {
        unimplemented!()
    }

    // verus-mirror:start step_forward_batch
    // prod: fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> stepped(
                *self,
                false,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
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
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==>
                    *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                        && *final(it.seq()[j].1) == ended[j],
                forall|j: int| 0 <= j < it.index() ==>
                    stepped(*self, false, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
        {
            assert(*it.seq()[it.index()].0 == points[it.index()]);
        // verus-end
            if failed.is_none() {
                match self.forward(*coord) {
                    Ok(out) => *coord = out,
                    Err(error) => *failed = Some(error),
                }
            }
        }
    }
    // verus-mirror:end step_forward_batch

    // verus-mirror:start step_inverse_batch
    // prod: fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> stepped(
                *self,
                true,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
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
                it.seq().len() == points.len(),
                forall|j: int| 0 <= j < points.len() ==>
                    *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                        && *final(it.seq()[j].1) == ended[j],
                forall|j: int| 0 <= j < it.index() ==>
                    stepped(*self, true, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
        {
            assert(*it.seq()[it.index()].0 == points[it.index()]);
        // verus-end
            if failed.is_none() {
                match self.inverse(*coord) {
                    Ok(out) => *coord = out,
                    Err(error) => *failed = Some(error),
                }
            }
        }
    }
    // verus-mirror:end step_inverse_batch
}

spec fn stepped(
    step: Step,
    inverse: bool,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    told: Option<TransformError>,
) -> bool {
    left_alone(before, held, after, told) || held is None && exists|result: Result<Coord, TransformError>|
        #[trigger] step.gives(inverse, before, result) && told_as(result, before, after, told)
}

struct Exec {
    step: u8,
}

uninterp spec fn alone(plan: Seq<Exec>, before: Coord, after: Coord) -> bool;

mod plan {
    use super::*;

    #[verifier::external_body]
    pub(crate) fn run_batch(plan: &[Exec], coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && (#[trigger] final(failed)@[i]) is None ==>
                old(failed)@[i] is None && alone(plan@, old(coords)@[i], final(coords)@[i]),
    {
        unimplemented!()
    }
}

struct Pipeline {
    forward_plan: Vec<Exec>,
    inverse_plan: Vec<Exec>,
    uses_stack: bool,
    batch_stack_forward: bool,
    batch_stack_inverse: bool,
}

impl Pipeline {
    uninterp spec fn gives(self, inverse: bool, coord: Coord, result: Result<Coord, TransformError>) -> bool;

    spec fn answered(
        self,
        inverse: bool,
        before: Coord,
        held: Option<TransformError>,
        after: Coord,
        told: Option<TransformError>,
    ) -> bool {
        let (plan, batch) = if inverse {
            (self.inverse_plan@, self.batch_stack_inverse)
        } else {
            (self.forward_plan@, self.batch_stack_forward)
        };
        if self.uses_stack && !batch {
            left_alone(before, held, after, told) || held is None && exists|result: Result<Coord, TransformError>|
                #[trigger] self.gives(inverse, before, result) && told_as(result, before, after, told)
        } else {
            told is None ==> held is None && alone(plan, before, after)
        }
    }

    #[verifier::external_body]
    fn forward(&self, coord: Coord) -> (result: Result<Coord, TransformError>)
        ensures
            self.gives(false, coord, result),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse(&self, coord: Coord) -> (result: Result<Coord, TransformError>)
        ensures
            self.gives(true, coord, result),
    {
        unimplemented!()
    }

    // verus-mirror:start pipeline_forward_batch
    // prod: fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> self.answered(
                false,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        if self.uses_stack && !self.batch_stack_forward {
            // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
            // verus-begin
            let points_mut = coords.iter_mut();
            let ghost points_left = points_mut.remaining();
            let ghost ended = final(failed)@;
            for (coord, failed) in it: points_mut.zip(failed)
                invariant
                self.uses_stack && !self.batch_stack_forward,
                    it.seq().len() == points.len(),
                    forall|j: int| 0 <= j < points.len() ==>
                        *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                            && *final(it.seq()[j].1) == ended[j],
                    forall|j: int| 0 <= j < it.index() ==>
                        self.answered(false, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
            {
                assert(*it.seq()[it.index()].0 == points[it.index()]);
            // verus-end
                if failed.is_none() {
                    match self.forward(*coord) {
                        Ok(out) => *coord = out,
                        Err(error) => *failed = Some(error),
                    }
                }
            }
            // verus-begin
            proof {
                assert forall|j: int| 0 <= j < points.len() implies
                    self.answered(false, #[trigger] points[j], held[j], coords@[j], ended[j]) by {
                    assert(*final(points_left[j]) == coords@[j]);
                }
            }
            // verus-end
            return;
        }
        plan::run_batch(&self.forward_plan, coords, failed);
    }
    // verus-mirror:end pipeline_forward_batch

    // verus-mirror:start pipeline_inverse_batch
    // prod: fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> self.answered(
                true,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        if self.uses_stack && !self.batch_stack_inverse {
            // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
            // verus-begin
            let points_mut = coords.iter_mut();
            let ghost points_left = points_mut.remaining();
            let ghost ended = final(failed)@;
            for (coord, failed) in it: points_mut.zip(failed)
                invariant
                self.uses_stack && !self.batch_stack_inverse,
                    it.seq().len() == points.len(),
                    forall|j: int| 0 <= j < points.len() ==>
                        *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                            && *final(it.seq()[j].1) == ended[j],
                    forall|j: int| 0 <= j < it.index() ==>
                        self.answered(true, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
            {
                assert(*it.seq()[it.index()].0 == points[it.index()]);
            // verus-end
                if failed.is_none() {
                    match self.inverse(*coord) {
                        Ok(out) => *coord = out,
                        Err(error) => *failed = Some(error),
                    }
                }
            }
            // verus-begin
            proof {
                assert forall|j: int| 0 <= j < points.len() implies
                    self.answered(true, #[trigger] points[j], held[j], coords@[j], ended[j]) by {
                    assert(*final(points_left[j]) == coords@[j]);
                }
            }
            // verus-end
            return;
        }
        plan::run_batch(&self.inverse_plan, coords, failed);
    }
    // verus-mirror:end pipeline_inverse_batch
}

#[derive(Clone, Copy)]
enum Sense {
    Forward,
    Inverse,
}

struct Frame {
    to_meter: f64,
    fr_meter: f64,
}

mod helmert_batch {
    use super::*;

    #[derive(Clone, Copy)]
    pub(crate) struct Fixed {
        scale: f64,
    }

    pub(crate) uninterp spec fn fixed_answer(
        fixed: Fixed,
        forward: bool,
        to_meter: f64,
        fr_meter: f64,
        before: Coord,
        after: Coord,
    ) -> bool;

    #[verifier::external_body]
    pub(crate) fn run(
        fixed: Fixed,
        forward: bool,
        to_meter: f64,
        fr_meter: f64,
        coords: &mut [Coord],
        failed: &[Option<TransformError>],
    )
        requires
            failed@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> if failed@[i] is None {
                fixed_answer(fixed, forward, to_meter, fr_meter, old(coords)@[i], #[trigger] final(coords)@[i])
            } else {
                final(coords)@[i] == old(coords)@[i]
            },
    {
        unimplemented!()
    }
}

struct EpochShift {
    frame: Frame,
    fixed: Option<helmert_batch::Fixed>,
}

impl EpochShift {
    uninterp spec fn applied(self, sense: Sense, coord: Coord) -> Coord;

    spec fn shifted(
        self,
        inverse: bool,
        before: Coord,
        held: Option<TransformError>,
        after: Coord,
        told: Option<TransformError>,
    ) -> bool {
        &&& told == held
        &&& if held is Some {
            after == before
        } else {
            match self.fixed {
                Some(fixed) => helmert_batch::fixed_answer(
                    fixed,
                    !inverse,
                    self.frame.to_meter,
                    self.frame.fr_meter,
                    before,
                    after,
                ),
                None => after == self.applied(if inverse { Sense::Inverse } else { Sense::Forward }, before),
            }
        }
    }

    #[verifier::external_body]
    fn apply(&self, coord: Coord, sense: Sense) -> (out: Coord)
        ensures
            out == self.applied(sense, coord),
    {
        unimplemented!()
    }

    // verus-mirror:start epoch_forward_batch
    // prod: fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> self.shifted(
                false,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        match self.fixed {
            Some(fixed) => {
                let frame = &self.frame;
                helmert_batch::run(fixed, true, frame.to_meter, frame.fr_meter, coords, failed);
            }
            None => {
                // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
                // verus-begin
                let points_mut = coords.iter_mut();
                let ghost points_left = points_mut.remaining();
                let ghost ended = final(failed)@;
                for (coord, failed) in it: points_mut.zip(failed)
                    invariant
                        self.fixed is None,
                        it.seq().len() == points.len(),
                        forall|j: int| 0 <= j < points.len() ==>
                            *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                                && *final(it.seq()[j].1) == ended[j],
                        forall|j: int| 0 <= j < it.index() ==>
                            self.shifted(false, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
                {
                    assert(*it.seq()[it.index()].0 == points[it.index()]);
                // verus-end
                    if failed.is_none() {
                        *coord = self.apply(*coord, Sense::Forward);
                    }
                }
            }
        }
    }
    // verus-mirror:end epoch_forward_batch

    // verus-mirror:start epoch_inverse_batch
    // prod: fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
    // verus-begin
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() ==> self.shifted(
                true,
                #[trigger] old(coords)@[i],
                old(failed)@[i],
                final(coords)@[i],
                final(failed)@[i],
            ),
    {
        let ghost points = coords@;
        let ghost held = failed@;
    // verus-end
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        match self.fixed {
            Some(fixed) => {
                let frame = &self.frame;
                helmert_batch::run(fixed, false, frame.to_meter, frame.fr_meter, coords, failed);
            }
            None => {
                // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
                // verus-begin
                let points_mut = coords.iter_mut();
                let ghost points_left = points_mut.remaining();
                let ghost ended = final(failed)@;
                for (coord, failed) in it: points_mut.zip(failed)
                    invariant
                        self.fixed is None,
                        it.seq().len() == points.len(),
                        forall|j: int| 0 <= j < points.len() ==>
                            *(#[trigger] it.seq()[j]).0 == points[j] && *it.seq()[j].1 == held[j] && it.seq()[j].0 == points_left[j]
                                && *final(it.seq()[j].1) == ended[j],
                        forall|j: int| 0 <= j < it.index() ==>
                            self.shifted(true, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
                {
                    assert(*it.seq()[it.index()].0 == points[it.index()]);
                // verus-end
                    if failed.is_none() {
                        *coord = self.apply(*coord, Sense::Inverse);
                    }
                }
            }
        }
    }
    // verus-mirror:end epoch_inverse_batch
}

#[verifier::prophetic]
spec fn called<S: Fn(Coord) -> Result<Coord, TransformError>>(
    step: S,
    before: Coord,
    held: Option<TransformError>,
    after: Coord,
    told: Option<TransformError>,
) -> bool {
    left_alone(before, held, after, told) || held is None && exists|result: Result<Coord, TransformError>|
        #[trigger] call_ensures(step, (before,), result) && told_as(result, before, after, told)
}

// verus-mirror:start legacy_one_by_one
fn one_by_one(
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
    step: impl Fn(Coord) -> Result<Coord, TransformError>,
// prod: ) {
// verus-begin
)
    requires
        old(failed)@.len() == old(coords)@.len(),
        forall|point: Coord| #[trigger] call_requires(step, (point,)),
    ensures
        final(coords)@.len() == old(coords)@.len(),
        final(failed)@.len() == old(coords)@.len(),
        forall|i: int| 0 <= i < old(coords)@.len() ==>
            called(step, #[trigger] old(coords)@[i], old(failed)@[i], final(coords)@[i], final(failed)@[i]),
{
    let ghost points = coords@;
    let ghost held = failed@;
// verus-end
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
                called(step, points[j], held[j], *final(#[trigger] points_left[j]), ended[j]),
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
// verus-mirror:end legacy_one_by_one

} // verus!

fn main() {}
