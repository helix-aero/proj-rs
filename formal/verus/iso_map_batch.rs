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

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Inverse,
}

#[derive(Clone, Copy)]
enum TransformError {
    OutsideGrid,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Lead {
    LatOrNorthing,
    LonOrEasting,
}

#[derive(Clone, Copy)]
enum HeightAxis {
    Up,
    Down,
}

impl HeightAxis {
    uninterp spec fn applied(self, z: f64) -> f64;

    #[verifier::external_body]
    fn apply(self, z: f64) -> (out: f64)
        ensures
            out == self.applied(z),
    {
        unimplemented!()
    }
}

#[derive(Clone, Copy)]
struct Side {
    lead: Lead,
    height: HeightAxis,
}

impl Side {
    spec fn ordered(self, coord: Coord) -> Coord {
        let swapped = self.lead == Lead::LatOrNorthing;
        Coord {
            x: if swapped { coord.y } else { coord.x },
            y: if swapped { coord.x } else { coord.y },
            z: self.height.applied(coord.z),
            t: coord.t,
        }
    }

    // verus-mirror:start iso_in_pipeline_order
    // prod: fn in_pipeline_order(self, coord: Coord) -> Coord {
    // verus-begin
    fn in_pipeline_order(self, coord: Coord) -> (out: Coord)
        ensures
            out == self.ordered(coord),
    {
    // verus-end
        let z = self.height.apply(coord.z);
        match self.lead {
            Lead::LatOrNorthing => Coord {
                x: coord.y,
                y: coord.x,
                z,
                t: coord.t,
            },
            Lead::LonOrEasting => Coord { z, ..coord },
        }
    }
    // verus-mirror:end iso_in_pipeline_order
}

struct Operation {
    steps: u8,
}

impl Operation {
    uninterp spec fn goes(self, way: Direction, before: Coord, after: Coord) -> bool;

    #[verifier::external_body]
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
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
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>])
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
    Single(Operation),
    Alternatives(Alternatives),
}

#[derive(Clone, Copy)]
struct Times {
    point: Option<f64>,
}

struct IsoPipeline {
    route: Route,
    source: Side,
    target: Side,
    times: Option<Times>,
}

impl IsoPipeline {
    uninterp spec fn by_map(self, way: Direction, before: Coord, after: Coord) -> bool;

    uninterp spec fn year(self, way: Direction) -> Option<f64>;

    spec fn dated(self, coord: Coord) -> Coord {
        match self.times {
            Some(Times { point: Some(t) }) => Coord { t, ..coord },
            _ => coord,
        }
    }

    spec fn timed(self, way: Direction, coord: Coord) -> Coord {
        match self.year(way) {
            Some(t) => Coord { t, ..coord },
            None => coord,
        }
    }

    spec fn ends(self, way: Direction) -> (Side, Side) {
        match way {
            Direction::Forward => (self.source, self.target),
            Direction::Inverse => (self.target, self.source),
        }
    }

    spec fn maps(self, way: Direction, before: Coord, after: Coord) -> bool {
        match self.route {
            Route::Single(operation) => {
                let (from, to) = self.ends(way);
                exists|given: Coord| #[trigger] operation.goes(way, from.ordered(self.dated(before)), given)
                    && after == self.timed(way, to.ordered(given))
            },
            Route::Alternatives(_) => self.by_map(way, before, after),
        }
    }

    #[verifier::external_body]
    fn at_epoch(&self, coord: Coord) -> (out: Coord)
        ensures
            out == self.dated(coord),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn normalized_time(&self, way: Direction) -> (year: Option<f64>)
        ensures
            year == self.year(way),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn map(&self, coord: Coord, way: Direction) -> (result: Result<Coord, TransformError>)
        ensures
            result matches Ok(out) ==> self.by_map(way, coord, out),
    {
        unimplemented!()
    }

    // verus-mirror:start iso_map_batch
    // prod: pub(crate) fn map_batch(
    // verus-begin
    #[verifier::loop_isolation(false)]
    fn map_batch(
    // verus-end
        &self,
        coords: &mut [Coord],
        way: Direction,
        failed: &mut [Option<TransformError>],
    // prod: ) {
    // verus-begin
    )
        requires
            old(failed)@.len() == old(coords)@.len(),
        ensures
            final(coords)@.len() == old(coords)@.len(),
            final(failed)@.len() == old(coords)@.len(),
            forall|i: int| 0 <= i < old(coords)@.len() && old(failed)@[i] is None && (#[trigger] final(failed)@[i]) is None ==>
                self.maps(way, old(coords)@[i], final(coords)@[i]),
    {
        let ghost all = coords@;
        let ghost count = coords@.len() as int;
        let ghost refused = failed@;
        let ghost ended = final(coords)@;
        let ghost told = final(failed)@;
    // verus-end
        match &self.route {
            Route::Single(operation) => {
                let (from, to) = match way {
                    Direction::Forward => (self.source, self.target),
                    Direction::Inverse => (self.target, self.source),
                };
                if self.times.is_some() {
                    // prod: for coord in coords.iter_mut() {
                    // verus-begin
                    let ghost step1 = coords@;
                    let slots = coords.iter_mut();
                    let ghost slots_left = slots.remaining();
                    for coord in it: slots
                        invariant
                            it.seq() == slots_left,
                            slots_left.len() == step1.len(),
                            forall|i: int| 0 <= i < step1.len() ==> *(#[trigger] slots_left[i]) == step1[i],
                            forall|i: int| 0 <= i < it.index() ==> *final(#[trigger] slots_left[i]) == self.dated(step1[i]),
                    {
                        assert(*slots_left[it.index()] == step1[it.index()]);
                    // verus-end
                        *coord = self.at_epoch(*coord);
                    }
                }
                // prod: for coord in coords.iter_mut() {
                // verus-begin
                let ghost step2 = coords@;
                let slots = coords.iter_mut();
                let ghost slots_left = slots.remaining();
                for coord in it: slots
                    invariant
                        it.seq() == slots_left,
                        slots_left.len() == step2.len(),
                        forall|i: int| 0 <= i < step2.len() ==> *(#[trigger] slots_left[i]) == step2[i],
                        forall|i: int| 0 <= i < it.index() ==> *final(#[trigger] slots_left[i]) == from.ordered(step2[i]),
                {
                    assert(*slots_left[it.index()] == step2[it.index()]);
                // verus-end
                    *coord = from.in_pipeline_order(*coord);
                }
                // verus-begin
                let ghost asked = coords@;
                proof {
                    assert forall|i: int| 0 <= i < count implies
                        #[trigger] asked[i] == from.ordered(self.dated(all[i])) by {
                        assert(*final(slots_left[i]) == asked[i]);
                    }
                }
                // verus-end
                match way {
                    Direction::Forward => operation.forward_batch(coords, failed),
                    Direction::Inverse => operation.inverse_batch(coords, failed),
                }
                // prod: for coord in coords.iter_mut() {
                // verus-begin
                let ghost step3 = coords@;
                let slots = coords.iter_mut();
                let ghost slots_left = slots.remaining();
                for coord in it: slots
                    invariant
                        it.seq() == slots_left,
                        slots_left.len() == step3.len(),
                        forall|i: int| 0 <= i < step3.len() ==> *(#[trigger] slots_left[i]) == step3[i],
                        forall|i: int| 0 <= i < it.index() ==> *final(#[trigger] slots_left[i]) == to.ordered(step3[i]),
                {
                    assert(*slots_left[it.index()] == step3[it.index()]);
                // verus-end
                    *coord = to.in_pipeline_order(*coord);
                }
                // verus-begin
                let ghost given = step3;
                proof {
                    assert forall|i: int| 0 <= i < count implies #[trigger] coords@[i] == to.ordered(given[i]) by {
                        assert(*final(slots_left[i]) == coords@[i]);
                    }
                }
                let ghost ordered = coords@;
                // verus-end
                if let Some(time) = self.normalized_time(way) {
                    // prod: for coord in coords.iter_mut() {
                    // verus-begin
                    let ghost step4 = coords@;
                    let slots = coords.iter_mut();
                    let ghost slots_left = slots.remaining();
                    for coord in it: slots
                        invariant
                            it.seq() == slots_left,
                            slots_left.len() == step4.len(),
                            forall|i: int| 0 <= i < step4.len() ==> *(#[trigger] slots_left[i]) == step4[i],
                            forall|i: int| 0 <= i < it.index() ==> *final(#[trigger] slots_left[i]) == (Coord { t: time, ..step4[i] }),
                    {
                        assert(*slots_left[it.index()] == step4[it.index()]);
                    // verus-end
                        coord.t = time;
                    }
                    // verus-begin
                    proof {
                        assert forall|i: int| 0 <= i < count implies
                            #[trigger] coords@[i] == (Coord { t: time, ..ordered[i] }) by {
                            assert(*final(slots_left[i]) == coords@[i]);
                        }
                    }
                    // verus-end
                }
                // verus-begin
                proof {
                    assert forall|i: int| 0 <= i < count && refused[i] is None && (#[trigger] failed@[i]) is None implies
                        self.maps(way, all[i], coords@[i]) by {
                        assert(operation.goes(way, asked[i], given[i]));
                        assert(coords@[i] == self.timed(way, ordered[i]));
                    }
                }
                // verus-end
            }
            Route::Alternatives(_) => {
                // prod: for (coord, failed) in coords.iter_mut().zip(failed) {
                // verus-begin
                let slots = coords.iter_mut();
                let ghost slots_left = slots.remaining();
                let marks = failed.iter_mut();
                let ghost marks_left = marks.remaining();
                for (coord, failed) in it: slots.zip(marks)
                    invariant
                        it.seq().len() == count,
                        slots_left.len() == count,
                        marks_left.len() == count,
                        forall|i: int| 0 <= i < count ==>
                            (#[trigger] it.seq()[i]).0 == slots_left[i] && it.seq()[i].1 == marks_left[i]
                                && *slots_left[i] == all[i] && *marks_left[i] == refused[i],
                        forall|i: int| 0 <= i < it.index() && refused[i] is None
                            && *final(#[trigger] marks_left[i]) is None ==>
                            self.maps(way, all[i], *final(slots_left[i])),
                {
                    assert(it.seq()[it.index()].0 == slots_left[it.index()]);
                // verus-end
                    if failed.is_none() {
                        match self.map(*coord, way) {
                            Ok(out) => *coord = out,
                            Err(error) => *failed = Some(error),
                        }
                    }
                }
                // verus-begin
                proof {
                    assert forall|i: int| 0 <= i < count && refused[i] is None && (#[trigger] told[i]) is None implies
                        self.maps(way, all[i], ended[i]) by {
                        assert(*final(slots_left[i]) == ended[i]);
                        assert(*final(marks_left[i]) == told[i]);
                    }
                }
                // verus-end
            }
        }
    }
    // verus-mirror:end iso_map_batch
}

} // verus!

fn main() {}
