use vstd::prelude::*;

verus! {

global size_of usize == 8;

struct Crs {
    code: u32,
}

uninterp spec fn same(left: Crs, right: Crs) -> bool;

struct Conversion {
    source: Option<Crs>,
    target: Option<Crs>,
}

enum CoordinateOperation {
    Conversion(Conversion),
    Transformation(u32),
}

uninterp spec fn start_of(operation: CoordinateOperation) -> Option<Crs>;

uninterp spec fn end_of(operation: CoordinateOperation) -> Option<Crs>;

struct ConcatenatedStep {
    operation: CoordinateOperation,
    reverse: bool,
}

impl ConcatenatedStep {
    fn operation(&self) -> (operation: &CoordinateOperation)
        ensures
            *operation == self.operation,
    {
        &self.operation
    }
}

impl CoordinateOperation {
    #[verifier::external_body]
    fn inverse(&self) -> Self {
        unimplemented!()
    }
}

#[verifier::external_body]
fn copied(crs: &Crs) -> (copy: Crs)
    ensures
        copy == *crs,
{
    unimplemented!()
}

#[verifier::external_body]
fn same_registered_crs(left: &Crs, right: &Crs) -> (result: bool)
    ensures
        result == same(*left, *right),
{
    unimplemented!()
}

#[verifier::external_body]
fn owned_endpoints(step: &ConcatenatedStep) -> (ends: Option<(Crs, Crs)>)
    ensures
        ends == match (start_of(step.operation), end_of(step.operation)) {
            (Some(start), Some(end)) => Some((start, end)),
            _ => None,
        },
{
    unimplemented!()
}

#[verifier::external_body]
fn end_of_step(step: &ConcatenatedStep) -> (end: Option<Crs>)
    ensures
        end == end_of(step.operation),
{
    unimplemented!()
}

#[verifier::external_body]
fn geographic_geocentric_link(from: &Crs, to: &Crs) -> (link: Option<Conversion>)
    ensures
        link matches Some(conversion) ==> end_of(CoordinateOperation::Conversion(conversion)) == Some(*to),
{
    unimplemented!()
}

spec fn meets(steps: Seq<ConcatenatedStep>, index: int) -> bool {
    &&& 0 < index < steps.len()
    &&& end_of(steps[index - 1].operation) matches Some(previous) && start_of(steps[index].operation) matches Some(start)
        && end_of(steps[index].operation) matches Some(end) && (same(start, previous) || same(end, previous))
}

// verus-mirror:start steps_link_geocentric
// prod: fn link_geographic_geocentric(steps: &mut Vec<ConcatenatedStep>, source: &Crs) {
// verus-begin
fn link_geographic_geocentric(steps: &mut Vec<ConcatenatedStep>, source: &Crs)
    requires
        old(steps)@.len() < isize::MAX / 2,
        forall|crs: Crs| #[trigger] same(crs, crs),
{
// verus-end
    let mut index = 0;
    while index < steps.len()
        // verus-begin
        invariant
            forall|crs: Crs| #[trigger] same(crs, crs),
            index <= steps@.len(),
            steps@.len() - index <= old(steps)@.len() < isize::MAX / 2,
            index + (if meets(steps@, index as int) { 0int } else { 1 }) + 2 * (steps@.len() - index) <= isize::MAX - 2,
            index <= 2 * (old(steps)@.len() - (steps@.len() - index)) + (if meets(steps@, index as int) { 1int } else { 0 }),
        decreases 2 * (steps@.len() - index) + (if meets(steps@, index as int) { 0int } else { 1 }),
        // verus-end
    {
        if matches!(steps[index].operation(), CoordinateOperation::Conversion(_)) {
            index += 1;
            continue;
        }
        let Some((step_source, step_target)) = owned_endpoints(&steps[index]) else {
            index += 1;
            continue;
        };
        let Some(previous) = (if index == 0 {
            // prod: Some(source.clone())
            Some(copied(source)) // verus
        } else {
            // prod: step_endpoints(&steps[index - 1]).1.cloned()
            end_of_step(&steps[index - 1]) // verus
        }) else {
            index += 1;
            continue;
        };
        if same_registered_crs(&step_source, &previous) {
            index += 1;
            continue;
        }
        if same_registered_crs(&step_target, &previous) {
            steps[index].operation = steps[index].operation.inverse();
            index += 1;
            continue;
        }
        // prod: let bridge = geographic_geocentric_link(&previous, &step_source)
        // prod: .or_else(|| geographic_geocentric_link(&previous, &step_target));
        // verus-begin
        let bridge = match geographic_geocentric_link(&previous, &step_source) {
            Some(bridge) => Some(bridge),
            None => geographic_geocentric_link(&previous, &step_target),
        };
        let ghost found = steps@;
        // verus-end
        if let Some(bridge) = bridge {
            steps.insert(
                index,
                ConcatenatedStep {
                    operation: CoordinateOperation::Conversion(bridge),
                    reverse: false,
                },
            );
            index += 1;
            proof { assert(steps@[index as int] == found[index - 1]); } // verus
            continue;
        }
        index += 1;
    }
}
// verus-mirror:end steps_link_geocentric

} // verus!

fn main() {}
