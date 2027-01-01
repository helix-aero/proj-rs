use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone, Copy, PartialEq)]
enum IoKind {
    Any,
    Angular,
    Other,
}

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
}

struct Inner {
    code: u32,
}

struct PipelineStack {
    code: u32,
}

impl PipelineStack {
    fn new() -> Self {
        Self { code: 0 }
    }
}

impl Inner {
    #[verifier::external_body]
    fn inverse_in_pipeline(&self, coord: Coord, stack: &mut PipelineStack) -> Result<Coord, u32> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn forward_in_pipeline(&self, coord: Coord, stack: &mut PipelineStack) -> Result<Coord, u32> {
        unimplemented!()
    }
}

struct PipeStep {
    name: String,
    inverted: bool,
    omit_fwd: bool,
    omit_inv: bool,
    inner: Inner,
}

enum Gate {
    Pass,
    Logged(&'static str),
    Silent,
}

#[verifier::external_body]
fn gate(coord: Coord) -> Gate {
    unimplemented!()
}

#[verifier::external_body]
fn skips_prepare(name: &str) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn message(name: &String, text: &str) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn kinds_of(steps: &[PipeStep]) -> (units: Vec<(IoKind, IoKind)>)
    ensures
        units@.len() == steps@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn lefts_of(units: Vec<(IoKind, IoKind)>) -> (lefts: Vec<IoKind>)
    ensures
        lefts@.len() == units@.len(),
{
    units.into_iter().map(|unit| unit.0).collect()
}

fn places(steps: &[PipeStep], inverse_chain: bool) -> (order: Vec<usize>)
    ensures
        forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < steps@.len(),
{
    let mut order = Vec::new();
    for at in 0..steps.len()
        invariant
            forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < steps@.len(),
    {
        let index = if inverse_chain { steps.len() - 1 - at } else { at };
        let kept = if inverse_chain { !steps[index].omit_inv } else { !steps[index].omit_fwd };
        if kept {
            order.push(index);
        }
    }
    order
}

// verus-mirror:start failure_resolved_lefts
// prod: fn resolved_lefts(steps: &[PipeStep]) -> Vec<IoKind> {
// verus-begin
#[verifier::loop_isolation(false)]
fn resolved_lefts(steps: &[PipeStep]) -> (result: Vec<IoKind>)
    requires
        steps@.len() <= isize::MAX,
    ensures
        result@.len() == steps@.len(),
{
// verus-end
    // prod: let mut units: Vec<(IoKind, IoKind)> = steps
    // prod: .iter()
    // prod: .map(|step| (step.inner.input_kind(), step.inner.output_kind()))
    // prod: .collect();
    let mut units: Vec<(IoKind, IoKind)> = kinds_of(steps); // verus
    let left = |unit: (IoKind, IoKind), inverted: bool| if inverted { unit.1 } else { unit.0 };
    let right = |unit: (IoKind, IoKind), inverted: bool| if inverted { unit.0 } else { unit.1 };
    let whatever = |unit: (IoKind, IoKind)| unit.0 == IoKind::Any && unit.1 == IoKind::Any;
    // prod: for index in (0..steps.len().saturating_sub(1)).rev() {
    // verus-begin
    let pairs = if steps.len() > 0 { steps.len() - 1 } else { 0 };
    for down in 0..pairs
        invariant
            units@.len() == steps@.len() <= isize::MAX,
            pairs == if steps@.len() > 0 { steps@.len() - 1 } else { 0 },
    {
        let index = pairs - 1 - down;
    // verus-end
        if whatever(units[index]) {
            let next = units[index + 1];
            let (next_left, next_right) = (
                left(next, steps[index + 1].inverted),
                right(next, steps[index + 1].inverted),
            );
            if next_left != next_right || next_left != IoKind::Any {
                units[index] = (next_left, next_left);
            }
        }
    }
    for index in 1..steps.len()
        // verus-begin
        invariant
            units@.len() == steps@.len() <= isize::MAX,
        // verus-end
    {
        if whatever(units[index]) {
            let previous = units[index - 1];
            let (previous_left, previous_right) = (
                left(previous, steps[index - 1].inverted),
                right(previous, steps[index - 1].inverted),
            );
            if previous_left != previous_right || previous_right != IoKind::Any {
                units[index] = (previous_right, previous_right);
            }
        }
    }
    // prod: units.into_iter().map(|unit| unit.0).collect()
    lefts_of(units) // verus
}
// verus-mirror:end failure_resolved_lefts

// verus-mirror:start failure_pipeline
// prod: pub(super) fn pipeline_failure(
// prod: steps: &[PipeStep],
// prod: coord: Coord,
// prod: inverse_chain: bool,
// prod: ) -> Option<String> {
// verus-begin
fn pipeline_failure(
    steps: &[PipeStep],
    coord: Coord,
    inverse_chain: bool,
) -> (result: Option<String>)
    requires
        steps@.len() <= isize::MAX,
{
// verus-end
    let lefts = resolved_lefts(steps);
    // prod: let order: Vec<usize> = if inverse_chain {
    // prod: (0..steps.len())
    // prod: .rev()
    // prod: .filter(|index| !steps[*index].omit_inv)
    // prod: .collect()
    // prod: } else {
    // prod: (0..steps.len())
    // prod: .filter(|index| !steps[*index].omit_fwd)
    // prod: .collect()
    // prod: };
    let order: Vec<usize> = places(steps, inverse_chain); // verus
    let mut stack = PipelineStack::new();
    let mut coord = coord;
    // prod: for index in order {
    // verus-begin
    for at in 0..order.len()
        invariant
            lefts@.len() == steps@.len(),
            forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < steps@.len(),
    {
        let index = order[at];
    // verus-end
        let step = &steps[index];
        let inverse = step.inverted != inverse_chain;
        if !inverse && !skips_prepare(&step.name) && lefts[index] == IoKind::Angular {
            match gate(coord) {
                Gate::Pass => {}
                // prod: Gate::Logged(text) => return Some(format!("{}: {text}", step.name)),
                Gate::Logged(text) => return Some(message(&step.name, text)), // verus
                Gate::Silent => return None,
            }
        }
        coord = if inverse {
            step.inner.inverse_in_pipeline(coord, &mut stack)
        } else {
            step.inner.forward_in_pipeline(coord, &mut stack)
        }
        .ok()?;
    }
    None
}
// verus-mirror:end failure_pipeline

} // verus!

fn main() {}
