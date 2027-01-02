use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone)]
struct Projected {
    code: u32,
}

#[derive(Clone)]
enum Crs {
    Projected(Projected),
    Other(u32),
}

struct Conversion {
    code: u32,
}

enum CoordinateOperation {
    Conversion(Conversion),
    Transformation(u32),
    Concatenated(u32),
}

impl CoordinateOperation {
    #[verifier::external_body]
    fn copied(&self) -> Self {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse(&self) -> Self {
        unimplemented!()
    }

    #[verifier::external_body]
    fn name(&self) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn source_crs(&self) -> Option<&Crs> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn target_crs(&self) -> Option<&Crs> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn is_equivalent_to(&self, other: &Self) -> bool {
        unimplemented!()
    }
}

struct ConcatenatedStep {
    operation: CoordinateOperation,
}

#[verifier::external_body]
fn copied(crs: Option<&Crs>) -> Option<Crs> {
    crs.cloned()
}

#[verifier::external_body]
fn is_geographic_crs(crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn set_operation_crss(operation: &mut CoordinateOperation, source: Crs, target: Crs) {
    unimplemented!()
}

#[verifier::external_body]
fn are_more_or_less_equivalent(left: &Crs, right: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn starts_away_from(step: &ConcatenatedStep, crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn ends_away_from(step: &ConcatenatedStep, crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn link_geographic_geocentric(steps: &mut Vec<ConcatenatedStep>, source: &Crs) {
    unimplemented!()
}

#[verifier::external_body]
fn assign_missing_conversion_crs(steps: &mut Vec<ConcatenatedStep>, source: &Crs, target: &Crs) {
    unimplemented!()
}

#[verifier::external_body]
fn fix_axis_order_ends(source: &Crs, target: &Crs, steps: &mut [ConcatenatedStep])
    ensures
        final(steps)@.len() == old(steps)@.len(),
{
    unimplemented!()
}

uninterp spec fn cut_at(text: String, place: int) -> bool;

#[verifier::external_body]
fn find_to(text: &String) -> (found: Option<usize>)
    ensures
        found matches Some(at) ==> cut_at(*text, at as int) && cut_at(*text, at + 4) && at + 4 <= isize::MAX,
{
    text.find(" to ")
}

#[verifier::external_body]
fn from_place(text: &String, place: usize) -> &str
    requires
        cut_at(*text, place as int),
{
    &text[place..]
}

#[verifier::external_body]
fn up_to(text: &String, place: usize) -> &str
    requires
        cut_at(*text, place as int),
{
    &text[..place]
}

#[verifier::external_body]
fn holds(text: &str, part: &str) -> bool {
    text.contains(part)
}

// verus-mirror:start steps_fix_intermediate
// prod: fn fix_intermediate_conversion(steps: &mut [ConcatenatedStep], index: usize) {
// verus-begin
fn fix_intermediate_conversion(steps: &mut [ConcatenatedStep], index: usize)
    requires
        1 <= index,
        index + 1 < old(steps)@.len() <= isize::MAX,
    ensures
        final(steps)@.len() == old(steps)@.len(),
{
// verus-end
    if !matches!(steps[index].operation, CoordinateOperation::Conversion(_)) {
        return;
    }
    let (Some(left), Some(right)) = (
        // prod: steps[index - 1].operation.target_crs().cloned(),
        copied(steps[index - 1].operation.target_crs()), // verus
        // prod: steps[index + 1].operation.source_crs().cloned(),
        copied(steps[index + 1].operation.source_crs()), // verus
    ) else {
        return;
    };
    if matches!(left, Crs::Projected(_)) && is_geographic_crs(&right) {
        steps[index].operation = steps[index].operation.inverse();
        set_operation_crss(&mut steps[index].operation, left, right);
        return;
    }
    set_operation_crss(&mut steps[index].operation, left.clone(), right);

    // prod: let name = steps[index].operation.name().to_owned();
    let name = steps[index].operation.name(); // verus
    // prod: let next_name = steps[index + 1].operation.name().to_owned();
    let next_name = steps[index + 1].operation.name(); // verus
    // prod: let (Some(to), Some(next_to)) = (name.find(" to "), next_name.find(" to ")) else {
    let (Some(to), Some(next_to)) = (find_to(&name), find_to(&next_name)) else { // verus
        return;
    };
    // prod: let conversion_to = &name[to + " to ".len()..];
    let conversion_to = from_place(&name, to + 4); // verus
    // prod: let next_from = &next_name[..next_to];
    let next_from = up_to(&next_name, next_to); // verus
    // prod: let next_to_name = &next_name[next_to + " to ".len()..];
    let next_to_name = from_place(&next_name, next_to + 4); // verus
    // prod: if !next_to_name.contains(conversion_to)
    // prod: || next_from.contains(conversion_to)
    if !holds(next_to_name, conversion_to) || holds(next_from, conversion_to) // verus
        || steps[index + 1].operation.source_crs().is_none()
    {
        return;
    }
    steps[index + 1].operation = steps[index + 1].operation.inverse();
    // prod: if let Some(next_source) = steps[index + 1].operation.source_crs().cloned() {
    if let Some(next_source) = copied(steps[index + 1].operation.source_crs()) { // verus
        set_operation_crss(&mut steps[index].operation, left, next_source);
    }
}
// verus-mirror:end steps_fix_intermediate

// verus-mirror:start steps_fix_direction
// prod: pub(crate) fn fix_transformation_direction(
// prod: source: &Crs,
// prod: steps: &mut [ConcatenatedStep],
// prod: index: usize,
// prod: ) {
// verus-begin
fn fix_transformation_direction(
    source: &Crs,
    steps: &mut [ConcatenatedStep],
    index: usize,
)
    requires
        index < old(steps)@.len(),
    ensures
        final(steps)@.len() == old(steps)@.len(),
{
// verus-end
    let (Some(step_source), Some(step_target)) = (
        // prod: steps[index].operation.source_crs().cloned(),
        copied(steps[index].operation.source_crs()), // verus
        // prod: steps[index].operation.target_crs().cloned(),
        copied(steps[index].operation.target_crs()), // verus
    ) else {
        return;
    };
    let previous = if index == 0 {
        Some(source.clone())
    } else {
        // prod: steps[index - 1].operation.target_crs().cloned()
        copied(steps[index - 1].operation.target_crs()) // verus
    };
    let Some(previous) = previous else {
        return;
    };
    if are_more_or_less_equivalent(&step_source, &previous) {
        return;
    }
    if are_more_or_less_equivalent(&step_target, &previous) {
        steps[index].operation = steps[index].operation.inverse();
    }
}
// verus-mirror:end steps_fix_direction

// verus-mirror:start steps_fix_unspecified
// prod: fn fix_unspecified_step_directions(steps: &mut Vec<ConcatenatedStep>, source: &Crs, target: &Crs) {
// verus-begin
fn fix_unspecified_step_directions(steps: &mut Vec<ConcatenatedStep>, source: &Crs, target: &Crs)
    requires
        old(steps)@.len() <= isize::MAX,
{
// verus-end
    if steps.len() < 2 {
        return;
    }
    // prod: let reverse_first = matches!(
    // prod: step_endpoints(&steps[0]),
    // prod: (Some(step_source), Some(step_target))
    // prod: if !same_registered_crs(step_source, source) && same_registered_crs(step_target, source)
    // prod: );
    let reverse_first = starts_away_from(&steps[0], source); // verus
    if reverse_first {
        steps[0].operation = steps[0].operation.inverse();
    }
    let last = steps.len() - 1;
    // prod: let reverse_last = matches!(
    // prod: step_endpoints(&steps[last]),
    // prod: (Some(step_source), Some(step_target))
    // prod: if !same_registered_crs(step_target, target) && same_registered_crs(step_source, target)
    // prod: );
    let reverse_last = ends_away_from(&steps[last], target); // verus
    if reverse_last {
        steps[last].operation = steps[last].operation.inverse();
    }
    link_geographic_geocentric(steps, source);
    assign_missing_conversion_crs(steps, source, target);
}
// verus-mirror:end steps_fix_unspecified

fn fix_steps(source: &Crs, target: &Crs, steps: &mut [ConcatenatedStep])
    requires
        0 < old(steps)@.len() <= isize::MAX,
{
    // verus-mirror:start steps_fix_places
    let last = steps.len() - 1;
    for index in 0..steps.len()
        // verus-begin
        invariant
            steps@.len() == old(steps)@.len() <= isize::MAX,
            last == steps@.len() - 1,
        // verus-end
    {
        if matches!(
            steps[index].operation,
            CoordinateOperation::Transformation(_)
        ) {
            fix_transformation_direction(source, steps, index);
            continue;
        }
        if index != 0 && index != last {
            fix_intermediate_conversion(steps, index);
            continue;
        }
        // prod: let next_source = steps
        // prod: .get(index + 1)
        // prod: .and_then(|step| step.operation.source_crs())
        // prod: .cloned();
        let next_source = match steps.get(index + 1) { Some(step) => copied(step.operation.source_crs()), None => None }; // verus
        // prod: let next_target = steps
        // prod: .get(index + 1)
        // prod: .and_then(|step| step.operation.target_crs())
        // prod: .cloned();
        let next_target = match steps.get(index + 1) { Some(step) => copied(step.operation.target_crs()), None => None }; // verus
        // prod: let previous_target = index
        // prod: .checked_sub(1)
        // prod: .and_then(|previous| steps[previous].operation.target_crs())
        // prod: .cloned();
        let previous_target = if index > 0 { let previous = index - 1; copied(steps[previous].operation.target_crs()) } else { None }; // verus
        // verus-mirror:end steps_fix_places
        let operation = &mut steps[index].operation;
        set_step_ends(operation, source, target, next_source, next_target, previous_target);
    }
}

#[verifier::external_body]
fn set_step_ends(
    operation: &mut CoordinateOperation,
    source: &Crs,
    target: &Crs,
    next_source: Option<Crs>,
    next_target: Option<Crs>,
    previous_target: Option<Crs>,
) {
    unimplemented!()
}

struct Cell {
    text: String,
}

impl Cell {
    #[verifier::external_body]
    fn empty(&self) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn text(&self) -> String {
        unimplemented!()
    }
}

struct Measure {
    value: f64,
    unit: u32,
}

enum ParameterValue {
    Measure(Measure),
}

struct Parameter {
    name: String,
    code_space: String,
    code: String,
    value: ParameterValue,
}

struct FactoryError {
    code: u32,
}

#[verifier::external_body]
fn normalize_measure(code: &String, value: &String) -> Result<(f64, String), FactoryError> {
    unimplemented!()
}

struct AuthorityFactory {
    code: u32,
}

impl AuthorityFactory {
    #[verifier::external_body]
    fn child(&self, authority: &String) -> AuthorityFactory {
        unimplemented!()
    }

    #[verifier::external_body]
    fn create_unit_of_measure(&self, code: &String) -> Result<u32, FactoryError> {
        unimplemented!()
    }

    // verus-mirror:start factory_parameter_block
    // prod: fn parameter_block(
    // prod: &self,
    // prod: row: &[Cell],
    // prod: start: usize,
    // prod: count: usize,
    // prod: ) -> Result<Vec<Parameter>, FactoryError> {
    // verus-begin
    fn parameter_block(
        &self,
        row: &[Cell],
        start: usize,
        count: usize,
    ) -> (result: Result<Vec<Parameter>, FactoryError>)
        requires
            start + 6 * count <= row@.len() <= isize::MAX,
    {
    // verus-end
        let mut parameters = Vec::new();
        for index in 0..count
            // verus-begin
            invariant
                start + 6 * count <= row@.len() <= isize::MAX,
            // verus-end
        {
            let base = start + index * 6;
            if row[base].empty() {
                break;
            }
            let (value, unit_code) =
                normalize_measure(&row[base + 5].text(), &row[base + 3].text())?;
            let unit = self
                .child(&row[base + 4].text())
                .create_unit_of_measure(&unit_code)?;
            parameters.push(Parameter {
                name: row[base + 2].text(),
                code_space: row[base].text(),
                code: row[base + 1].text(),
                value: ParameterValue::Measure(Measure { value, unit }),
            });
        }
        Ok(parameters)
    }
    // verus-mirror:end factory_parameter_block
}

#[verifier::external_body]
fn slots_of(operations: Vec<CoordinateOperation>) -> (slots: Vec<Option<CoordinateOperation>>)
    ensures
        slots@.len() == operations@.len(),
{
    operations.into_iter().map(Some).collect()
}

#[verifier::external_body]
fn copy_of(slot: &Option<CoordinateOperation>) -> Option<CoordinateOperation> {
    unimplemented!()
}

#[verifier::external_body]
fn keep(result: &mut Vec<CoordinateOperation>, operation: Option<CoordinateOperation>) {
    result.extend(operation)
}

struct CoordinateOperationContext {
    code: u32,
}

struct SortExtents {
    code: u32,
}

struct Filtered {
    operations: Vec<CoordinateOperation>,
    contains_area_without_grid: bool,
}

#[verifier::external_body]
fn filtered_indices(
    operations: &Vec<CoordinateOperation>,
    context: &CoordinateOperationContext,
    extents: &SortExtents,
) -> (kept: (Vec<usize>, bool))
    ensures
        forall|i: int| 0 <= i < kept.0@.len() ==> (#[trigger] kept.0@[i]) < operations@.len(),
{
    unimplemented!()
}

spec fn uses_of(kept: Seq<usize>, place: int, from: int) -> int
    decreases kept.len() - from,
{
    if from >= kept.len() { 0 } else { uses_of(kept, place, from + 1) + if kept[from] == place { 1int } else { 0 } }
}

spec fn before(kept: Seq<usize>, place: int, upto: int) -> int
    decreases upto,
{
    if upto <= 0 { 0 } else { before(kept, place, upto - 1) + if kept[upto - 1] == place { 1int } else { 0 } }
}

proof fn split(kept: Seq<usize>, place: int, at: int)
    requires
        0 <= at <= kept.len(),
    ensures
        before(kept, place, at) + uses_of(kept, place, at) == before(kept, place, kept.len() as int),
        0 <= before(kept, place, at) <= at,
        0 <= uses_of(kept, place, at),
    decreases kept.len() - at,
{
    if at < kept.len() {
        split(kept, place, at + 1);
        split_bound(kept, place, at);
    } else {
        split_bound(kept, place, at);
    }
}

proof fn split_bound(kept: Seq<usize>, place: int, at: int)
    requires
        0 <= at <= kept.len(),
    ensures
        0 <= before(kept, place, at) <= at,
    decreases at,
{
    if at > 0 {
        split_bound(kept, place, at - 1);
    }
}

// verus-mirror:start factory_filter_and_sort
// prod: fn filter_and_sort(
// prod: operations: Vec<CoordinateOperation>,
// prod: context: &CoordinateOperationContext,
// prod: extents: &SortExtents,
// prod: ) -> Filtered {
// verus-begin
fn filter_and_sort(
    operations: Vec<CoordinateOperation>,
    context: &CoordinateOperationContext,
    extents: &SortExtents,
) -> (result: Filtered)
{
// verus-end
    let (kept, contains_area_without_grid) = filtered_indices(&operations, context, extents);
    // An operation kept once is moved, not cloned: a clone of each candidate next to the
    // original doubles the peak.
    let mut uses = vec![0_usize; operations.len()];
    // prod: for &index in &kept {
    // verus-begin
    let ghost held = kept@;
    for at in 0..kept.len()
        invariant
            kept@ == held,
            uses@.len() == operations@.len(),
            forall|i: int| 0 <= i < held.len() ==> (#[trigger] held[i]) < operations@.len(),
            forall|place: int| 0 <= place < uses@.len() ==> #[trigger] uses@[place] == before(held, place, at as int),
            held.len() <= usize::MAX,
    {
        let index = kept[at];
        proof { split_bound(held, index as int, at as int); }
    // verus-end
        uses[index] += 1;
    }
    // prod: let mut slots: Vec<Option<CoordinateOperation>> = operations.into_iter().map(Some).collect();
    let mut slots = slots_of(operations); // verus
    let mut result = Vec::with_capacity(kept.len());
    // prod: for index in kept {
    // verus-begin
    proof {
        assert forall|place: int| 0 <= place < uses@.len() implies #[trigger] uses@[place] == uses_of(held, place, 0) by {
            split(held, place, 0);
        }
    }
    for at in 0..kept.len()
        invariant
            kept@ == held,
            uses@.len() == slots@.len(),
            forall|i: int| 0 <= i < held.len() ==> (#[trigger] held[i]) < slots@.len(),
            forall|place: int| 0 <= place < uses@.len() ==> #[trigger] uses@[place] == uses_of(held, place, at as int),
    {
        let index = kept[at];
        proof { split(held, index as int, at + 1); }
    // verus-end
        uses[index] -= 1;
        let operation = if uses[index] == 0 {
            slots[index].take()
        } else {
            // prod: slots[index].clone()
            copy_of(&slots[index]) // verus
        };
        // prod: result.extend(operation);
        keep(&mut result, operation); // verus
    }
    Filtered {
        operations: result,
        contains_area_without_grid,
    }
}
// verus-mirror:end factory_filter_and_sort

#[verifier::external_body]
fn first_places(count: usize) -> (places: Vec<usize>)
    ensures
        places@.len() == count,
        forall|i: int| 0 <= i < count ==> #[trigger] places@[i] == i,
{
    (0..count).collect()
}

#[verifier::external_body]
fn take_two(places: &mut Vec<usize>, at: usize)
    requires
        at + 2 <= old(places)@.len(),
    ensures
        final(places)@ == old(places)@.subrange(0, at as int) + old(places)@.subrange(at + 2, old(places)@.len() as int),
{
    places.drain(at..at + 2);
}

#[verifier::external_body]
fn starts_where_it_ends(left: Option<&Crs>, right: Option<&Crs>) -> bool {
    unimplemented!()
}

// verus-mirror:start derived_remove_inverse
// prod: pub(super) fn remove_consecutive_inverse(
// prod: steps: Vec<CoordinateOperation>,
// prod: ) -> Vec<CoordinateOperation> {
// verus-begin
fn remove_consecutive_inverse(
    steps: Vec<CoordinateOperation>,
) -> (result: Vec<CoordinateOperation>)
    requires
        steps@.len() <= isize::MAX,
{
// verus-end
    if steps.len() <= 2 {
        return steps;
    }
    // prod: let mut indices: Vec<usize> = (0..steps.len()).collect();
    let mut indices: Vec<usize> = first_places(steps.len()); // verus
    loop
        // verus-begin
        invariant
            indices@.len() <= steps@.len() <= isize::MAX,
            forall|i: int| 0 <= i < indices@.len() ==> (#[trigger] indices@[i]) < steps@.len(),
        decreases indices@.len(),
        // verus-end
    {
        let ghost length = indices@.len(); // verus
        let mut changed = false;
        // prod: for position in 0..indices.len().saturating_sub(1) {
        // verus-begin
        let pairs = if indices.len() > 0 { indices.len() - 1 } else { 0 };
        for position in 0..pairs
            invariant_except_break
                !changed,
                length == indices@.len(),
            invariant
                pairs == if length > 0 { length - 1 } else { 0 },
                length <= steps@.len() <= isize::MAX,
                forall|i: int| 0 <= i < indices@.len() ==> (#[trigger] indices@[i]) < steps@.len(),
            ensures
                indices@.len() <= length,
                changed ==> indices@.len() < length,
                forall|i: int| 0 <= i < indices@.len() ==> (#[trigger] indices@[i]) < steps@.len(),
        {
        // verus-end
            let (left, right) = (&steps[indices[position]], &steps[indices[position + 1]]);
            let cancels = left.is_equivalent_to(&right.inverse())
                // prod: && matches!(
                // prod: (left.source_crs(), right.target_crs()),
                // prod: (Some(source), Some(target))
                // prod: if source.is_equivalent_to_with(target, Equivalence::Equivalent)
                // prod: );
                && starts_where_it_ends(left.source_crs(), right.target_crs()); // verus
            if cancels {
                // prod: indices.drain(position..position + 2);
                take_two(&mut indices, position); // verus
                changed = true;
                break;
            }
        }
        if !changed || indices.len() <= 2 {
            break;
        }
    }
    if indices.len() == steps.len() {
        return steps;
    }
    // prod: indices
    // prod: .into_iter()
    // prod: .map(|index| steps[index].clone())
    // prod: .collect()
    // verus-begin
    let mut kept = Vec::new();
    for at in 0..indices.len()
        invariant
            forall|i: int| 0 <= i < indices@.len() ==> (#[trigger] indices@[i]) < steps@.len(),
    {
        let index = indices[at];
        kept.push(steps[index].copied());
    }
    kept
    // verus-end
}
// verus-mirror:end derived_remove_inverse

struct ParamMap {
    wkt1_name: Option<&'static str>,
}

#[verifier::external_body]
fn is_empty(text: &String) -> bool {
    text.is_empty()
}

#[verifier::external_body]
fn none_of<'a>(count: usize) -> (chosen: Vec<Option<&'a ParamMap>>)
    ensures
        chosen@.len() == count,
{
    vec![None; count]
}

#[verifier::external_body]
fn is_named(param: &ParamMap, name: &String) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_like(param: &ParamMap, name: &String) -> bool {
    unimplemented!()
}

fn place_of(params: &[ParamMap], name: &String) -> (hit: Option<usize>)
    ensures
        hit matches Some(hit) ==> hit < params@.len(),
{
    for slot in 0..params.len() {
        if is_named(&params[slot], name) {
            return Some(slot);
        }
    }
    None
}

fn free_place_of(params: &[ParamMap], used: &Vec<bool>, name: &String) -> (hit: Option<usize>)
    requires
        used@.len() == params@.len(),
    ensures
        hit matches Some(hit) ==> hit < params@.len(),
{
    for slot in 0..params.len()
        invariant
            used@.len() == params@.len(),
    {
        if !used[slot] && is_like(&params[slot], name) {
            return Some(slot);
        }
    }
    None
}

// verus-mirror:start wkt_bind_parameters
// prod: fn bind_wkt1_parameters<'a>(
// prod: method_params: Option<&'a [super::parammap::ParamMap]>,
// prod: parameters: &[Parameter],
// prod: ) -> Vec<Option<&'a super::parammap::ParamMap>> {
// verus-begin
fn bind_wkt1_parameters<'a>(
    method_params: Option<&'a [ParamMap]>,
    parameters: &[Parameter],
) -> (result: Vec<Option<&'a ParamMap>>)
{
// verus-end
    let Some(params) = method_params else {
        // prod: return vec![None; parameters.len()];
        return none_of(parameters.len()); // verus
    };
    // prod: let mut chosen = vec![None; parameters.len()];
    let mut chosen = none_of(parameters.len()); // verus
    let mut used = vec![false; params.len()];
    // prod: for (index, parameter) in parameters.iter().enumerate() {
    // verus-begin
    for index in 0..parameters.len()
        invariant
            chosen@.len() == parameters@.len(),
            used@.len() == params@.len(),
    {
        let parameter = &parameters[index];
    // verus-end
        // prod: if !parameter.code.is_empty() {
        if !is_empty(&parameter.code) { // verus
            continue;
        }
        // prod: let Some(hit) = params.iter().position(|param| {
        // prod: param
        // prod: .wkt1_name
        // prod: .is_some_and(|wkt1| super::equiv::equivalent_name(wkt1, &parameter.name))
        // prod: }) else {
        let Some(hit) = place_of(params, &parameter.name) else { // verus
            continue;
        };
        if used[hit] {
            continue;
        }
        used[hit] = true;
        chosen[index] = Some(&params[hit]);
    }
    // prod: for (index, parameter) in parameters.iter().enumerate() {
    // verus-begin
    for index in 0..parameters.len()
        invariant
            chosen@.len() == parameters@.len(),
            used@.len() == params@.len(),
    {
        let parameter = &parameters[index];
    // verus-end
        // prod: if chosen[index].is_some() || !parameter.code.is_empty() {
        if chosen[index].is_some() || !is_empty(&parameter.code) { // verus
            continue;
        }
        // prod: let Some(hit) = params.iter().enumerate().position(|(slot, param)| {
        // prod: !used[slot]
        // prod: && param.wkt1_name.is_some_and(|wkt1| {
        // prod: super::equiv::are_equivalent_parameters(wkt1, &parameter.name)
        // prod: })
        // prod: }) else {
        let Some(hit) = free_place_of(params, &used, &parameter.name) else { // verus
            continue;
        };
        used[hit] = true;
        chosen[index] = Some(&params[hit]);
    }
    chosen
}
// verus-mirror:end wkt_bind_parameters

struct ObjectDomain {
    code: u32,
}

#[verifier::external_body]
fn strict_kept(
    operations: &[CoordinateOperation],
    context: &CoordinateOperationContext,
    extent1: Option<&ObjectDomain>,
    extent2: Option<&ObjectDomain>,
) -> (kept: Vec<usize>)
    ensures
        forall|i: int| 0 <= i < kept@.len() ==> (#[trigger] kept@[i]) < operations@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn is_exact(operation: &CoordinateOperation) -> bool {
    unimplemented!()
}

// verus-mirror:start factory_perfect_accuracy
// prod: fn has_perfect_accuracy_result(
// prod: operations: &[CoordinateOperation],
// prod: context: &CoordinateOperationContext,
// prod: extent1: Option<&ObjectDomain>,
// prod: extent2: Option<&ObjectDomain>,
// prod: ) -> bool {
// verus-begin
fn has_perfect_accuracy_result(
    operations: &[CoordinateOperation],
    context: &CoordinateOperationContext,
    extent1: Option<&ObjectDomain>,
    extent2: Option<&ObjectDomain>,
) -> (result: bool)
{
// verus-end
    // prod: let mut strict = context.clone();
    // prod: strict.spatial_criterion = SpatialCriterion::StrictContainment;
    // prod: let extents = SortExtents::new(&strict, extent1.cloned(), extent2.cloned());
    // prod: filtered_indices(operations, &strict, &extents)
    // prod: .0
    // prod: .into_iter()
    // prod: .any(|index| get_accuracy(&operations[index]) == 0.0)
    // verus-begin
    let kept = strict_kept(operations, context, extent1, extent2);
    for at in 0..kept.len()
        invariant
            forall|i: int| 0 <= i < kept@.len() ==> (#[trigger] kept@[i]) < operations@.len(),
    {
        if is_exact(&operations[kept[at]]) {
            return true;
        }
    }
    false
    // verus-end
}
// verus-mirror:end factory_perfect_accuracy

} // verus!

fn main() {}
