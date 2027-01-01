use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks ](slice: &[T]) -> (parts: (&[[T; N]], &[T]))
    requires
        N > 0,
    ensures
        parts.0@.len() == slice@.len() / N as nat,
;

pub assume_specification[ <f64>::from_le_bytes ](bytes: [u8; 8]) -> f64
;

pub assume_specification[ <f32>::from_le_bytes ](bytes: [u8; 4]) -> f32
;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Precision {
    Float64,
    DoubleFloat,
}

const POINT: usize = 16;

#[verifier::external_body]
fn wide(value: f32) -> f64 {
    f64::from(value)
}

// verus-mirror:start gpu_decode
// prod: pub(crate) fn decode(precision: Precision, bytes: &[u8; POINT]) -> [f64; 2] {
// verus-begin
fn decode(precision: Precision, bytes: &[u8; POINT]) -> (result: [f64; 2])
{
// verus-end
    // prod: let (words, _) = bytes.as_chunks::<4>();
    let (words, _) = bytes.as_slice().as_chunks::<4>(); // verus
    match precision {
        Precision::Float64 => {
            // prod: let (doubles, _) = bytes.as_chunks::<8>();
            let (doubles, _) = bytes.as_slice().as_chunks::<8>(); // verus
            [
                f64::from_le_bytes(doubles[0]),
                f64::from_le_bytes(doubles[1]),
            ]
        }
        Precision::DoubleFloat => {
            // prod: let part = |at: usize| f64::from(f32::from_le_bytes(words[at]));
            // verus-begin
            let part = |at: usize| -> f64
                requires at < 4, words@.len() == 4,
                { wide(f32::from_le_bytes(words[at])) };
            // verus-end
            [part(0) + part(1), part(2) + part(3)]
        }
    }
}
// verus-mirror:end gpu_decode

#[verifier::external_body]
fn first_line(precision: Precision, name: &str, value: f64) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn add_line(out: &mut String, precision: Precision, name: &str, var: &str, value: f64) {
    unimplemented!()
}

// verus-mirror:start shader_horner
// prod: fn horner(precision: Precision, name: &str, coefficients: &[f64], var: &str) -> String {
// verus-begin
fn horner(precision: Precision, name: &str, coefficients: &[f64], var: &str) -> (result: String)
    requires
        coefficients@.len() > 0,
{
// verus-end
    let last = coefficients.len() - 1;
    // prod: let mut out = format!(
    // prod: "    var {name} = {};\n",
    // prod: konst(precision, coefficients[last])
    // prod: );
    let mut out = first_line(precision, name, coefficients[last]); // verus
    // prod: for j in (0..last).rev() {
    // verus-begin
    for down in 0..last
        invariant
            last == coefficients@.len() - 1,
    {
        let j = last - 1 - down;
    // verus-end
        // prod: out += &format!(
        // prod: "    {name} = ad(ml({name}, {var}), {});\n",
        // prod: konst(precision, coefficients[j])
        // prod: );
        add_line(&mut out, precision, name, var, coefficients[j]); // verus
    }
    out
}
// verus-mirror:end shader_horner

struct Measure {
    value: f64,
}

enum ParameterValue {
    Measure(Measure),
    Other(u32),
}

struct Parameter {
    value: ParameterValue,
    code: u32,
}

impl Parameter {
    fn value(&self) -> &ParameterValue {
        &self.value
    }

    fn epsg_code(&self) -> u32 {
        self.code
    }
}

impl Measure {
    #[verifier::external_body]
    fn si_value(&self) -> f64 {
        unimplemented!()
    }
}

#[verifier::external_body]
fn rotation(sign: f64, value: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn all_found(found: &[bool]) -> bool {
    found.iter().all(|value| *value)
}

// verus-mirror:start bound_towgs84_slot
// prod: fn towgs84_slot(parameter: &Parameter) -> Option<usize> {
// verus-begin
fn towgs84_slot(parameter: &Parameter) -> (result: Option<usize>)
    ensures
        result matches Some(slot) ==> slot < 7,
{
// verus-end
    match parameter.epsg_code() {
        8605 => Some(0),
        8606 => Some(1),
        8607 => Some(2),
        8608 => Some(3),
        8609 => Some(4),
        8610 => Some(5),
        8611 => Some(6),
        _ => None,
    }
}
// verus-mirror:end bound_towgs84_slot

fn towgs84_table(parameters: &Vec<Parameter>, seven: bool, rotation_sign: f64) -> Option<[f64; 7]> {
    // verus-mirror:start bound_towgs84_table
    let mut params = [0.0_f64; 7];
    let mut found = [false; 7];
    // prod: for parameter in self.parameters() {
    // verus-begin
    for at in 0..parameters.len() {
        let parameter = &parameters[at];
    // verus-end
        let ParameterValue::Measure(measure) = parameter.value() else {
            continue;
        };
        let Some(slot) = towgs84_slot(parameter) else {
            continue;
        };
        if slot >= 3 && !seven {
            continue;
        }
        params[slot] = match slot {
            0..=2 => measure.si_value(),
            // prod: 3..=5 => fix_negative_zero(rotation_sign * (measure.si_value() / (PI / 648_000.0))),
            3..=5 => rotation(rotation_sign, measure.si_value()), // verus
            _ => measure.si_value() / 1e-6,
        };
        found[slot] = true;
    }
    // prod: let translations = found[..3].iter().all(|value| *value);
    let translations = all_found(&found[..3]); // verus
    // prod: let complete = translations && (!seven || found[3..].iter().all(|value| *value));
    let complete = translations && (!seven || all_found(&found[3..])); // verus
    // verus-mirror:end bound_towgs84_table
    if complete { Some(params) } else { None }
}

struct OperationParameter {
    code: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Equivalence {
    Strict,
    Equivalent,
}

#[verifier::external_body]
fn alike(left: &OperationParameter, right: &OperationParameter, criterion: Equivalence) -> bool {
    unimplemented!()
}

fn free_twin(others: &[OperationParameter], used: &Vec<bool>, parameter: &OperationParameter, criterion: Equivalence) -> (found: Option<usize>)
    requires
        used@.len() == others@.len(),
    ensures
        found matches Some(index) ==> index < others@.len(),
{
    for index in 0..others.len()
        invariant
            used@.len() == others@.len(),
    {
        if !used[index] && alike(parameter, &others[index], criterion) {
            return Some(index);
        }
    }
    None
}

// verus-mirror:start method_equivalent
fn each_parameter_is_in(
    left: &[OperationParameter],
    right: &[OperationParameter],
    criterion: Equivalence,
) -> bool {
    let mut used = vec![false; right.len()];
    // prod: for parameter in left {
    // verus-begin
    for at in 0..left.len()
        invariant
            used@.len() == right@.len(),
    {
        let parameter = &left[at];
    // verus-end
        // prod: let Some(index) = right.iter().enumerate().position(|(index, other)| {
        // prod: !used[index] && parameter.is_equivalent_to_with(other, criterion)
        // prod: }) else {
        let Some(index) = free_twin(right, &used, parameter, criterion) else { // verus
            return false;
        };
        used[index] = true;
    }
    true
}
// verus-mirror:end method_equivalent

struct Operation {
    code: u32,
}

struct Characteristics {
    code: u32,
}

#[verifier::external_body]
fn precedes(left: &Characteristics, right: &Characteristics) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn sorted_indices<F: Fn(usize, usize) -> bool>(len: usize, less: F) -> (order: Vec<usize>)
    requires
        forall|left: usize, right: usize| left < len && right < len ==> #[trigger] call_requires(less, (left, right)),
    ensures
        order@.len() == len,
        forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < len,
{
    unimplemented!()
}

#[verifier::external_body]
fn slots_of(candidates: Vec<(Operation, Characteristics)>) -> (slots: Vec<Option<(Operation, Characteristics)>>)
    ensures
        slots@.len() == candidates@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn take_into(slot: &mut Option<(Operation, Characteristics)>, sorted: &mut Vec<(Operation, Characteristics)>) {
    sorted.extend(slot.take())
}

// verus-mirror:start select_sort
// prod: fn sort(
// prod: candidates: Vec<(CoordinateOperation, Characteristics)>,
// prod: ) -> Vec<(CoordinateOperation, Characteristics)> {
// verus-begin
fn sort(candidates: Vec<(Operation, Characteristics)>) -> (result: Vec<(Operation, Characteristics)>)
{
// verus-end
    // prod: let order = sorted_indices(candidates.len(), |left, right| {
    // prod: precedes(&candidates[left].1, &candidates[right].1)
    // prod: });
    // verus-begin
    let order = sorted_indices(candidates.len(), |left: usize, right: usize| -> bool
        requires left < candidates@.len(), right < candidates@.len(),
        { precedes(&candidates[left].1, &candidates[right].1) });
    // verus-end
    // prod: let mut slots: Vec<Option<(CoordinateOperation, Characteristics)>> =
    // prod: candidates.into_iter().map(Some).collect();
    let mut slots = slots_of(candidates); // verus
    // prod: order
    // prod: .into_iter()
    // prod: .filter_map(|index| slots[index].take())
    // prod: .collect()
    // verus-begin
    let mut sorted = Vec::new();
    for at in 0..order.len()
        invariant
            forall|i: int| 0 <= i < order@.len() ==> (#[trigger] order@[i]) < slots@.len(),
    {
        let index = order[at];
        take_into(&mut slots[index], &mut sorted);
    }
    sorted
    // verus-end
}
// verus-mirror:end select_sort

#[verifier::external_body]
fn position_ci(present: &[(String, String)], name: &str) -> (place: Option<usize>)
    ensures
        place matches Some(index) ==> index < present@.len(),
{
    present.iter().position(|(got, _)| got.eq_ignore_ascii_case(name))
}

// verus-mirror:start esri_set_param
// prod: fn set_param(present: &mut Vec<(String, String)>, name: &str, value: &str) {
// verus-begin
fn set_param(present: &mut Vec<(String, String)>, name: &str, value: &str)
{
// verus-end
    if let Some(index) = position_ci(present, name) {
        present[index].1 = value.to_owned();
    } else {
        present.push((name.to_owned(), value.to_owned()));
    }
}
// verus-mirror:end esri_set_param

} // verus!

fn main() {}
