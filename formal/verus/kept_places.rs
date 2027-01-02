use vstd::prelude::*;

verus! {

global size_of usize == 8;

enum EsriParam {
    Fixed(u32),
    Defaulted(u32),
    Named(u32),
}

struct EsriMethod {
    params: Vec<EsriParam>,
}

struct RowScore {
    hits: i32,
    misses: i32,
}

#[verifier::external_body]
fn esri_param_name(param: &EsriParam) -> &'static str {
    unimplemented!()
}

#[verifier::external_body]
fn position_ci(present: &Vec<(String, String)>, name: &str) -> (place: Option<usize>)
    ensures
        place matches Some(index) ==> index < present@.len(),
{
    present.iter().position(|(got, _)| got.eq_ignore_ascii_case(name))
}

#[verifier::external_body]
fn fixed_otherwise(param: &EsriParam, value: &String) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn value_by_default(param: &EsriParam) -> Option<(String, String)> {
    unimplemented!()
}

// verus-mirror:start esri_score_row
// prod: fn score_esri_row(mapping: &EsriMethod, present: &mut Vec<(String, String)>) -> Option<RowScore> {
// verus-begin
fn score_esri_row(mapping: &EsriMethod, present: &mut Vec<(String, String)>) -> (result: Option<RowScore>)
    requires
        mapping.params@.len() <= i32::MAX,
{
// verus-end
    let mut hits = 0_i32;
    let mut misses = 0_i32;
    // prod: for param in mapping.params {
    // verus-begin
    for at in 0..mapping.params.len()
        invariant
            mapping.params@.len() <= i32::MAX,
            0 <= hits,
            0 <= misses,
            hits + misses <= at,
    {
        let param = &mapping.params[at];
    // verus-end
        let name = esri_param_name(param);
        if let Some(index) = position_ci(present, name) {
            // prod: if let EsriParam::Fixed { text, .. } = param {
            // prod: if !numbers_equal(&present[index].1, text) {
            // prod: return None;
            // prod: }
            // prod: }
            // verus-begin
            if fixed_otherwise(param, &present[index].1) {
                return None;
            }
            // verus-end
            hits += 1;
        // prod: } else if let EsriParam::Defaulted {
        // prod: esri_name, text, ..
        // prod: } = param
        // prod: {
        // prod: present.push(((*esri_name).to_owned(), (*text).to_owned()));
        // verus-begin
        } else if let Some(pair) = value_by_default(param) {
            present.push(pair);
        // verus-end
        } else {
            misses += 1;
        }
    }
    Some(RowScore { hits, misses })
}
// verus-mirror:end esri_score_row

struct Crs {
    code: u32,
}

struct Conversion {
    bare: bool,
}

enum CoordinateOperation {
    Conversion(Conversion),
    Transformation(u32),
}

struct ConcatenatedStep {
    operation: CoordinateOperation,
    reverse: bool,
}

impl CoordinateOperation {
    #[verifier::external_body]
    fn inverse(&self) -> Self {
        unimplemented!()
    }
}

#[verifier::external_body]
fn is_bare_conversion(step: &ConcatenatedStep) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn depth_method(step: &ConcatenatedStep) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn start_of(step: &ConcatenatedStep) -> Option<Crs> {
    unimplemented!()
}

#[verifier::external_body]
fn end_of(step: &ConcatenatedStep) -> Option<Crs> {
    unimplemented!()
}

#[verifier::external_body]
fn copied(crs: &Crs) -> Crs {
    unimplemented!()
}

#[verifier::external_body]
fn depth_below(height: &Crs) -> Option<Crs> {
    unimplemented!()
}

#[verifier::external_body]
fn set_effective_endpoints(step: &mut ConcatenatedStep, source: Crs, target: Crs) {
    unimplemented!()
}

#[verifier::external_body]
fn undoes_projection(step: &CoordinateOperation, source: &Crs) -> bool {
    unimplemented!()
}

// verus-mirror:start steps_missing_conversion_crs
// prod: fn assign_missing_conversion_crs(
// prod: steps: &mut [ConcatenatedStep],
// prod: concatenated_source: &Crs,
// prod: concatenated_target: &Crs,
// prod: ) {
// verus-begin
fn assign_missing_conversion_crs(
    steps: &mut [ConcatenatedStep],
    concatenated_source: &Crs,
    concatenated_target: &Crs,
)
    requires
        old(steps)@.len() <= isize::MAX,
{
// verus-end
    let len = steps.len();
    if len >= 2 {
        // prod: let first_is_bare_conversion = matches!(
        // prod: steps[0].operation(),
        // prod: CoordinateOperation::Conversion(conversion)
        // prod: if conversion.source_crs().is_none() && conversion.target_crs().is_none()
        // prod: );
        let first_is_bare_conversion = is_bare_conversion(&steps[0]); // verus
        if first_is_bare_conversion {
            // prod: if let Some(next) = effective_endpoints(&steps[1]).0.cloned() {
            if let Some(next) = start_of(&steps[1]) { // verus
                // prod: set_effective_endpoints(&mut steps[0], concatenated_source.clone(), next);
                set_effective_endpoints(&mut steps[0], copied(concatenated_source), next); // verus
            }
        }
    }
    for index in 1..len
        // verus-begin
        invariant
            len == steps@.len() <= isize::MAX,
        // verus-end
    {
        // prod: let method = match steps[index].operation() {
        // prod: CoordinateOperation::Conversion(conversion)
        // prod: if conversion.source_crs().is_none() && conversion.target_crs().is_none() =>
        // prod: {
        // prod: conversion.method().epsg_text().to_owned()
        // prod: }
        // prod: _ => continue,
        // prod: };
        // verus-begin
        if !is_bare_conversion(&steps[index]) {
            continue;
        }
        let depth = depth_method(&steps[index]);
        // verus-end
        // prod: let previous = effective_endpoints(&steps[index - 1]).1.cloned();
        let previous = end_of(&steps[index - 1]); // verus
        // prod: let next = (index + 1 < len)
        // prod: .then(|| effective_endpoints(&steps[index + 1]).0.cloned())
        // prod: .flatten();
        let next = if index + 1 < len { start_of(&steps[index + 1]) } else { None }; // verus
        if index + 1 < len {
            // prod: if let (Some(source), Some(target)) = (previous.clone(), next) {
            // prod: set_effective_endpoints(&mut steps[index], source, target);
            // prod: continue;
            // prod: }
            // verus-begin
            if let (Some(source), Some(target)) = (&previous, next) {
                set_effective_endpoints(&mut steps[index], copied(source), target);
                continue;
            }
            // verus-end
            // prod: if method == "1068" {
            // prod: if let Some(Crs::Vertical(vertical)) = previous.as_ref() {
            // prod: if vertical.name().ends_with(" height")
            // prod: && vertical.coordinate_system().axis().direction() == "up"
            // prod: {
            // prod: let depth = depth_crs_from_height(vertical);
            // prod: if let Some(source) = previous {
            // prod: set_effective_endpoints(&mut steps[index], source, depth);
            // prod: }
            // prod: }
            // prod: }
            // prod: }
            // verus-begin
            if depth {
                if let Some(source) = previous {
                    if let Some(depth) = depth_below(&source) {
                        set_effective_endpoints(&mut steps[index], source, depth);
                    }
                }
            }
            // verus-end
        } else if let Some(source) = previous {
            // prod: if !steps[index].reverse && undoes_projection(steps[index].operation(), &source) {
            if !steps[index].reverse && undoes_projection(&steps[index].operation, &source) { // verus
                steps[index].operation = steps[index].operation.inverse();
            }
            // prod: set_effective_endpoints(&mut steps[index], source, concatenated_target.clone());
            set_effective_endpoints(&mut steps[index], source, copied(concatenated_target)); // verus
        }
    }
}
// verus-mirror:end steps_missing_conversion_crs

struct Parameter {
    code: u32,
}

struct ParamMapping {
    code: u32,
}

#[verifier::external_body]
fn place_of(parameters: &Vec<Parameter>, param: &ParamMapping) -> (found: Option<usize>)
    ensures
        found matches Some(index) ==> index < parameters@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn compare(param: &ParamMapping, have: &Parameter) {
    unimplemented!()
}

fn matched_parameters(parameters: &Vec<Parameter>, params: &Vec<ParamMapping>) {
    // verus-mirror:start method_matched_parameters
    let mut matched = vec![false; parameters.len()];
    // prod: for param in mapped.params {
    // verus-begin
    for at in 0..params.len()
        invariant
            matched@.len() == parameters@.len(),
    {
        let param = &params[at];
    // verus-end
        // prod: let found = parameters.iter().position(|have| {
        // prod: let have_code = have.code.parse::<i32>().unwrap_or(0);
        // prod: (param.epsg_code != 0 && have_code == param.epsg_code)
        // prod: || have.name.eq_ignore_ascii_case(param.wkt2_name)
        // prod: });
        let found = place_of(parameters, param); // verus
        let Some(index) = found else {
            // An extension of EPSG used by GDAL and PROJ (singleoperation.cpp:1880-1887).
            // prod: let equidistant = matches!(method_code, 1028 | 1029);
            // prod: if !(equidistant && param.epsg_code == 8801) {
            // prod: messages.push(format!(
            // prod: "Cannot find expected parameter {}",
            // prod: param.wkt2_name
            // prod: ));
            // prod: }
            continue;
        };
        matched[index] = true;
        let have = &parameters[index];
        // prod: if param.wkt2_name != have.name {
        // prod: if have.name.eq_ignore_ascii_case(param.wkt2_name) {
        // prod: messages.push(format!(
        // prod: "Parameter name {} is equivalent to official {} but not strictly equal",
        // prod: have.name, param.wkt2_name
        // prod: ));
        // prod: } else {
        // prod: messages.push(format!(
        // prod: "Parameter name {}, matched to {}, through its EPSG code has not an equivalent name",
        // prod: have.name, param.wkt2_name
        // prod: ));
        // prod: }
        // prod: }
        // prod: let have_code = have.code.parse::<i32>().unwrap_or(0);
        // prod: if have_code != 0 && have_code != param.epsg_code {
        // prod: messages.push(format!(
        // prod: "Parameter of EPSG code {have_code} does not match official code ({})",
        // prod: param.epsg_code
        // prod: ));
        // prod: }
        compare(param, have); // verus
    }
    // prod: for (index, have) in parameters.iter().enumerate() {
    // verus-begin
    for index in 0..parameters.len()
        invariant
            matched@.len() == parameters@.len(),
    {
    // verus-end
        if matched[index] {
            continue;
        }
        // verus-mirror:end method_matched_parameters
    }
}

} // verus!

fn main() {}
