use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> bool
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
;

enum FactoryError {
    Invalid(String),
}

struct Crs {
    code: u32,
}

struct UnitOfMeasure {
    code: u32,
}

type Tokens = Vec<(String, String)>;

struct PipeStep {
    name: String,
    inverted: bool,
}

struct Pipeline {
    steps: Vec<PipeStep>,
    global_type_crs: bool,
}

struct PipelineProj {
    proj: usize,
    anchor: usize,
    unit: Option<usize>,
    unit2: Option<usize>,
    swap: Option<usize>,
    swap2: Option<usize>,
}

impl PipelineProj {
    spec fn inside(self, count: int) -> bool {
        &&& self.proj < count
        &&& self.anchor < count
        &&& self.unit matches Some(at) ==> at < count
        &&& self.unit2 matches Some(at) ==> at < count
        &&& self.swap matches Some(at) ==> at < count
        &&& self.swap2 matches Some(at) ==> at < count
    }
}

#[verifier::external_body]
fn refused() -> FactoryError {
    unimplemented!()
}

#[verifier::external_body]
fn read_pipeline(definition: &str) -> Option<Pipeline> {
    unimplemented!()
}

#[verifier::external_body]
fn named(name: &String, expected: &str) -> bool {
    name.as_str() == expected
}

#[verifier::external_body]
fn is_geographic_name(name: &str) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn geocentric_from_pipeline(steps: &Vec<PipeStep>) -> Result<Crs, FactoryError>
    requires
        steps@.len() > 0,
{
    unimplemented!()
}

#[verifier::external_body]
fn geographic_from_pipeline(steps: &Vec<PipeStep>, i_unit: Option<usize>, i_swap: Option<usize>) -> Result<Crs, FactoryError>
    requires
        steps@.len() > 0,
        i_unit matches Some(at) ==> at < steps@.len(),
        i_swap matches Some(at) ==> at < steps@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn step_value<'a>(step: &'a PipeStep, key: &str) -> &'a str {
    unimplemented!()
}

#[verifier::external_body]
fn same(left: &str, right: &str) -> bool {
    left == right
}

#[verifier::external_body]
fn same_without_case(left: &str, right: &str) -> bool {
    left.eq_ignore_ascii_case(right)
}

#[verifier::external_body]
fn step_tokens(step: &PipeStep) -> Tokens {
    unimplemented!()
}

#[verifier::external_body]
fn oblique(tokens: &Tokens) -> Result<Crs, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn projected_or_kept(tokens: &Tokens) -> Result<Crs, Result<Crs, FactoryError>> {
    unimplemented!()
}

#[verifier::external_body]
fn apply_projected_unit(crs: &mut Crs, step: &PipeStep) -> Result<(), FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn apply_projected_swap(crs: &mut Crs, step: &PipeStep) -> Result<(), FactoryError> {
    unimplemented!()
}

// verus-mirror:start projstring_pipeline_crs
// prod: fn pipeline_crs(definition: &str) -> Result<Crs, FactoryError> {
// verus-begin
fn pipeline_crs(definition: &str) -> (result: Result<Crs, FactoryError>)
{
// verus-end
    // prod: let parsed = parse_pipeline(definition)
    // prod: .ok_or_else(|| FactoryError::Invalid(UNSUPPORTED_PIPELINE_CRS.to_owned()))?;
    // prod: let steps = parsed.steps;
    // verus-begin
    let Some(parsed) = read_pipeline(definition) else {
        return Err(refused());
    };
    let global_type_crs = parsed.global_type_crs;
    let steps = parsed.steps;
    // verus-end
    if steps.is_empty() {
        // prod: return Err(FactoryError::Invalid(UNSUPPORTED_PIPELINE_CRS.to_owned()));
        return Err(refused()); // verus
    }
    // prod: let geocentric = !steps[0].inverted
    // prod: && matches!(steps[0].name.as_str(), "cart" | "geocent")
    // prod: && ((steps.len() == 1 && step_value(&steps[0], "type") == "crs")
    // prod: || (steps.len() == 2 && steps[1].name == "unitconvert"));
    // verus-begin
    let geocentric = !steps[0].inverted && (named(&steps[0].name, "cart") || named(&steps[0].name, "geocent")) && ((
    steps.len() == 1 && same(step_value(&steps[0], "type"), "crs")) || (steps.len() == 2 && named(&steps[1].name, "unitconvert")));
    // verus-end
    if geocentric {
        return geocentric_from_pipeline(&steps);
    }

    let mut geog = Vec::new();
    let mut units = Vec::new();
    let mut swaps = Vec::new();
    let mut proj = None;
    let mut unexpected = false;
    // prod: for (index, step) in steps.iter().enumerate() {
    // verus-begin
    for index in 0..steps.len()
        invariant
            forall|i: int| 0 <= i < geog@.len() ==> (#[trigger] geog@[i]) < steps@.len(),
            forall|i: int| 0 <= i < units@.len() ==> (#[trigger] units@[i]) < steps@.len(),
            forall|i: int| 0 <= i < swaps@.len() ==> (#[trigger] swaps@[i]) < steps@.len(),
            proj matches Some(at) ==> at < steps@.len(),
    {
        let step = &steps[index];
    // verus-end
        if is_geographic_name(&step.name) {
            geog.push(index);
        } else if step.name == "unitconvert" {
            units.push(index);
        } else if step.name == "axisswap" {
            swaps.push(index);
        } else if proj.is_none() {
            proj = Some(index);
        } else {
            unexpected = true;
            break;
        }
    }
    if geog.len() > 2 || units.len() > 2 || swaps.len() > 2 {
        unexpected = true;
    }
    // `getParamValue(step, "type")` for one step reads the step, then the global parameters
    // (io.cpp:12754-12758); several steps read the global ones only.
    let type_ok = if steps.len() == 1 {
        // prod: match step_value(&steps[0], "type") {
        // prod: "" => parsed.global_type_crs,
        // prod: value => value == "crs",
        // prod: }
        // verus-begin
        let value = step_value(&steps[0], "type");
        if same(value, "") { global_type_crs } else { same(value, "crs") }
        // verus-end
    } else {
        // prod: parsed.global_type_crs
        global_type_crs // verus
    };
    if !type_ok {
        unexpected = true;
    }
    if unexpected {
        // prod: return Err(FactoryError::Invalid(UNSUPPORTED_PIPELINE_CRS.to_owned()));
        return Err(refused()); // verus
    }
    let i_geog = geog.first().copied();
    let i_unit = units.first().copied();
    let i_unit2 = units.get(1).copied();
    let i_swap = swaps.first().copied();
    let i_swap2 = swaps.get(1).copied();
    if i_geog == Some(0)
        && geog.len() == 1
        && proj.is_none()
        && units.len() <= 1
        && swaps.len() <= 1
        && !steps[0].inverted
    {
        return geographic_from_pipeline(&steps, i_unit, i_swap);
    }
    // prod: if let Some(i_proj) = proj.filter(|index| !steps[*index].inverted) {
    // verus-begin
    let straight = match proj { Some(index) if !steps[index].inverted => Some(index), _ => None };
    if let Some(i_proj) = straight {
    // verus-end
        // prod: if geog.len() < 2 && i_geog.is_none_or(|index| index + 1 == i_proj) {
        // verus-begin
        let just_before = match i_geog { None => true, Some(index) => index + 1 == i_proj };
        if geog.len() < 2 && just_before {
        // verus-end
            let anchor = i_geog.unwrap_or(i_proj);
            return projected_from_pipeline(
                &steps,
                PipelineProj {
                    proj: i_proj,
                    anchor,
                    unit: i_unit,
                    unit2: i_unit2,
                    swap: i_swap,
                    swap2: i_swap2,
                },
            );
        }
    }
    // prod: Err(FactoryError::Invalid(UNSUPPORTED_PIPELINE_CRS.to_owned()))
    Err(refused()) // verus
}
// verus-mirror:end projstring_pipeline_crs

// verus-mirror:start projstring_projected
// prod: fn projected_from_pipeline(steps: &[PipeStep], hits: PipelineProj) -> Result<Crs, FactoryError> {
// verus-begin
fn projected_from_pipeline(steps: &[PipeStep], hits: PipelineProj) -> (result: Result<Crs, FactoryError>)
    requires
        hits.inside(steps@.len() as int),
{
// verus-end
    let step = &steps[hits.proj];
    // A prime meridian on only the projection step is that step's `+pm`.
    // A leading geographic step with a different `+pm` (including one side empty) is refused.
    if hits.anchor != hits.proj {
        let geog_pm = step_value(&steps[hits.anchor], "pm");
        let proj_pm = step_value(step, "pm");
        // prod: if !geog_pm.eq_ignore_ascii_case(proj_pm) {
        if !same_without_case(geog_pm, proj_pm) { // verus
            // prod: return Err(FactoryError::Invalid(
            // prod: "inconsistent pm values between geogCRS and projectedCRS".to_owned(),
            // prod: ));
            return Err(refused()); // verus
        }
    }
    if step.name == "ob_tran" && is_geographic_name(step_value(step, "o_proj")) {
        let tokens = step_tokens(step);
        // prod: let mut crs = proj_based_shell(&tokens)?;
        // prod: crs.conversion.identified.extension_proj4 = Some(operation_body(&tokens));
        // prod: return Ok(Crs::Projected(crs));
        return oblique(&tokens); // verus
    }
    let mut tokens = step_tokens(step);
    let proj_swap = projected_index(hits.swap, hits.swap2, hits.anchor);
    let applied_wsu = step.name == "tmerc"
        // prod: && proj_swap.is_some_and(|index| step_value(&steps[index], "order") == "-1,-2");
        // verus-begin
        && (match proj_swap { Some(index) => same(step_value(&steps[index], "order"), "-1,-2"), None => false });
        // verus-end
    if applied_wsu {
        tokens.push(("axis".to_owned(), "wsu".to_owned()));
    }
    // prod: let mut crs = match projected_from_proj_string(&tokens) {
    // prod: Ok(crs) => crs,
    // prod: Err(error) => {
    // prod: if let FactoryError::Invalid(text) = &error {
    // prod: if text.starts_with("unsupported +proj=") {
    // prod: return proj_based_projected(&tokens);
    // prod: }
    // prod: }
    // prod: return Err(error);
    // prod: }
    // prod: };
    let mut crs = match projected_or_kept(&tokens) { Ok(crs) => crs, Err(answer) => return answer }; // verus
    let proj_unit = projected_index(hits.unit, hits.unit2, hits.anchor);
    if let Some(index) = proj_unit {
        apply_projected_unit(&mut crs, &steps[index])?;
    }
    if !applied_wsu {
        if let Some(index) = proj_swap {
            apply_projected_swap(&mut crs, &steps[index])?;
        }
    }
    Ok(crs)
}
// verus-mirror:end projstring_projected

// verus-mirror:start projstring_projected_index
// prod: fn projected_index(first: Option<usize>, second: Option<usize>, anchor: usize) -> Option<usize> {
// verus-begin
fn projected_index(first: Option<usize>, second: Option<usize>, anchor: usize) -> (result: Option<usize>)
    ensures
        result == first || result == second,
{
// verus-end
    if first.is_some_and(|index| index < anchor) {
        second
    } else {
        first
    }
}
// verus-mirror:end projstring_projected_index

} // verus!

fn main() {}
