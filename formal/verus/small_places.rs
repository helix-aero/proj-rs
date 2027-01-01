use vstd::prelude::*;

verus! {

global size_of usize == 8;

enum FactoryError {
    Invalid(String),
}

struct UnitOfMeasure {
    code: u32,
}

struct PipeStep {
    name: String,
    inverted: bool,
}

#[verifier::external_body]
fn degree() -> UnitOfMeasure {
    unimplemented!()
}

#[verifier::external_body]
fn unit_of(step: &PipeStep, before: bool) -> Result<UnitOfMeasure, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn unhandled() -> FactoryError {
    unimplemented!()
}

#[verifier::external_body]
fn order_of(step: &PipeStep) -> Option<String> {
    unimplemented!()
}

// verus-mirror:start projstring_angular_unit
// prod: fn angular_unit(
// prod: steps: &[PipeStep],
// prod: i_step: usize,
// prod: i_unit: Option<usize>,
// prod: ) -> Result<UnitOfMeasure, FactoryError> {
// verus-begin
fn angular_unit(
    steps: &[PipeStep],
    i_step: usize,
    i_unit: Option<usize>,
) -> (result: Result<UnitOfMeasure, FactoryError>)
    requires
        i_unit matches Some(i_unit) ==> i_unit < steps@.len(),
{
// verus-end
    let Some(i_unit) = i_unit else {
        // prod: return Ok(UnitOfMeasure::degree());
        return Ok(degree()); // verus
    };
    let step = &steps[i_unit];
    // prod: let mut xy_in = step_value(step, "xy_in").to_owned();
    // prod: let mut xy_out = step_value(step, "xy_out").to_owned();
    // prod: if step.inverted {
    // prod: std::mem::swap(&mut xy_in, &mut xy_out);
    // prod: }
    // prod: if i_unit < i_step {
    // prod: std::mem::swap(&mut xy_in, &mut xy_out);
    // prod: }
    // prod: if xy_in != "rad" || !matches!(xy_out.as_str(), "rad" | "deg" | "grad") {
    // prod: return Err(FactoryError::Invalid(
    // prod: "unhandled values for xy_in and/or xy_out".to_owned(),
    // prod: ));
    // prod: }
    // prod: Ok(match xy_out.as_str() {
    // prod: "rad" => UnitOfMeasure::new("radian", 1.0, UnitKind::Angular),
    // prod: "grad" => UnitOfMeasure::grad(),
    // prod: _ => UnitOfMeasure::degree(),
    // prod: })
    unit_of(step, i_unit < i_step) // verus
}
// verus-mirror:end projstring_angular_unit

// verus-mirror:start projstring_swap_order
// prod: fn swap_order(steps: &[PipeStep], index: Option<usize>) -> Result<Option<String>, FactoryError> {
// verus-begin
fn swap_order(steps: &[PipeStep], index: Option<usize>) -> (result: Result<Option<String>, FactoryError>)
    requires
        index matches Some(index) ==> index < steps@.len(),
{
// verus-end
    let Some(index) = index else {
        return Ok(None);
    };
    let step = &steps[index];
    if step.inverted {
        // prod: return Err(FactoryError::Invalid(
        // prod: "Unhandled +inv for +proj=axisswap".to_owned(),
        // prod: ));
        return Err(unhandled()); // verus
    }
    // prod: let order = step_value(step, "order");
    // prod: if order.split(',').count() < 2 {
    // prod: return Err(FactoryError::Invalid(format!("Unhandled order={order}")));
    // prod: }
    // prod: Ok(Some(order.to_owned()))
    match order_of(step) { Some(order) => Ok(Some(order)), None => Err(unhandled()) } // verus
}
// verus-mirror:end projstring_swap_order

struct Params {
    code: u32,
}

enum CreateError {
    IllegalValue(&'static str),
}

#[verifier::external_body]
fn numbers_of(params: &Params, key: &str, count: usize) -> Result<Option<Vec<f64>>, CreateError> {
    unimplemented!()
}

// verus-mirror:start horner_coefficients
// prod: fn coefficients(params: &Params, key: &str, count: usize) -> Result<Option<Vec<f64>>, CreateError> {
// verus-begin
fn coefficients(params: &Params, key: &str, count: usize) -> (result: Result<Option<Vec<f64>>, CreateError>)
    ensures
        result matches Ok(Some(values)) ==> values@.len() == count,
{
// verus-end
    // prod: let Some(text) = params.text(key) else {
    // prod: return Ok(None);
    // prod: };
    // prod: let mut values = Vec::with_capacity(count);
    // prod: for part in text.split(',').take(count) {
    // prod: let value: f64 = part
    // prod: .trim()
    // prod: .parse()
    // prod: .map_err(|_| CreateError::IllegalValue("horner coefficient"))?;
    // prod: values.push(value);
    // prod: }
    let Some(values) = numbers_of(params, key, count)? else { return Ok(None); }; // verus
    if values.len() != count {
        return Err(CreateError::IllegalValue("horner coefficient count"));
    }
    Ok(Some(values))
}
// verus-mirror:end horner_coefficients

// verus-mirror:start horner_pair
// prod: fn pair(params: &Params, key: &str) -> Result<Option<(f64, f64)>, CreateError> {
// verus-begin
fn pair(params: &Params, key: &str) -> (result: Result<Option<(f64, f64)>, CreateError>)
{
// verus-end
    // prod: Ok(coefficients(params, key, 2)?.map(|v| (v[0], v[1])))
    match coefficients(params, key, 2)? { Some(v) => Ok(Some((v[0], v[1]))), None => Ok(None) } // verus
}
// verus-mirror:end horner_pair

#[verifier::external_body]
fn is_step(word: &str) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_inverted(words: &[&str]) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn has_pipeline(words: &Vec<&str>) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn header_of<'a>(words: &Vec<&'a str>) -> Vec<&'a str> {
    unimplemented!()
}

#[verifier::external_body]
fn shared_of<'a>(own: &[&'a str], first: &Vec<&'a str>, header: &[&'a str]) -> Vec<&'a str> {
    unimplemented!()
}

// verus-mirror:start crs_split_steps
// prod: fn split_steps<'a>(words: &[&'a str]) -> Vec<Vec<&'a str>> {
// verus-begin
fn split_steps<'a>(words: &[&'a str]) -> (result: Vec<Vec<&'a str>>)
    ensures
        result@.len() > 0,
{
// verus-end
    let mut groups: Vec<Vec<&str>> = Vec::new();
    let mut group: Vec<&str> = Vec::new();
    // prod: for word in words {
    // verus-begin
    for at in 0..words.len() {
        let word = &words[at];
    // verus-end
        // prod: if bare(word) == "step" {
        if is_step(*word) { // verus
            groups.push(group);
            group = Vec::new();
        } else {
            // prod: group.push(word);
            group.push(*word); // verus
        }
    }
    groups.push(group);
    groups
}
// verus-mirror:end crs_split_steps

fn first_group<'a>(words: &[&'a str]) -> (bool, Vec<&'a str>) {
    // verus-mirror:start crs_first_group
    // prod: let groups = split_steps(&words);
    let groups = split_steps(words); // verus
    // prod: let in_pipeline = groups[0].iter().any(|word| bare(word) == "proj=pipeline");
    let in_pipeline = has_pipeline(&groups[0]); // verus
    // prod: let header: Vec<&str> = groups[0]
    // prod: .iter()
    // prod: .copied()
    // prod: .filter(|word| !matches!(bare(word), "proj=pipeline" | "inv"))
    // prod: .collect();
    let header = header_of(&groups[0]); // verus
    // verus-mirror:end crs_first_group
    (in_pipeline, header)
}

fn shared_words<'a>(words: &[&'a str], own: &[&'a str], header: &[&'a str]) -> (bool, Vec<&'a str>) {
    // verus-mirror:start crs_shared_words
    // prod: let groups = split_steps(&words);
    let groups = split_steps(words); // verus
    // prod: let backwards = is_inverted(own) != is_inverted(&groups[0]);
    let backwards = is_inverted(own) != is_inverted(groups[0].as_slice()); // verus
    // prod: let shared: Vec<&str> = own
    // prod: .iter()
    // prod: .chain(&groups[0])
    // prod: .chain(header)
    // prod: .copied()
    // prod: .filter(|word| !matches!(bare(word), "inv" | "proj=pipeline"))
    // prod: .collect();
    let shared = shared_of(own, &groups[0], header); // verus
    // verus-mirror:end crs_shared_words
    (backwards, shared)
}

const ORDER: usize = 6;

#[derive(Clone, Copy)]
struct Lanes {
    code: u32,
}

#[derive(Clone, Copy)]
struct Token;

#[verifier::external_body]
fn lanes(tok: Token, value: f64) -> Lanes {
    unimplemented!()
}

#[verifier::external_body]
fn computed(left: Lanes, right: Lanes, last: Lanes, other: Lanes) -> Lanes {
    unimplemented!()
}

    // verus-mirror:start batch_gatg
    // prod: fn gatg<V: Vector<N>, const N: usize>(
    // prod: tok: V::Token,
    // prod: p1: &[f64; ORDER],
    // prod: b: V,
    // prod: cos_2b: V,
    // prod: sin_2b: V,
    // prod: ) -> V {
    // verus-begin
    fn gatg(
        tok: Token,
        p1: &[f64; ORDER],
        b: Lanes,
        cos_2b: Lanes,
        sin_2b: Lanes,
    ) -> (result: Lanes)
    {
    // verus-end
        // prod: let k = |value| V::splat(tok, value);
        // prod: let two = k(2.0) * cos_2b;
        let two = computed(lanes(tok, 2.0), cos_2b, b, b); // verus
        // prod: let mut h2 = V::zero(tok);
        let mut h2 = lanes(tok, 0.0); // verus
        // prod: let mut h1 = k(p1[ORDER - 1]);
        let mut h1 = lanes(tok, p1[ORDER - 1]); // verus
        // prod: let mut h = V::zero(tok);
        let mut h = lanes(tok, 0.0); // verus
        // prod: for idx in (0..ORDER - 1).rev() {
        // verus-begin
        for down in 0..ORDER - 1 {
            let idx = ORDER - 2 - down;
        // verus-end
            // `-h2 + two * h1 + p` : un produit fusionné et une soustraction.
            // prod: h = two.mul_add(h1, k(p1[idx]) - h2);
            h = computed(two, h1, lanes(tok, p1[idx]), h2); // verus
            h2 = h1;
            h1 = h;
        }
        // prod: h.mul_add(sin_2b, b)
        computed(h, sin_2b, b, b) // verus
    }
    // verus-mirror:end batch_gatg

    // verus-mirror:start batch_clenshaw
    // prod: fn clenshaw_complex<V: Vector<N>, const N: usize>(
    // prod: tok: V::Token,
    // prod: a: &[f64; ORDER],
    // prod: sin_arg_r: V,
    // prod: cos_arg_r: V,
    // prod: sinh_arg_i: V,
    // prod: cosh_arg_i: V,
    // prod: ) -> (V, V) {
    // verus-begin
    fn clenshaw_complex(
        tok: Token,
        a: &[f64; ORDER],
        sin_arg_r: Lanes,
        cos_arg_r: Lanes,
        sinh_arg_i: Lanes,
        cosh_arg_i: Lanes,
    ) -> (result: (Lanes, Lanes))
    {
    // verus-end
        // prod: let k = |value| V::splat(tok, value);
        // prod: let mut r = k(2.0) * cos_arg_r * cosh_arg_i;
        let mut r = computed(lanes(tok, 2.0), cos_arg_r, cosh_arg_i, cosh_arg_i); // verus
        // prod: let mut i = k(-2.0) * sin_arg_r * sinh_arg_i;
        let mut i = computed(lanes(tok, 2.0), sin_arg_r, sinh_arg_i, sinh_arg_i); // verus
        // prod: let mut hr1 = V::zero(tok);
        let mut hr1 = lanes(tok, 0.0); // verus
        // prod: let mut hi1 = V::zero(tok);
        let mut hi1 = lanes(tok, 0.0); // verus
        // prod: let mut hi = V::zero(tok);
        let mut hi = lanes(tok, 0.0); // verus
        // prod: let mut hr = k(a[ORDER - 1]);
        let mut hr = lanes(tok, a[ORDER - 1]); // verus
        // prod: for idx in (0..ORDER - 1).rev() {
        // verus-begin
        for down in 0..ORDER - 1 {
            let idx = ORDER - 2 - down;
        // verus-end
            let hr2 = hr1;
            let hi2 = hi1;
            hr1 = hr;
            hi1 = hi;
            // prod: hr = (-i).mul_add(hi1, r.mul_add(hr1, k(a[idx]) - hr2));
            hr = computed(i, hi1, r, computed(hr1, lanes(tok, a[idx]), hr2, hr2)); // verus
            // prod: hi = r.mul_add(hi1, i.mul_add(hr1, -hi2));
            hi = computed(r, hi1, i, computed(hr1, hi2, hi2, hi2)); // verus
        }
        // prod: r = sin_arg_r * cosh_arg_i;
        r = computed(sin_arg_r, cosh_arg_i, r, r); // verus
        // prod: i = cos_arg_r * sinh_arg_i;
        i = computed(cos_arg_r, sinh_arg_i, i, i); // verus
        // prod: ((-i).mul_add(hi, r * hr), r.mul_add(hi, i * hr))
        (computed(i, hi, r, hr), computed(r, hi, i, hr)) // verus
    }
    // verus-mirror:end batch_clenshaw

} // verus!

fn main() {}
