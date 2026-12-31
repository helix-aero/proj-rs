use vstd::prelude::*;

verus! {

uninterp spec fn size(text: &str) -> nat;

uninterp spec fn between_chars(text: &str, at: int) -> bool;

#[verifier::external_body]
fn find(text: &str, pattern: &str, length: usize) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + length <= size(text) <= isize::MAX && between_chars(text, at as int)
            && between_chars(text, at + length),
{
    unimplemented!()
}

#[verifier::external_body]
fn cut(text: &str, from: usize) -> (rest: &str)
    requires
        from <= size(text),
        between_chars(text, from as int),
    ensures
        size(rest) == size(text) - from,
{
    &text[from..]
}

#[verifier::external_body]
fn head(text: &str, to: usize) -> &str
    requires
        to <= size(text),
        between_chars(text, to as int),
{
    &text[..to]
}

#[verifier::external_body]
fn attr<'a>(tag: &'a str, key: &str) -> Option<&'a str> {
    unimplemented!()
}

#[verifier::external_body]
fn sample_of(tag: &str) -> i32 {
    unimplemented!()
}

#[verifier::external_body]
fn says(role: &str, name: &str) -> bool {
    role == name
}

#[verifier::external_body]
fn number_and_slot(value: &str, sample: i32) -> (found: Option<(f64, usize)>)
    ensures
        found matches Some((_, slot)) ==> slot == sample,
{
    unimplemented!()
}

struct Meta {
    count: usize,
}

impl Meta {
    #[verifier::external_body]
    fn insert(&mut self, sample: i32, name: &str, value: &str) {
        unimplemented!()
    }
}

struct GdalFields {
    meta: Meta,
    scale: Vec<f64>,
    offset: Vec<f64>,
}

// verus-mirror:start gdal_parse
// prod: pub(super) fn parse_gdal(text: &str, spp: usize) -> GdalFields {
// verus-begin
fn parse_gdal(text: &str, spp: usize) -> (fields: GdalFields)
    ensures
        fields.scale@.len() == 0 || fields.scale@.len() == spp,
        fields.offset@.len() == fields.scale@.len(),
{
// verus-end
    // prod: let mut meta = BTreeMap::new();
    let mut meta = Meta { count: 0 }; // verus
    // prod: let mut scale = Vec::new();
    let mut scale: Vec<f64> = Vec::new(); // verus
    // prod: let mut offset = Vec::new();
    let mut offset: Vec<f64> = Vec::new(); // verus
    let mut rest = text;
    // prod: while let Some(start) = rest.find("<Item ") {
    // verus-begin
    while let Some(start) = find(rest, "<Item ", 6)
        invariant
            scale@.len() == 0 || scale@.len() == spp,
            offset@.len() == scale@.len(),
        decreases size(rest),
    {
    // verus-end
        // prod: rest = &rest[start..];
        rest = cut(rest, start); // verus
        // prod: let Some(end_tag) = rest.find('>') else { break };
        let Some(end_tag) = find(rest, ">", 1) else { break }; // verus
        // prod: let Some(end_rel) = rest[end_tag + 1..].find('<') else {
        let after = cut(rest, end_tag + 1); let Some(end_rel) = find(after, "<", 1) else { // verus
            break;
        };
        let end_value = end_tag + 1 + end_rel;
        // prod: let tag = &rest[..end_tag];
        let tag = head(rest, end_tag); // verus
        // prod: let value = &rest[end_tag + 1..end_value];
        let value = head(after, end_rel); // verus
        let Some(name) = attr(tag, "name") else { break };
        // prod: let sample = attr(tag, "sample")
        // prod: .and_then(|text| text.parse::<i32>().ok())
        // prod: .unwrap_or(-1);
        let sample = sample_of(tag); // verus
        if let Some(role) = attr(tag, "role") {
            // prod: if (role == "offset" || role == "scale")
            // prod: && sample >= 0
            // prod: && usize::try_from(sample).ok().is_some_and(|slot| slot < spp)
            // prod: {
            if (says(role, "offset") || says(role, "scale")) && sample >= 0 && (sample as usize) < spp { // verus
                if scale.is_empty() {
                    scale.resize(spp, 1.0);
                    offset.resize(spp, 0.0);
                }
                // prod: if let (Ok(number), Ok(slot)) =
                // prod: (value.trim().parse::<f64>(), usize::try_from(sample))
                // prod: {
                if let Some((number, slot)) = number_and_slot(value, sample) { // verus
                    // prod: if role == "offset" {
                    if says(role, "offset") { // verus
                        offset[slot] = number;
                    } else {
                        scale[slot] = number;
                    }
                }
            }
        }
        // prod: meta.insert((sample, name.to_owned()), value.to_owned());
        meta.insert(sample, name, value); // verus
        // prod: rest = &rest[end_value + 1..];
        rest = cut(after, end_rel + 1); // verus
    }
    GdalFields {
        meta,
        scale,
        offset,
    }
}
// verus-mirror:end gdal_parse

} // verus!

fn main() {}
