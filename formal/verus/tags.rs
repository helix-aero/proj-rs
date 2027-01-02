use vstd::prelude::*;

verus! {

global size_of usize == 8;

spec fn inner(byte: u8) -> bool {
    0x80 <= byte < 0xC0
}

spec fn boundary(bytes: Seq<u8>, at: int) -> bool {
    0 <= at <= bytes.len() && (at == bytes.len() || !inner(bytes[at]))
}

spec fn holds(bytes: Seq<u8>, piece: Seq<u8>, at: int) -> bool {
    &&& 0 <= at <= at + piece.len() <= bytes.len()
    &&& bytes.subrange(at, at + piece.len()) == piece
    &&& boundary(bytes, at)
    &&& boundary(bytes, at + piece.len())
}

spec fn utf8(bytes: Seq<u8>) -> bool {
    &&& bytes.len() > 0 ==> !inner(bytes[0])
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] < 0x80 ==> boundary(bytes, i + 1)
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] == 0xC2 ==> boundary(bytes, i + 2)
}

uninterp spec fn bytes_of(text: &str) -> Seq<u8>;

#[verifier::external_body]
fn as_bytes(text: &str) -> (bytes: &[u8])
    ensures
        bytes@ == bytes_of(text),
        bytes@.len() <= isize::MAX,
        utf8(bytes@),
{
    text.as_bytes()
}

#[verifier::external_body]
fn cut(text: &str, from: usize, to: usize) -> (part: &str)
    requires
        from <= to,
        boundary(bytes_of(text), from as int),
        boundary(bytes_of(text), to as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, to as int),
{
    &text[from..to]
}

fn rest_of(text: &str, from: usize) -> (part: &str)
    requires
        boundary(bytes_of(text), from as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, bytes_of(text).len() as int),
{
    let length = as_bytes(text).len();
    cut(text, from, length)
}

#[verifier::external_body]
fn find(text: &str, piece: &str) -> (place: Option<usize>)
    ensures
        place matches Some(at) ==> holds(bytes_of(text), bytes_of(piece), at as int),
{
    text.find(piece)
}

#[verifier::external_body]
fn needle(key: &str) -> (needle: String)
    ensures
        bytes_of(held(&needle)).len() <= isize::MAX,
{
    format!("{key}=\"")
}

uninterp spec fn held(text: &String) -> &str;

#[verifier::external_body]
fn view(text: &String) -> (view: &str)
    ensures
        view == held(text),
{
    text.as_str()
}

#[verifier::external_body]
fn empty(text: &str) -> bool {
    text.is_empty()
}

#[verifier::external_body]
fn same(left: &str, right: &str) -> bool {
    left == right
}

#[verifier::external_body]
fn owned(text: &str) -> String {
    text.to_owned()
}

#[verifier::external_body]
fn width(text: &str) -> (width: usize)
    ensures
        width == bytes_of(text).len(),
        width <= isize::MAX,
{
    text.len()
}

#[verifier::external_body]
fn end_mark(text: &str, mark: u8) -> (at: Option<usize>)
    requires
        mark < 0x80,
    ensures
        at matches Some(at) ==> at < bytes_of(text).len() <= isize::MAX && boundary(bytes_of(text), at as int) && boundary(
            bytes_of(text),
            at + 1,
        ) && bytes_of(text)[at as int] == mark,
{
    text.as_bytes().iter().position(|byte| *byte == mark)
}

proof fn cut_boundary(text: Seq<u8>, from: int, at: int)
    requires
        0 <= from <= text.len(),
        0 <= at <= text.len() - from,
        boundary(text.subrange(from, text.len() as int), at),
    ensures
        boundary(text, from + at),
{
    if at < text.len() - from {
        assert(text.subrange(from, text.len() as int)[at] == text[from + at]);
    }
}

// verus-mirror:start grid_tiff_attr
// prod: fn attr<'a>(tag: &'a str, key: &str) -> Option<&'a str> {
// verus-begin
fn attr<'a>(tag: &'a str, key: &str) -> (result: Option<&'a str>)
{
// verus-end
    // prod: let needle = format!("{key}=\"");
    let needle = needle(key); // verus
    // prod: let start = tag.find(&needle)? + needle.len();
    // verus-begin
    let found = find(tag, view(&needle))?;
    let bytes = as_bytes(tag);
    let start = found + width(view(&needle));
    // verus-end
    // prod: let end = tag[start..].find('"')? + start;
    // verus-begin
    let rest = rest_of(tag, start);
    let mark = end_mark(rest, b'"')?;
    proof { cut_boundary(bytes_of(tag), start as int, mark as int); }
    let end = mark + start;
    // verus-end
    // prod: Some(&tag[start..end])
    Some(cut(tag, start, end)) // verus
}
// verus-mirror:end grid_tiff_attr

mod gdal {
use super::*;

// verus-mirror:start gdal_attr
// prod: fn attr<'a>(tag: &'a str, key: &str) -> Option<&'a str> {
// verus-begin
fn attr<'a>(tag: &'a str, key: &str) -> (result: Option<&'a str>)
{
// verus-end
    // prod: let needle = format!("{key}=\"");
    let needle = needle(key); // verus
    // prod: let start = tag.find(&needle)? + needle.len();
    // verus-begin
    let found = find(tag, view(&needle))?;
    let bytes = as_bytes(tag);
    let start = found + width(view(&needle));
    // verus-end
    // prod: let end = tag[start..].find('"')? + start;
    // verus-begin
    let rest = rest_of(tag, start);
    let mark = end_mark(rest, b'"')?;
    proof { cut_boundary(bytes_of(tag), start as int, mark as int); }
    let end = mark + start;
    // verus-end
    // prod: Some(&tag[start..end])
    Some(cut(tag, start, end)) // verus
}
// verus-mirror:end gdal_attr

}

struct Bands {
    desc: Vec<String>,
    unit: Vec<String>,
    scale: Vec<f64>,
    offset: Vec<f64>,
}

#[verifier::external_body]
fn blank_bands(samples: usize) -> (bands: Bands)
    ensures
        bands.desc@.len() == samples,
        bands.unit@.len() == samples,
        bands.scale@.len() == samples,
        bands.offset@.len() == samples,
{
    unimplemented!()
}

#[verifier::external_body]
fn sample_of(text: Option<&str>) -> Option<usize> {
    unimplemented!()
}

#[verifier::external_body]
fn number_or(text: &str, other: f64) -> f64 {
    text.trim().parse().unwrap_or(other)
}

#[verifier::external_body]
fn find_item(text: &str) -> (place: Option<usize>)
    ensures
        place matches Some(at) ==> at + 6 <= bytes_of(text).len() <= isize::MAX && boundary(bytes_of(text), at + 6),
{
    text.find("<Item ")
}

// verus-mirror:start grid_tiff_gdal_bands
// prod: fn gdal_bands(entries: &[Entry], bytes: &[u8], samples: usize) -> Bands {
// verus-begin
fn gdal_bands(text: &str, samples: usize) -> (result: Bands)
{
// verus-end
    // prod: let mut bands = Bands {
    // prod: desc: vec![String::new(); samples],
    // prod: unit: vec![String::new(); samples],
    // prod: scale: vec![1.0; samples],
    // prod: offset: vec![0.0; samples],
    // prod: };
    let mut bands = blank_bands(samples); // verus
    // prod: let text = ascii(entries, bytes, 42112).unwrap_or_default();
    // prod: let mut rest = text.as_str();
    let mut rest = text; // verus
    // prod: while let Some(start) = rest.find("<Item ") {
    // verus-begin
    loop
        invariant
            bands.desc@.len() == samples,
            bands.unit@.len() == samples,
            bands.scale@.len() == samples,
            bands.offset@.len() == samples,
        decreases bytes_of(rest).len(),
    {
        let Some(start) = find_item(rest) else { break };
    // verus-end
        // prod: rest = &rest[start + 6..];
        rest = rest_of(rest, start + 6); // verus
        // prod: let Some(end_tag) = rest.find('>') else { break };
        let Some(end_tag) = end_mark(rest, b'>') else { break }; // verus
        // prod: let tag = &rest[..end_tag];
        let tag = cut(rest, 0, end_tag); // verus
        // prod: rest = &rest[end_tag + 1..];
        rest = rest_of(rest, end_tag + 1); // verus
        // prod: let Some(end_value) = rest.find('<') else {
        let Some(end_value) = end_mark(rest, b'<') else { // verus
            break;
        };
        // prod: let value = &rest[..end_value];
        let value = cut(rest, 0, end_value); // verus
        let Some(name) = attr(tag, "name") else { break };
        // prod: let sample = attr(tag, "sample").and_then(|text| text.parse::<usize>().ok());
        let sample = sample_of(attr(tag, "sample")); // verus
        // prod: let role = attr(tag, "role").unwrap_or("");
        let role = match attr(tag, "role") { Some(role) => role, None => "" }; // verus
        if let Some(sample) = sample {
            if sample < samples {
                // prod: if role == "description" || name == "DESCRIPTION" {
                if same(role, "description") || same(name, "DESCRIPTION") { // verus
                    // prod: bands.desc[sample] = value.to_owned();
                    bands.desc[sample] = owned(value); // verus
                }
                // prod: if role == "unittype" || name == "UNITTYPE" {
                if same(role, "unittype") || same(name, "UNITTYPE") { // verus
                    // prod: bands.unit[sample] = value.to_owned();
                    bands.unit[sample] = owned(value); // verus
                }
                // prod: if role == "scale" {
                if same(role, "scale") { // verus
                    // prod: bands.scale[sample] = value.trim().parse().unwrap_or(1.0);
                    bands.scale[sample] = number_or(value, 1.0); // verus
                }
                // prod: if role == "offset" {
                if same(role, "offset") { // verus
                    // prod: bands.offset[sample] = value.trim().parse().unwrap_or(0.0);
                    bands.offset[sample] = number_or(value, 0.0); // verus
                }
            }
        }
    }
    bands
}
// verus-mirror:end grid_tiff_gdal_bands

#[verifier::external_body]
fn find_title(text: &str) -> (place: Option<usize>)
    ensures
        utf8(bytes_of(text)),
        place matches Some(at) ==> at + 6 <= bytes_of(text).len() <= isize::MAX && boundary(bytes_of(text), at as int)
            && boundary(bytes_of(text), at + 6),
{
    text.find("title=")
}

#[verifier::external_body]
fn next_word(text: &str) -> (place: Option<usize>)
    ensures
        place matches Some(at) ==> boundary(bytes_of(text), at as int),
{
    text.find(" +")
}

#[verifier::external_body]
fn starts(text: &str, byte: u8) -> (found: bool)
    requires
        byte < 0x80,
    ensures
        utf8(bytes_of(text)),
        found ==> bytes_of(text).len() > 0 && bytes_of(text)[0] == byte,
{
    text.as_bytes().first() == Some(&byte)
}

#[verifier::external_body]
fn ends(text: &str, byte: u8) -> (found: bool)
    requires
        byte < 0x80,
    ensures
        found ==> bytes_of(text).len() > 0 && bytes_of(text).last() == byte,
{
    text.as_bytes().last() == Some(&byte)
}

#[verifier::external_body]
fn unquoted(text: &str) -> String {
    text.trim().trim_matches('"').to_owned()
}

#[verifier::external_body]
fn joined(before: &str, after: &str) -> String {
    format!("{before} {after}")
}

// verus-mirror:start json_split_title
// prod: fn split_title(text: &str) -> (Option<String>, String) {
// verus-begin
fn split_title(text: &str) -> (result: (Option<String>, String))
{
// verus-end
    // prod: let Some(start) = text.find("title=") else {
    let Some(start) = find_title(text) else { // verus
        // prod: return (None, text.to_owned());
        return (None, owned(text)); // verus
    };
    // prod: let value_start = start + "title=".len();
    let value_start = start + 6; // verus
    // prod: let rest = &text[value_start..];
    let rest = rest_of(text, value_start); // verus
    // prod: let length = if let Some(quoted) = rest.strip_prefix('"') {
    // prod: quoted.find('"').map_or(rest.len(), |end| end + 2)
    // prod: } else {
    // prod: rest.find(" +").unwrap_or(rest.len())
    // prod: };
    // verus-begin
    let length = if starts(rest, b'"') {
        let quoted = rest_of(rest, 1);
        match end_mark(quoted, b'"') {
            None => width(rest),
            Some(end) => {
                proof { cut_boundary(bytes_of(rest), 1, end + 1); }
                end + 2
            },
        }
    } else {
        match next_word(rest) {
            Some(end) => end,
            None => width(rest),
        }
    };
    // verus-end
    // prod: let title = rest[..length].trim().trim_matches('"').to_owned();
    let title = unquoted(cut(rest, 0, length)); // verus
    // prod: let word_start = if text[..start].ends_with('+') {
    let word_start = if ends(cut(text, 0, start), b'+') { // verus
        start - 1
    } else {
        start
    };
    // prod: let remaining = format!("{} {}", &text[..word_start], &rest[length..]);
    let remaining = joined(cut(text, 0, word_start), rest_of(rest, length)); // verus
    (Some(title), remaining)
}
// verus-mirror:end json_split_title

#[verifier::external_body]
fn after_prefix<'a>(name: &'a str, prefix: &str) -> Option<&'a str> {
    name.strip_prefix(prefix)
}

#[verifier::external_body]
fn end_of_word(text: &str) -> (end: usize)
    ensures
        boundary(bytes_of(text), end as int),
{
    text.find([' ', '(']).unwrap_or(text.len())
}

#[verifier::external_body]
fn same_letters(left: &[u8], right: &str) -> bool {
    left.eq_ignore_ascii_case(right.as_bytes())
}

#[verifier::external_body]
fn is_nad83(name: Option<&str>) -> bool {
    name.is_some_and(|geographic| geographic.starts_with("NAD83"))
}

#[verifier::external_body]
fn without_spaces(name: &str) -> String {
    name.chars().filter(|ch| *ch != ' ').collect()
}

#[verifier::external_body]
fn geoid(year: &str) -> String {
    format!("Geoid{year}")
}

// verus-mirror:start wkt_las_geoid_name
// prod: fn las_geoid_name(name: &str, compound_geographic: Option<&str>) -> Option<String> {
// verus-begin
fn las_geoid_name(name: &str, compound_geographic: Option<&str>) -> (result: Option<String>)
{
// verus-end
    // prod: for prefix in [
    // prod: "NAVD88 - ",
    // prod: "NAVD88 via ",
    // prod: "NAVD88 height - ",
    // prod: "NAVD88 height (ftUS) - ",
    // prod: ] {
    // verus-begin
    let prefixes = ["NAVD88 - ", "NAVD88 via ", "NAVD88 height - ", "NAVD88 height (ftUS) - "];
    for at in 0..4 {
        let prefix = prefixes[at];
    // verus-end
        // prod: if let Some(rest) = name.strip_prefix(prefix) {
        if let Some(rest) = after_prefix(name, prefix) { // verus
            // prod: let end = rest.find([' ', '(']).unwrap_or(rest.len());
            let end = end_of_word(rest); let bytes = as_bytes(rest); // verus
            // prod: return Some(rest[..end].to_owned());
            return Some(owned(cut(rest, 0, end))); // verus
        }
    }
    // prod: if name.len() >= 5
    // prod: && name.as_bytes()[..5].eq_ignore_ascii_case(b"Geoid")
    // prod: && compound_geographic.is_some_and(|geographic| geographic.starts_with("NAD83"))
    // prod: {
    if width(name) >= 5 && same_letters(&as_bytes(name)[..5], "Geoid") && is_nad83(compound_geographic) { // verus
        // prod: let compact: String = name.chars().filter(|ch| *ch != ' ').collect();
        let compact = without_spaces(name); // verus
        // prod: let bytes = compact.as_bytes();
        let bytes = as_bytes(view(&compact)); // verus
        // prod: if compact.len() >= 9
        // prod: && bytes[..7].eq_ignore_ascii_case(b"Geoid20")
        if width(view(&compact)) >= 9 && same_letters(&bytes[..7], "Geoid20") // verus
            && bytes[7].is_ascii_digit()
            && bytes[8].is_ascii_digit()
        {
            // prod: return Some(format!("Geoid{}", &compact[7..]));
            return Some(geoid(rest_of(view(&compact), 7))); // verus
        }
        return Some(compact);
    }
    None
}
// verus-mirror:end wkt_las_geoid_name

#[verifier::external_body]
fn last_open(text: &str) -> (place: Option<usize>)
    ensures
        utf8(bytes_of(text)),
        place matches Some(at) ==> {
            &&& at + 2 <= bytes_of(text).len() <= isize::MAX
            &&& boundary(bytes_of(text), at as int)
            &&& bytes_of(text)[at + 1] == 0x28
        },
{
    text.rfind(" (")
}

#[verifier::external_body]
fn starts_and_ends(text: &str) -> (found: bool)
    ensures
        utf8(bytes_of(text)),
        found ==> bytes_of(text).len() > 0 && bytes_of(text)[0] == 0x28 && bytes_of(text).last() == 0x29,
{
    text.starts_with('(') && text.ends_with(')')
}

#[verifier::external_body]
fn normalize_axis(name: &str) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn name_of(abbreviation: &str) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn abbreviation_of(name: &str) -> String {
    unimplemented!()
}

// verus-mirror:start wkt_split_axis
// prod: fn split_axis(designation: &str) -> (String, String) {
// verus-begin
fn split_axis(designation: &str) -> (result: (String, String))
{
// verus-end
    // prod: if let Some(open) = designation.rfind(" (") {
    if let Some(open) = last_open(designation) { // verus
        // prod: if designation.ends_with(')') {
        if ends(designation, b')') { // verus
            // prod: let name = normalize_axis(&designation[..open]);
            let name = normalize_axis(cut(designation, 0, open)); // verus
            // prod: let abbreviation = designation[open + 2..designation.len() - 1].to_owned();
            let abbreviation = owned(cut(designation, open + 2, width(designation) - 1)); // verus
            return (name, abbreviation);
        }
    }
    // prod: if designation.starts_with('(') && designation.ends_with(')') && designation.len() >= 2 {
    if starts_and_ends(designation) && width(designation) >= 2 { // verus
        // prod: let abbreviation = designation[1..designation.len() - 1].to_owned();
        let abbreviation = owned(cut(designation, 1, width(designation) - 1)); // verus
        // prod: let name = match abbreviation.as_str() {
        // prod: "E" => "Easting".to_owned(),
        // prod: "N" => "Northing".to_owned(),
        // prod: "lat" => "Latitude".to_owned(),
        // prod: "lon" => "Longitude".to_owned(),
        // prod: _ => String::new(),
        // prod: };
        let name = name_of(view(&abbreviation)); // verus
        return (name, abbreviation);
    }
    let name = normalize_axis(designation);
    // prod: let abbreviation = if name == "Latitude" {
    // prod: "lat".to_owned()
    // prod: } else if name == "Longitude" {
    // prod: "lon".to_owned()
    // prod: } else if name == "Ellipsoidal height" {
    // prod: "h".to_owned()
    // prod: } else {
    // prod: String::new()
    // prod: };
    let abbreviation = abbreviation_of(view(&name)); // verus
    (name, abbreviation)
}
// verus-mirror:end wkt_split_axis

#[verifier::external_body]
fn find_code(name: &str) -> (place: Option<usize>)
    ensures
        utf8(bytes_of(name)),
        place matches Some(at) ==> {
            &&& at + 10 <= bytes_of(name).len() <= isize::MAX
            &&& boundary(bytes_of(name), at as int)
            &&& bytes_of(name)[at + 9] == 0x20
        },
{
    name.find(" (EPSG ID ")
}

#[verifier::external_body]
fn keep(name: &mut String, length: usize)
    requires
        boundary(bytes_of(held(old(name))), length as int),
{
    name.truncate(length)
}

fn code_in_name(mut name: String, identifiers: &mut Vec<String>) -> String {
                // verus-mirror:start wkt_code_in_name
                // prod: if let Some(pos) = name.find(" (EPSG ID ") {
                if let Some(pos) = find_code(view(&name)) { // verus
                    // prod: if name.ends_with(')') {
                    if ends(view(&name), b')') { // verus
                        // prod: let code = name[pos + " (EPSG ID ".len()..name.len() - 1].to_owned();
                        let code = owned(cut(view(&name), pos + 10, width(view(&name)) - 1)); // verus
                        // prod: name.truncate(pos);
                        keep(&mut name, pos); // verus
                        // prod: identifiers.push(Identifier::new("EPSG", code));
                        identifiers.push(code); // verus
                    }
                }
                // verus-mirror:end wkt_code_in_name
    name
}

#[verifier::external_body]
fn find_remark(remarks: &str) -> (place: Option<usize>)
    ensures
        place matches Some(at) ==> at + 17 <= bytes_of(remarks).len() <= isize::MAX && boundary(bytes_of(remarks), at + 17),
{
    remarks.find("PROJ CRS string: ")
}

#[verifier::external_body]
fn end_of_sentence(text: &str) -> (end: usize)
    ensures
        boundary(bytes_of(text), end as int),
{
    text.find(". ").unwrap_or(text.len())
}

fn extension_in(remarks: &str) -> Option<String> {
            // verus-mirror:start wkt_extension_in_remarks
            // prod: if let Some(start) = identified.remarks.find(PREFIX) {
            if let Some(start) = find_remark(remarks) { // verus
                // prod: let rest = &identified.remarks[start + PREFIX.len()..];
                let rest = rest_of(remarks, start + 17); // verus
                // prod: let end = rest.find(". ").unwrap_or(rest.len());
                let end = end_of_sentence(rest); let bytes = as_bytes(rest); // verus
                // prod: let extension = rest[..end].to_owned();
                let extension = owned(cut(rest, 0, end)); // verus
                // prod: if !extension.is_empty() {
                if !empty(view(&extension)) { // verus
                    // prod: identified.extension_proj4 = Some(extension);
                    return Some(extension); // verus
                }
            }
            // verus-mirror:end wkt_extension_in_remarks
    None
}

uninterp spec fn after_space(bytes: Seq<u8>, index: int) -> int;

#[verifier::external_body]
fn skip_space(text: &str, index: usize) -> (end: usize)
    requires
        boundary(bytes_of(text), index as int),
    ensures
        end == after_space(bytes_of(text), index as int),
        utf8(bytes_of(text)),
        bytes_of(text).len() <= isize::MAX,
        boundary(bytes_of(text), end as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn ci_starts(text: &str, prefix: &str) -> bool {
    unimplemented!()
}

struct FactoryError {
    code: u32,
}

struct WktNode {
    code: u32,
}

#[verifier::external_body]
fn parse_node(text: &str, start: usize, depth: usize) -> Result<(WktNode, usize), FactoryError>
    requires
        boundary(bytes_of(text), start as int),
{
    unimplemented!()
}

struct WktParser {
    code: u32,
}

impl WktParser {
    // verus-mirror:start wkt_vertcs_follows
    // prod: fn vertcs_follows(&self, wkt: &str, mut index: usize) -> bool {
    // verus-begin
    fn vertcs_follows(&self, wkt: &str, mut index: usize) -> (result: bool)
        requires
            boundary(bytes_of(wkt), index as int),
        ensures
            result ==> {
                let at = after_space(bytes_of(wkt), index as int);
                0 <= at < bytes_of(wkt).len() && bytes_of(wkt)[at] == 0x2C
            },
    {
    // verus-end
        index = skip_space(wkt, index);
        // prod: if !wkt[index..].starts_with(',') {
        if !starts(rest_of(wkt, index), b',') { // verus
            return false;
        }
        index = skip_space(wkt, index + 1);
        // prod: ci_starts(&wkt[index..], "VERTCS")
        ci_starts(rest_of(wkt, index), "VERTCS") // verus
    }
    // verus-mirror:end wkt_vertcs_follows
}

fn meridian_after_datum(wkt: &str, mut index: usize) -> Result<Option<WktNode>, FactoryError>
    requires
        boundary(bytes_of(wkt), index as int),
{
            // verus-mirror:start wkt_meridian_after_datum
            index = skip_space(wkt, index);
            // prod: if wkt[index..].starts_with(',') {
            if starts(rest_of(wkt, index), b',') { // verus
                index = skip_space(wkt, index + 1);
                // prod: if ci_starts(&wkt[index..], "PRIMEM") {
                if ci_starts(rest_of(wkt, index), "PRIMEM") { // verus
                    // prod: let (node, _) = parse_node(wkt, index, 0)?;
                    let (node, _) = parse_node(wkt, index, 0)?; return Ok(Some(node)); // verus
                    // prod: meridian = self.build_prime_meridian(&node, UnitOfMeasure::degree())?;
                }
            }
            // verus-mirror:end wkt_meridian_after_datum
    Ok(None)
}

fn vertical_after(parser: &WktParser, wkt: &str, start: usize) -> Result<Option<WktNode>, FactoryError>
    requires
        boundary(bytes_of(wkt), start as int),
{
    let mut index = start;
    if !parser.vertcs_follows(wkt, index) {
        return Ok(None);
    }
            // verus-mirror:start wkt_vertical_after
            index = skip_space(wkt, index);
            index = skip_space(wkt, index + 1);
            let (vertical_node, _) = parse_node(wkt, index, 0)?;
            // verus-mirror:end wkt_vertical_after
    Ok(Some(vertical_node))
}

} // verus!

fn main() {}
