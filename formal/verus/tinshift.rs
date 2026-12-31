use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::min ](a: f64, b: f64) -> f64
;

pub assume_specification[ <f64>::abs ](value: f64) -> f64
;

#[verifier::external_body]
struct Value;

impl Clone for Value {
    #[verifier::external_body]
    fn clone(&self) -> Self {
        unimplemented!()
    }
}

impl Value {
    #[verifier::external_body]
    fn as_object(&self) -> Option<&BTreeMap<String, Value>> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn as_array(&self) -> Option<&[Value]> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn as_str(&self) -> Option<&str> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn as_f64(&self) -> Option<f64> {
        unimplemented!()
    }
}

#[verifier::external_body]
proof fn a_string_is_ordered_as_its_text()
    ensures
        vstd::std_specs::btree::borrowed_key_ordering_matches::<String, str>(),
{
}

mod json {
    use super::*;

    #[verifier::external_body]
    pub fn parse(text: &str) -> Option<super::Value> {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn arr<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a [Value]> {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn req_str<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a str> {
        unimplemented!()
    }

    #[verifier::external_body]
    pub fn opt_str<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a str> {
        unimplemented!()
    }
}

#[verifier::external_body]
fn word(text: &str) -> u8 {
    unimplemented!()
}

#[verifier::external_body]
fn index_of(value: &Value) -> Option<usize> {
    unimplemented!()
}

#[verifier::external_body]
fn f64_bytes(bytes: &[u8], little: bool) -> Option<f64>
    requires
        bytes@.len() == 8,
{
    unimplemented!()
}

#[verifier::external_body]
fn infinity() -> f64 {
    f64::INFINITY
}

#[verifier::external_body]
fn outside(l1: f64, l2: f64, l3: f64) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn squared(x1: f64, y1: f64, x2: f64, y2: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn dist_segment(x: f64, y: f64, x1: f64, y1: f64, x2: f64, y2: f64, dist12: f64) -> f64 {
    unimplemented!()
}

const EPS: f64 = 1e-10;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fallback {
    None,
    NearestSide,
    NearestCentroid,
}

struct Header {
    file_type: String,
    format_version: String,
    input_crs: String,
    output_crs: String,
}

impl Header {
    #[verifier::external_body]
    fn default() -> Self {
        unimplemented!()
    }
}

enum CreateError {
    IllegalValue(&'static str),
}

struct Tin {
    header: Header,
    horizontal: bool,
    vertical: bool,
    columns: usize,
    vertices: Vec<f64>,
    triangles: Vec<[usize; 3]>,
    fallback: Fallback,
}

impl Tin {
    spec fn count(self) -> int {
        self.vertices@.len() as int / self.columns as int
    }

    spec fn known(self, triangle: [usize; 3]) -> bool {
        forall|k: int| 0 <= k < 3 ==> #[trigger] triangle@[k] < self.count()
    }

    spec fn wf(self) -> bool {
        &&& self.columns == 2 + (if self.horizontal { 2int } else { 0 }) + (if self.vertical { 1int } else { 0 })
        &&& self.vertices@.len() as int % self.columns as int == 0
        &&& forall|t: int, k: int| 0 <= t < self.triangles@.len() && 0 <= k < 3 ==>
            #[trigger] self.triangles@[t]@[k] < self.count()
    }

    proof fn in_vertices(self, index: int, column: int)
        requires
            self.columns > 0,
            0 <= index < self.count(),
            0 <= column < self.columns,
        ensures
            0 <= index * self.columns,
            index * self.columns + column < self.vertices@.len() <= usize::MAX,
    {
        let width = self.columns as int;
        let count = self.count();
        assert(self.vertices.len() == self.vertices@.len());
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(self.vertices@.len() as int, width);
        assert(0 <= index * width) by (nonlinear_arith) requires 0 <= index, 0 < width;
        assert(index * width + width <= width * count) by (nonlinear_arith) requires index + 1 <= count, 0 < width;
    }

    // verus-mirror:start tin_vertex
    // prod: fn vertex(&self, index: usize, column: usize) -> f64 {
    // verus-begin
    fn vertex(&self, index: usize, column: usize) -> f64
        requires
            self.wf(),
            index < self.count(),
            column < self.columns,
    {
        proof { self.in_vertices(index as int, column as int); }
    // verus-end
        self.vertices[index * self.columns + column]
    }
    // verus-mirror:end tin_vertex

    // verus-mirror:start tin_apply
    // prod: fn apply(&self, x: f64, y: f64, z: f64, forward: bool) -> Option<(f64, f64, f64)> {
    // verus-begin
    fn apply(&self, x: f64, y: f64, z: f64, forward: bool) -> Option<(f64, f64, f64)>
        requires
            self.wf(),
    {
    // verus-end
        let (l1, l2, l3, triangle) = find_triangle(self, x, y, forward)?;
        let [i1, i2, i3] = triangle;
        let (x_out, y_out) = if self.horizontal {
            let col_x = if forward { 2 } else { 0 };
            let col_y = if forward { 3 } else { 1 };
            (
                self.vertex(i1, col_x) * l1
                    + self.vertex(i2, col_x) * l2
                    + self.vertex(i3, col_x) * l3,
                self.vertex(i1, col_y) * l1
                    + self.vertex(i2, col_y) * l2
                    + self.vertex(i3, col_y) * l3,
            )
        } else {
            (x, y)
        };
        let z_out = if self.vertical {
            let column = if self.horizontal { 4 } else { 2 };
            let delta = self.vertex(i1, column) * l1
                + self.vertex(i2, column) * l2
                + self.vertex(i3, column) * l3;
            if forward {
                z + delta
            } else {
                z - delta
            }
        } else {
            z
        };
        Some((x_out, y_out, z_out))
    }
    // verus-mirror:end tin_apply
}

// verus-mirror:start tin_find_triangle
// prod: fn find_triangle(tin: &Tin, x: f64, y: f64, forward: bool) -> Option<(f64, f64, f64, [usize; 3])> {
// verus-begin
fn find_triangle(tin: &Tin, x: f64, y: f64, forward: bool) -> (result: Option<(f64, f64, f64, [usize; 3])>)
    requires
        tin.wf(),
    ensures
        result matches Some((_, _, _, triangle)) ==> tin.triangles@.contains(triangle) && tin.known(triangle),
{
// verus-end
    let col_x = if tin.horizontal && !forward { 2 } else { 0 };
    let col_y = if tin.horizontal && !forward { 3 } else { 1 };
    // prod: for triangle in &tin.triangles {
    // verus-begin
    for triangle in it: &tin.triangles
        invariant
            tin.wf(),
            col_x < tin.columns,
            col_y < tin.columns,
            it.seq() == tin.triangles@.as_ref(),
    {
        assert(*triangle == tin.triangles@[it.index()]);
    // verus-end
        if let Some((l1, l2, l3)) = barycentric(tin, *triangle, col_x, col_y, x, y, true) {
            return Some((l1, l2, l3, *triangle));
        }
    }
    if tin.fallback == Fallback::None {
        return None;
    }
    // prod: let mut best_d2 = f64::INFINITY;
    let mut best_d2 = infinity(); // verus
    let mut best: Option<[usize; 3]> = None;
    // prod: for triangle in &tin.triangles {
    // verus-begin
    for triangle in it: &tin.triangles
        invariant
            tin.wf(),
            col_x < tin.columns,
            col_y < tin.columns,
            it.seq() == tin.triangles@.as_ref(),
            best matches Some(near) ==> tin.triangles@.contains(near) && tin.known(near),
    {
        assert(*triangle == tin.triangles@[it.index()]);
    // verus-end
        let [i1, i2, i3] = *triangle;
        let x1 = tin.vertex(i1, col_x);
        let y1 = tin.vertex(i1, col_y);
        let x2 = tin.vertex(i2, col_x);
        let y2 = tin.vertex(i2, col_y);
        let x3 = tin.vertex(i3, col_x);
        let y3 = tin.vertex(i3, col_y);
        let dist12 = squared(x1, y1, x2, y2);
        let dist23 = squared(x2, y2, x3, y3);
        let dist13 = squared(x1, y1, x3, y3);
        if dist12 < EPS || dist23 < EPS || dist13 < EPS {
            continue;
        }
        let d2 = match tin.fallback {
            Fallback::NearestSide => dist_segment(x, y, x1, y1, x2, y2, dist12)
                .min(dist_segment(x, y, x2, y2, x3, y3, dist23))
                .min(dist_segment(x, y, x1, y1, x3, y3, dist13)),
            Fallback::NearestCentroid => {
                let cx = (x1 + x2 + x3) / 3.0;
                let cy = (y1 + y2 + y3) / 3.0;
                squared(x, y, cx, cy)
            }
            Fallback::None => continue,
        };
        if d2 < best_d2 {
            best_d2 = d2;
            best = Some(*triangle);
        }
    }
    let triangle = best?;
    let (l1, l2, l3) = barycentric(tin, triangle, col_x, col_y, x, y, false)?;
    Some((l1, l2, l3, triangle))
}
// verus-mirror:end tin_find_triangle

// verus-mirror:start tin_barycentric
fn barycentric(
    tin: &Tin,
    triangle: [usize; 3],
    col_x: usize,
    col_y: usize,
    x: f64,
    y: f64,
    inside: bool,
) -> Option<(f64, f64, f64)>
    // verus-begin
    requires
        tin.wf(),
        tin.known(triangle),
        col_x < tin.columns,
        col_y < tin.columns,
    // verus-end
{
    let [i1, i2, i3] = triangle;
    let x1 = tin.vertex(i1, col_x);
    let y1 = tin.vertex(i1, col_y);
    let x2 = tin.vertex(i2, col_x);
    let y2 = tin.vertex(i2, col_y);
    let x3 = tin.vertex(i3, col_x);
    let y3 = tin.vertex(i3, col_y);
    let det = (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3);
    if det.abs() < EPS {
        return None;
    }
    let l1 = ((y2 - y3) * (x - x3) + (x3 - x2) * (y - y3)) / det;
    let l2 = ((y3 - y1) * (x - x3) + (x1 - x3) * (y - y3)) / det;
    let l3 = 1.0 - l1 - l2;
    // prod: if inside && !(l1 >= -EPS && l1 <= 1.0 + EPS && l2 >= -EPS && l2 <= 1.0 + EPS && l3 >= -EPS) {
    if inside && outside(l1, l2, l3) { // verus
        return None;
    }
    Some((l1, l2, l3))
}
// verus-mirror:end tin_barycentric

// verus-mirror:start tin_parse_json
// prod: fn parse_json(text: &str) -> Option<Tin> {
// verus-begin
fn parse_json(text: &str) -> (result: Option<Tin>)
    ensures
        result matches Some(tin) ==> tin.wf(),
{
// verus-end
    let root = json::parse(text)?.as_object()?.clone();
    if json::req_str(&root, "file_type")? != "triangulation_file" {
        return None;
    }
    let version = json::req_str(&root, "format_version")?;
    // prod: if !version.starts_with("1.") {
    if word(version) == 0 { // verus
        return None;
    }
    let mut fallback = Fallback::None;
    proof { a_string_is_ordered_as_its_text(); } // verus
    if root.contains_key("fallback_strategy") {
        if version != "1.1" {
            return None;
        }
        // prod: fallback = match json::opt_str(&root, "fallback_strategy")? {
        fallback = match word(json::opt_str(&root, "fallback_strategy")?) { // verus
            // prod: "nearest_side" => Fallback::NearestSide,
            1 => Fallback::NearestSide, // verus
            // prod: "nearest_centroid" => Fallback::NearestCentroid,
            2 => Fallback::NearestCentroid, // verus
            // prod: "none" => Fallback::None,
            3 => Fallback::None, // verus
            _ => return None,
        };
    }
    let mut horizontal = false;
    let mut vertical = false;
    for item in json::arr(&root, "transformed_components")? {
        // prod: match item.as_str()? {
        match word(item.as_str()?) { // verus
            // prod: "horizontal" => horizontal = true,
            1 => horizontal = true, // verus
            // prod: "vertical" => vertical = true,
            2 => vertical = true, // verus
            _ => return None,
        }
    }
    let columns = json::arr(&root, "vertices_columns")?;
    let mut source_x = None;
    let mut source_y = None;
    let mut source_z = None;
    let mut target_x = None;
    let mut target_y = None;
    let mut target_z = None;
    let mut offset_z = None;
    for (index, column) in columns.iter().enumerate() {
        // prod: match column.as_str()? {
        match word(column.as_str()?) { // verus
            // prod: "source_x" => source_x = Some(index),
            1 => source_x = Some(index), // verus
            // prod: "source_y" => source_y = Some(index),
            2 => source_y = Some(index), // verus
            // prod: "source_z" => source_z = Some(index),
            3 => source_z = Some(index), // verus
            // prod: "target_x" => target_x = Some(index),
            4 => target_x = Some(index), // verus
            // prod: "target_y" => target_y = Some(index),
            5 => target_y = Some(index), // verus
            // prod: "target_z" => target_z = Some(index),
            6 => target_z = Some(index), // verus
            // prod: "offset_z" => offset_z = Some(index),
            7 => offset_z = Some(index), // verus
            _ => {}
        }
    }
    let source_x = source_x?;
    let source_y = source_y?;
    if horizontal && (target_x.is_none() || target_y.is_none()) {
        return None;
    }
    if vertical && offset_z.is_none() && (source_z.is_none() || target_z.is_none()) {
        return None;
    }
    let tri_cols = json::arr(&root, "triangles_columns")?;
    let mut i1 = None;
    let mut i2 = None;
    let mut i3 = None;
    for (index, column) in tri_cols.iter().enumerate() {
        // prod: match column.as_str()? {
        match word(column.as_str()?) { // verus
            // prod: "idx_vertex1" => i1 = Some(index),
            1 => i1 = Some(index), // verus
            // prod: "idx_vertex2" => i2 = Some(index),
            2 => i2 = Some(index), // verus
            // prod: "idx_vertex3" => i3 = Some(index),
            3 => i3 = Some(index), // verus
            _ => {}
        }
    }
    let (i1, i2, i3) = (i1?, i2?, i3?);
    let mut stored = 2;
    if horizontal {
        stored += 2;
    }
    if vertical {
        stored += 1;
    }
    let mut vertices = Vec::new();
    let raw = json::arr(&root, "vertices")?;
    // prod: for vertex in raw {
    // verus-begin
    for vertex in it: raw
        invariant
            vertices@.len() == it.index() * stored,
            stored == 2 + (if horizontal { 2int } else { 0 }) + (if vertical { 1int } else { 0 }),
            it.seq().len() == raw@.len(),
    {
        assert((it.index() + 1) * stored == it.index() * stored + stored) by (nonlinear_arith);
    // verus-end
        let row = vertex.as_array()?;
        if row.len() != columns.len() {
            return None;
        }
        vertices.push(row.get(source_x)?.as_f64()?);
        vertices.push(row.get(source_y)?.as_f64()?);
        if horizontal {
            vertices.push(row.get(target_x?)?.as_f64()?);
            vertices.push(row.get(target_y?)?.as_f64()?);
        }
        if vertical {
            if let Some(offset) = offset_z {
                vertices.push(row.get(offset)?.as_f64()?);
            } else {
                let source = row.get(source_z?)?.as_f64()?;
                let target = row.get(target_z?)?.as_f64()?;
                vertices.push(target - source);
            }
        }
    }
    let mut triangles = Vec::new();
    for triangle in json::arr(&root, "triangles")?
        // verus-begin
        invariant
            forall|t: int, k: int| 0 <= t < triangles@.len() && 0 <= k < 3 ==> #[trigger] triangles@[t]@[k] < raw@.len(),
        // verus-end
    {
        let row = triangle.as_array()?;
        if row.len() != tri_cols.len() {
            return None;
        }
        let a = index_of(row.get(i1)?)?;
        let b = index_of(row.get(i2)?)?;
        let c = index_of(row.get(i3)?)?;
        if a >= raw.len() || b >= raw.len() || c >= raw.len() {
            return None;
        }
        triangles.push([a, b, c]);
    }
    let text_of = |key: &str| {
        proof { a_string_is_ordered_as_its_text(); } // verus
        root.get(key)
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    let header = Header {
        file_type: text_of("file_type"),
        format_version: version.to_owned(),
        input_crs: text_of("input_crs"),
        output_crs: text_of("output_crs"),
    };
    assert(vertices@.len() as int % stored as int == 0 && vertices@.len() as int / stored as int == raw@.len()) by { // verus
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(vertices@.len() as int, stored as int, raw@.len() as int, 0); // verus
        assert(raw@.len() * stored == stored * raw@.len()) by (nonlinear_arith); // verus
    } // verus
    Some(Tin {
        header,
        horizontal,
        vertical,
        columns: stored,
        vertices,
        triangles,
        fallback,
    })
}
// verus-mirror:end tin_parse_json

// verus-mirror:start tin_gpkg_xy
fn gpkg_xy(blob: &[u8]) -> Option<(f64, f64)> {
    if blob.len() < 8 || blob[0] != b'G' || blob[1] != b'P' {
        return None;
    }
    let envelope = (blob[3] >> 1) & 0b111;
    let extra: usize = match envelope {
        0 => 0,
        1 => 32,
        2 | 3 => 48,
        4 => 64,
        _ => return None,
    };
    let wkb = 8 + extra;
    let order = *blob.get(wkb)?;
    let little = order == 1;
    let x = f64_bytes(blob.get(wkb + 5..wkb + 13)?, little)?;
    let y = f64_bytes(blob.get(wkb + 13..wkb + 21)?, little)?;
    Some((x, y))
}
// verus-mirror:end tin_gpkg_xy

// verus-mirror:start tin_lookup_fid
// prod: fn lookup_fid(map: &[(i64, usize)], fid: i64) -> Result<usize, CreateError> {
// verus-begin
fn lookup_fid(map: &[(i64, usize)], fid: i64) -> (result: Result<usize, CreateError>)
    ensures
        result matches Ok(index) ==> exists|k: int| 0 <= k < map@.len() && (#[trigger] map@[k]).1 == index,
{
// verus-end
    map.iter()
        // prod: .find(|(key, _)| *key == fid)
        // prod: .map(|(_, index)| *index)
        // verus-begin
        .find(|entry: &&(i64, usize)| -> (found: bool) { entry.0 == fid })
        .map(|entry: &(i64, usize)| -> (index: usize) ensures index == entry.1, { entry.1 })
        // verus-end
        .ok_or(CreateError::IllegalValue("file"))
}
// verus-mirror:end tin_lookup_fid

fn load_gpkg_rows(
    horizontal: bool,
    vertical: bool,
    fallback: Fallback,
    has: impl Fn(&str) -> bool,
    rows: Vec<Result<(i64, Vec<u8>, Vec<f64>), CreateError>>,
    mapped: Vec<Result<(i64, i64, i64), CreateError>>,
) -> (result: Result<Tin, CreateError>)
    requires
        forall|column: &str| #[trigger] call_requires(has, (column,)),
    ensures
        result matches Ok(tin) ==> tin.wf(),
{
// verus-mirror:start tin_load_gpkg
    let stored = 2 + if horizontal { 2 } else { 0 } + if vertical { 1 } else { 0 };
    // prod: let mut statement = connection
    // prod: .prepare(&select)
    // prod: .map_err(|_| CreateError::IllegalValue("file"))?;
    let mut fid_to_index = Vec::new();
    let mut vertices = Vec::new();
    // prod: let rows = statement
    // prod: .query_map([], |row| {
    // prod: let fid: i64 = row.get(0)?;
    // prod: let geom: Vec<u8> = row.get(1)?;
    // prod: let mut extras = Vec::new();
    // prod: for column in 0..extra_count {
    // prod: extras.push(row.get::<_, f64>(2 + column)?);
    // prod: }
    // prod: Ok((fid, geom, extras))
    // prod: })
    // prod: .map_err(|_| CreateError::IllegalValue("file"))?;
    // prod: for row in rows {
    // verus-begin

    for row in it: rows
        invariant
            stored == 2 + (if horizontal { 2int } else { 0 }) + (if vertical { 1int } else { 0 }),
            vertices@.len() == it.index() * stored,
            fid_to_index@.len() == it.index(),
            forall|n: int| 0 <= n < fid_to_index@.len() ==> (#[trigger] fid_to_index@[n]).1 < it.index(),
            forall|column: &str| #[trigger] call_requires(has, (column,)),
    {
        proof {
            assert((it.index() + 1) * stored == it.index() * stored + stored) by (nonlinear_arith);
            assert(vertices@.len() as int / stored as int == it.index()) by {
                assert(it.index() * stored == stored * it.index()) by (nonlinear_arith);
                vstd::arithmetic::div_mod::lemma_div_multiples_vanish(it.index(), stored as int);
            }
        }
    // verus-end
        let (fid, geom, extras) = row.map_err(|_| CreateError::IllegalValue("file"))?;
        let (x, y) = gpkg_xy(&geom).ok_or(CreateError::IllegalValue("file"))?;
        let index = vertices.len() / stored;
        fid_to_index.push((fid, index));
        vertices.push(x);
        vertices.push(y);
        if horizontal {
            vertices.push(*extras.first().ok_or(CreateError::IllegalValue("file"))?);
            vertices.push(*extras.get(1).ok_or(CreateError::IllegalValue("file"))?);
        }
        if vertical {
            if has("offset_z") {
                let offset = *extras.last().ok_or(CreateError::IllegalValue("file"))?;
                vertices.push(offset);
            } else {
                let base = if horizontal { 2 } else { 0 };
                let source = *extras.get(base).ok_or(CreateError::IllegalValue("file"))?;
                let target = *extras
                    .get(base + 1)
                    .ok_or(CreateError::IllegalValue("file"))?;
                vertices.push(target - source);
            }
        }
    }
    let mut triangles = Vec::new();
    let ghost count = fid_to_index@.len(); // verus
    // prod: let mut tri = connection
    // prod: .prepare("SELECT idx_vertex1, idx_vertex2, idx_vertex3 FROM triangles_def")
    // prod: .map_err(|_| CreateError::IllegalValue("file"))?;
    // prod: let mapped = tri
    // prod: .query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
    // prod: .map_err(|_| CreateError::IllegalValue("file"))?;
    // prod: for item in mapped {
    // verus-begin
    for item in it: mapped
        invariant
            fid_to_index@.len() == count,
            forall|n: int| 0 <= n < fid_to_index@.len() ==> (#[trigger] fid_to_index@[n]).1 < count,
            forall|t: int, n: int| 0 <= t < triangles@.len() && 0 <= n < 3 ==> #[trigger] triangles@[t]@[n] < count,
    {
    // verus-end
        let (a, b, c): (i64, i64, i64) = item.map_err(|_| CreateError::IllegalValue("file"))?;
        triangles.push([
            lookup_fid(&fid_to_index, a)?,
            lookup_fid(&fid_to_index, b)?,
            lookup_fid(&fid_to_index, c)?,
        ]);
    }
    // verus-begin
    assert(vertices@.len() as int % stored as int == 0 && vertices@.len() as int / stored as int == count) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(vertices@.len() as int, stored as int, count as int, 0);
        assert(count * stored == stored * count) by (nonlinear_arith);
    }
    // verus-end
    if vertices.is_empty() || triangles.is_empty() {
        return Err(CreateError::IllegalValue("file"));
    }
    Ok(Tin {
        header: Header::default(),
        horizontal,
        vertical,
        columns: stored,
        vertices,
        triangles,
        fallback,
    })
}
// verus-mirror:end tin_load_gpkg

} // verus!

fn main() {}
