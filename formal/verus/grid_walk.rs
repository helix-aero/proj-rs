use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::is_finite ](value: f64) -> bool
;

const MAX_ITER: i32 = 10;

#[verifier::external_body]
const TOL2: f64 = 1e-12 * 1e-12;

enum TransformError {
    OutsideGrid,
    NonFinite,
}

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

#[derive(Clone, Copy)]
enum Way {
    Forward,
    Inverse,
}

#[derive(Clone, Copy)]
enum Pass {
    Full,
    Vertical,
}

#[derive(Clone, Copy)]
enum Prepare {
    Run,
    Skip,
}

#[derive(Clone, Copy)]
enum Height {
    Keep,
    Skip,
}

#[derive(Clone, Copy, PartialEq)]
enum Domain {
    Geographic,
    Projected,
}

enum Interp {
    FromGrid,
    Bilinear,
    Biquadratic,
}

#[derive(Clone, Copy)]
enum Eps {
    Horizontal,
    Strict,
}

#[derive(Clone, Copy)]
struct Extent {
    geographic: bool,
    west: f64,
    south: f64,
}

struct Node {
    extent: Extent,
    vertical: Option<usize>,
}

uninterp spec fn full(node: Node) -> bool;

enum Hit {
    Null,
    Grid(usize),
}

struct GridSet {
    nodes: Vec<Node>,
    null: bool,
}

impl GridSet {
    spec fn wf(self) -> bool {
        forall|id: int| 0 <= id < self.nodes@.len() ==> full(#[trigger] self.nodes@[id])
    }

    #[verifier::external_body]
    fn locate(&self, x: f64, y: f64, eps_mode: Eps) -> (result: Option<Hit>)
        ensures
            result matches Some(Hit::Grid(id)) ==> id < self.nodes@.len(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn locate_type(&self, kind: &str, x: f64, y: f64) -> (result: Option<Hit>)
        ensures
            result matches Some(Hit::Grid(id)) ==> id < self.nodes@.len(),
    {
        unimplemented!()
    }
}

spec fn all_wf(sets: &[GridSet]) -> bool {
    forall|k: int| 0 <= k < sets@.len() ==> (#[trigger] sets@[k]).wf()
}

enum Located<'a> {
    Null,
    At(&'a GridSet, usize),
}

impl Located<'_> {
    spec fn wf(self) -> bool {
        self matches Located::At(set, id) ==> set.wf() && id < set.nodes@.len()
    }
}

struct Plan {
    bilinear: bool,
}

struct Shift {
    x: f64,
    y: f64,
    z: f64,
}

struct Mix {
    geog3d: bool,
    horizontal: bool,
}

struct Model {
    main: String,
    aux: String,
    mix: Mix,
    interpolation: Interp,
    height: Height,
    space: Domain,
}

struct Horizontal {
    prepare: Prepare,
}

struct Vertical {
    multiplier: f64,
    t_epoch: f64,
    t_final: f64,
    prepare: Prepare,
}

struct Generic {
    model: Model,
}

struct XyzShift {
    multiplier: f64,
}

#[verifier::external_body]
fn all_null(sets: &[GridSet]) -> bool {
    sets.iter().all(|set| set.null)
}

#[verifier::external_body]
fn same_set(left: &GridSet, right: &GridSet) -> bool {
    std::ptr::eq(left, right)
}

#[verifier::external_body]
fn enter(prepare: Prepare, way: Way, coord: Coord) -> Result<Coord, TransformError> {
    unimplemented!()
}

#[verifier::external_body]
fn entered(model: &Model, way: Way, coord: Coord) -> Result<Coord, TransformError> {
    unimplemented!()
}

#[verifier::external_body]
fn in_window(t_final: f64, t_epoch: f64, t: f64) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn adjlon(lon: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn h_normalize(extent: Extent, lon: f64, lat: f64) -> (f64, f64) {
    unimplemented!()
}

#[verifier::external_body]
fn normalize_xy(extent: Extent, x: f64, y: f64) -> (f64, f64) {
    unimplemented!()
}

#[verifier::external_body]
fn translation_bands(node: &Node) -> (usize, usize, usize) {
    unimplemented!()
}

#[verifier::external_body]
fn h_interpolate(node: &Node, east: f64, north: f64) -> Option<(f64, f64)>
    requires
        full(*node),
{
    unimplemented!()
}

#[verifier::external_body]
fn bilinear_sample(node: &Node, sample: usize, lon: f64, lat: f64) -> Result<f64, TransformError>
    requires
        full(*node),
{
    unimplemented!()
}

#[verifier::external_body]
fn g_interpolate(set: &GridSet, id: usize, xy: (f64, f64), plan: &Plan) -> Option<Shift>
    requires
        id < set.nodes@.len(),
        full(set.nodes@[id as int]),
{
    unimplemented!()
}

#[verifier::external_body]
fn plan_for(set: &GridSet, id: usize, kind: &str, interp: &Interp, height: Height) -> Option<Plan>
    requires
        id < set.nodes@.len(),
{
    unimplemented!()
}

// verus-mirror:start grid_find_horizontal
// prod: fn find_horizontal(sets: &[GridSet], x: f64, y: f64) -> Option<Located<'_>> {
// verus-begin
fn find_horizontal(sets: &[GridSet], x: f64, y: f64) -> (result: Option<Located<'_>>)
    requires
        all_wf(sets),
    ensures
        result matches Some(located) ==> located.wf(),
{
// verus-end
    // prod: for set in sets {
    // verus-begin
    for set in it: sets
        invariant
            all_wf(sets),
            it.seq() == sets@.as_ref(),
    {
        assert(*set == sets@[it.index()]);
    // verus-end
        if let Some(hit) = set.locate(x, y, Eps::Horizontal) {
            return Some(match hit {
                Hit::Null => Located::Null,
                Hit::Grid(id) => Located::At(set, id),
            });
        }
    }
    None
}
// verus-mirror:end grid_find_horizontal

// verus-mirror:start grid_find_vertical
// prod: fn find_vertical(sets: &[GridSet], x: f64, y: f64) -> Option<Located<'_>> {
// verus-begin
fn find_vertical(sets: &[GridSet], x: f64, y: f64) -> (result: Option<Located<'_>>)
    requires
        all_wf(sets),
    ensures
        result matches Some(located) ==> located.wf(),
{
// verus-end
    // prod: for set in sets {
    // verus-begin
    for set in it: sets
        invariant
            all_wf(sets),
            it.seq() == sets@.as_ref(),
    {
        assert(*set == sets@[it.index()]);
    // verus-end
        if let Some(hit) = set.locate(x, y, Eps::Strict) {
            return Some(match hit {
                Hit::Null => Located::Null,
                Hit::Grid(id) => Located::At(set, id),
            });
        }
    }
    None
}
// verus-mirror:end grid_find_vertical

// verus-mirror:start grid_find_typed
// prod: fn find_typed<'a>(sets: &'a [GridSet], kind: &str, x: f64, y: f64) -> Option<Located<'a>> {
// verus-begin
fn find_typed<'a>(sets: &'a [GridSet], kind: &str, x: f64, y: f64) -> (result: Option<Located<'a>>)
    requires
        all_wf(sets),
    ensures
        result matches Some(located) ==> located.wf(),
{
// verus-end
    // prod: for set in sets {
    // verus-begin
    for set in it: sets
        invariant
            all_wf(sets),
            it.seq() == sets@.as_ref(),
    {
        assert(*set == sets@[it.index()]);
    // verus-end
        if let Some(hit) = set.locate_type(kind, x, y) {
            return Some(match hit {
                Hit::Null => Located::Null,
                Hit::Grid(id) => Located::At(set, id),
            });
        }
    }
    None
}
// verus-mirror:end grid_find_typed

// verus-mirror:start grid_v_sample
// prod: fn v_sample(node: &Node, lon: f64, lat: f64) -> Result<f64, TransformError> {
// verus-begin
fn v_sample(node: &Node, lon: f64, lat: f64) -> (result: Result<f64, TransformError>)
    requires
        full(*node),
{
// verus-end
    bilinear_sample(node, node.vertical.unwrap_or(0), lon, lat)
}
// verus-mirror:end grid_v_sample

// verus-mirror:start grid_delta
// prod: fn grid_delta(
// prod: shift: &XyzShift,
// prod: sets: &[GridSet],
// prod: lam: f64,
// prod: phi: f64,
// prod: ) -> Result<(f64, f64, f64), TransformError> {
// verus-begin
fn grid_delta(
    shift: &XyzShift,
    sets: &[GridSet],
    lam: f64,
    phi: f64,
) -> (result: Result<(f64, f64, f64), TransformError>)
    requires
        all_wf(sets),
{
// verus-end
    let Some(located) = find_horizontal(sets, lam, phi) else {
        return Err(TransformError::OutsideGrid);
    };
    let Located::At(set, id) = located else {
        return Ok((0.0, 0.0, 0.0));
    };
    let node = &set.nodes[id];
    let (x_band, y_band, z_band) = translation_bands(node);
    let scale = shift.multiplier;
    Ok((
        bilinear_sample(node, x_band, lam, phi)? * scale,
        bilinear_sample(node, y_band, lam, phi)? * scale,
        bilinear_sample(node, z_band, lam, phi)? * scale,
    ))
}
// verus-mirror:end grid_delta

impl Vertical {
    // verus-mirror:start vertical_shift
    // prod: fn shift(&self, sets: &[GridSet], coord: Coord, way: Way) -> Result<Coord, TransformError> {
    // verus-begin
    fn shift(&self, sets: &[GridSet], coord: Coord, way: Way) -> (result: Result<Coord, TransformError>)
        requires
            all_wf(sets),
    {
    // verus-end
        let inverse = matches!(way, Way::Inverse);
        if !in_window(self.t_final, self.t_epoch, coord.t) {
            return Ok(coord);
        }
        let coord = enter(self.prepare, way, coord)?;
        if sets.is_empty() {
            return Ok(coord);
        }
        let Some(located) = find_vertical(sets, coord.x, coord.y) else {
            return Err(TransformError::OutsideGrid);
        };
        let Located::At(set, id) = located else {
            return Ok(coord);
        };
        let value = v_sample(&set.nodes[id], coord.x, coord.y)? * self.multiplier;
        let z = if inverse {
            coord.z - value
        } else {
            coord.z + value
        };
        Ok(Coord {
            x: coord.x,
            y: coord.y,
            z,
            t: coord.t,
        })
    }
    // verus-mirror:end vertical_shift
}

impl Horizontal {
    // verus-mirror:start horizontal_apply
    // prod: fn apply(&self, sets: &[GridSet], coord: Coord, way: Way) -> Result<Coord, TransformError> {
    // verus-begin
    fn apply(&self, sets: &[GridSet], coord: Coord, way: Way) -> (result: Result<Coord, TransformError>)
        requires
            all_wf(sets),
    {
    // verus-end
        let inverse = matches!(way, Way::Inverse);
        // prod: if !sets.is_empty() && sets.iter().all(|set| set.null) {
        if sets.len() != 0 && all_null(sets) { // verus
            return Ok(coord);
        }
        let coord = enter(self.prepare, way, coord)?;
        // prod: if sets.is_empty() {
        if sets.len() == 0 { // verus
            return Ok(coord);
        }
        let Some(located) = find_horizontal(sets, coord.x, coord.y) else {
            return Err(TransformError::OutsideGrid);
        };
        let Located::At(mut set, mut id) = located else {
            return Ok(coord);
        };
        let (mut east, mut north) = h_normalize(set.nodes[id].extent, coord.x, coord.y);
        let Some((dlon, dlat)) = h_interpolate(&set.nodes[id], east, north) else {
            return Err(TransformError::OutsideGrid);
        };
        if !inverse {
            return Ok(Coord {
                x: coord.x + dlon,
                y: coord.y + dlat,
                z: coord.z,
                t: coord.t,
            });
        }
        let mut guess_e = east - dlon;
        let mut guess_n = north - dlat;
        let mut left = MAX_ITER;
        while left > 0
            // verus-begin
            invariant
                all_wf(sets),
                set.wf(),
                id < set.nodes@.len(),
                0 <= left <= MAX_ITER,
            decreases left,
            // verus-end
        {
            match h_interpolate(&set.nodes[id], guess_e, guess_n) {
                None => {
                    let lon = guess_e + set.nodes[id].extent.west;
                    let lat = guess_n + set.nodes[id].extent.south;
                    let Some(Located::At(next, next_id)) = find_horizontal(sets, lon, lat) else {
                        break;
                    };
                    // prod: if next_id == id && std::ptr::eq(next, set) {
                    if next_id == id && same_set(next, set) { // verus
                        break;
                    }
                    set = next;
                    id = next_id;
                    let extent = set.nodes[id].extent;
                    guess_e = lon - extent.west;
                    guess_n = lat - extent.south;
                    (east, north) = h_normalize(extent, coord.x, coord.y);
                    left -= 1;
                }
                Some((shift_e, shift_n)) => {
                    let dif_e = guess_e + shift_e - east;
                    let dif_n = guess_n + shift_n - north;
                    guess_e -= dif_e;
                    guess_n -= dif_n;
                    left -= 1;
                    if dif_e * dif_e + dif_n * dif_n <= TOL2 {
                        break;
                    }
                }
            }
        }
        if left == 0 {
            return Err(TransformError::OutsideGrid);
        }
        let extent = set.nodes[id].extent;
        Ok(Coord {
            x: adjlon(guess_e + extent.west),
            y: guess_n + extent.south,
            z: coord.z,
            t: coord.t,
        })
    }
    // verus-mirror:end horizontal_apply
}

impl Generic {
    // verus-mirror:start generic_apply
    // prod: fn apply(&self, sets: &[GridSet], coord: Coord, way: Way) -> Result<Coord, TransformError> {
    // verus-begin
    fn apply(&self, sets: &[GridSet], coord: Coord, way: Way) -> (result: Result<Coord, TransformError>)
        requires
            all_wf(sets),
    {
    // verus-end
        let coord = if self.model.space == Domain::Projected {
            if !coord.x.is_finite() || !coord.y.is_finite() || !coord.z.is_finite() {
                return Err(TransformError::NonFinite);
            }
            coord
        } else {
            enter(Prepare::Run, way, coord)?
        };
        if sets.is_empty() || self.model.main.is_empty() {
            return Err(TransformError::OutsideGrid);
        }
        let vertical_only = !(self.model.mix.geog3d || self.model.mix.horizontal);
        let mut kind = self.model.main.clone();
        let mut found_3d = false;
        let located = match find_typed(sets, &kind, coord.x, coord.y) {
            Some(hit) => {
                if self.model.mix.geog3d {
                    found_3d = true;
                }
                hit
            }
            None if self.model.mix.geog3d && self.model.mix.horizontal => {
                kind = "HORIZONTAL_OFFSET".to_owned();
                find_typed(sets, &kind, coord.x, coord.y).ok_or(TransformError::OutsideGrid)?
            }
            None => return Err(TransformError::OutsideGrid),
        };
        let pass = if vertical_only {
            Pass::Vertical
        } else {
            Pass::Full
        };
        let mut out = self.one(sets, &kind, pass, coord, way, &located)?;
        if !found_3d && !self.model.aux.is_empty() {
            let aux = find_typed(sets, &self.model.aux, out.x, out.y)
                .ok_or(TransformError::OutsideGrid)?;
            out = self.one(sets, &self.model.aux, Pass::Vertical, out, way, &aux)?;
        }
        Ok(out)
    }
    // verus-mirror:end generic_apply

    // verus-mirror:start generic_one
    // prod: fn one(
    // prod: &self,
    // prod: sets: &[GridSet],
    // prod: kind: &str,
    // prod: pass: Pass,
    // prod: coord: Coord,
    // prod: way: Way,
    // prod: located: &Located<'_>,
    // prod: ) -> Result<Coord, TransformError> {
    // verus-begin
    fn one(
        &self,
        sets: &[GridSet],
        kind: &str,
        pass: Pass,
        coord: Coord,
        way: Way,
        located: &Located<'_>,
    ) -> (result: Result<Coord, TransformError>)
        requires
            all_wf(sets),
            located.wf(),
    {
    // verus-end
        let inverse = matches!(way, Way::Inverse);
        let vertical_only = matches!(pass, Pass::Vertical);
        let Located::At(mut set, mut id) = located else {
            return Ok(coord);
        };
        let mut plan = plan_for(set, id, kind, &self.model.interpolation, self.model.height)
            .ok_or(TransformError::OutsideGrid)?;
        let mut extent = set.nodes[id].extent;
        let (mut nx, mut ny) = normalize_xy(extent, coord.x, coord.y);
        let Some(mut shift) = g_interpolate(set, id, (nx, ny), &plan) else {
            return Err(TransformError::OutsideGrid);
        };
        if !shift.x.is_finite() || !shift.y.is_finite() {
            return Err(TransformError::OutsideGrid);
        }
        if !inverse {
            return Ok(Coord {
                x: coord.x + shift.x,
                y: coord.y + shift.y,
                z: coord.z + shift.z,
                t: coord.t,
            });
        }
        if vertical_only {
            return Ok(Coord {
                x: coord.x,
                y: coord.y,
                z: coord.z - shift.z,
                t: coord.t,
            });
        }
        let mut guess_x = nx - shift.x;
        let mut guess_y = ny - shift.y;
        if plan.bilinear {
            let mut left = MAX_ITER;
            while left > 0
                // verus-begin
                invariant
                    all_wf(sets),
                    set.wf(),
                    id < set.nodes@.len(),
                    0 <= left <= MAX_ITER,
                decreases left,
                // verus-end
            {
                match g_interpolate(set, id, (guess_x, guess_y), &plan) {
                    None => {
                        shift.z = 0.0;
                        let Some(Located::At(next, next_id)) =
                            find_typed(sets, kind, guess_x, guess_y)
                        else {
                            break;
                        };
                        // prod: if next_id == id && std::ptr::eq(set, next) {
                        if next_id == id && same_set(set, next) { // verus
                            break;
                        }
                        let Some(next_plan) = plan_for(
                            next,
                            next_id,
                            kind,
                            &self.model.interpolation,
                            self.model.height,
                        ) else {
                            break;
                        };
                        set = next;
                        id = next_id;
                        plan = next_plan;
                        extent = set.nodes[id].extent;
                        (nx, ny) = normalize_xy(extent, coord.x, coord.y);
                        left -= 1;
                    }
                    Some(next) => {
                        if !next.x.is_finite() {
                            break;
                        }
                        let dif_x = guess_x + next.x - nx;
                        let dif_y = guess_y + next.y - ny;
                        shift = next;
                        guess_x -= dif_x;
                        guess_y -= dif_y;
                        left -= 1;
                        if dif_x * dif_x + dif_y * dif_y <= TOL2 {
                            break;
                        }
                    }
                }
            }
            if left == 0 {
                return Err(TransformError::OutsideGrid);
            }
        }
        let x = if extent.geographic {
            adjlon(guess_x)
        } else {
            guess_x
        };
        Ok(Coord {
            x,
            y: guess_y,
            z: coord.z - shift.z,
            t: coord.t,
        })
    }
    // verus-mirror:end generic_one
}

} // verus!

fn main() {}
