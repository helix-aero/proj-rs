use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone, Copy)]
struct Extent {
    geographic: bool,
}

struct Node {
    extent: Extent,
    spp: usize,
    width: usize,
    height: usize,
}

struct GridSet {
    nodes: Vec<Node>,
    roots: Vec<usize>,
    null: bool,
}

enum Interp {
    Bilinear,
    Biquadratic,
    FromGrid,
}

enum Height {
    Keep,
    Skip,
}

struct Plan {
    x: Option<usize>,
    y: Option<usize>,
    z: Option<usize>,
    easting: bool,
    bilinear: bool,
}

struct CreateError {
    code: u32,
}

struct Kinds {
    horizontal: bool,
    three: bool,
    ellipsoidal: bool,
    between_verticals: bool,
    to_vertical: bool,
}

impl GridSet {
    spec fn wf(self) -> bool {
        forall|at: int| 0 <= at < self.roots@.len() ==> (#[trigger] self.roots@[at]) < self.nodes@.len()
    }

    #[verifier::external_body]
    fn meta_of(&self, id: usize, sample: i32, key: &str) -> String {
        unimplemented!()
    }

    #[verifier::external_body]
    fn kind_of(&self, id: usize) -> String {
        unimplemented!()
    }
}

#[verifier::external_body]
fn reads(text: &String, name: &str) -> bool {
    text == name
}

#[verifier::external_body]
fn named(text: &str, name: &str) -> bool {
    text == name
}

#[verifier::external_body]
fn blank(text: &String) -> bool {
    text.is_empty()
}

#[verifier::external_body]
fn refused() -> CreateError {
    unimplemented!()
}

#[verifier::external_body]
fn refused_offsets(offset_x: &String, offset_y: &String, count: i32) -> bool {
    (!offset_x.is_empty() || !offset_y.is_empty()) && count > 1
}

#[verifier::external_body]
fn method_of(set: &GridSet, id: usize, interp: &Interp) -> Option<&'static str> {
    unimplemented!()
}

fn place(band: usize) -> i32 {
    if band <= i32::MAX as usize { band as i32 } else { 0 }
}

// verus-mirror:start gridshift_plan_for
// prod: fn plan_for(set: &GridSet, id: usize, kind: &str, interp: &Interp, height: Height) -> Option<Plan> {
// verus-begin
fn plan_for(set: &GridSet, id: usize, kind: &str, interp: &Interp, height: Height) -> (result: Option<Plan>)
    requires
        id < set.nodes@.len(),
    ensures
        result matches Some(plan) ==> {
            &&& plan.x matches Some(at) ==> at < set.nodes@[id as int].spp
            &&& plan.y matches Some(at) ==> at < set.nodes@[id as int].spp
            &&& plan.z matches Some(at) ==> at < set.nodes@[id as int].spp
        },
{
// verus-end
    let node = &set.nodes[id];
    let projected = !node.extent.geographic;
    let mut x = None;
    let mut y = None;
    let mut z = None;
    let mut easting = false;
    for band in 0..node.spp
        // verus-begin
        invariant
            x matches Some(at) ==> at < node.spp,
            y matches Some(at) ==> at < node.spp,
            z matches Some(at) ==> at < node.spp,
        // verus-end
    {
        // prod: let desc = set.meta_of(id, i32::try_from(band).unwrap_or(0), "DESCRIPTION");
        let desc = set.meta_of(id, place(band), "DESCRIPTION"); // verus
        // prod: let unit = set.meta_of(id, i32::try_from(band).unwrap_or(0), "UNITTYPE");
        let unit = set.meta_of(id, place(band), "UNITTYPE"); // verus
        // prod: if !projected && desc == "latitude_offset" {
        if !projected && reads(&desc, "latitude_offset") { // verus
            // prod: if !unit.is_empty() && unit != "arc-second" {
            if !blank(&unit) && !reads(&unit, "arc-second") { // verus
                return None;
            }
            y = Some(band);
        // prod: } else if !projected && desc == "longitude_offset" {
        } else if !projected && reads(&desc, "longitude_offset") { // verus
            // prod: if !unit.is_empty() && unit != "arc-second" {
            if !blank(&unit) && !reads(&unit, "arc-second") { // verus
                return None;
            }
            x = Some(band);
        // prod: } else if projected && desc == "easting_offset" {
        } else if projected && reads(&desc, "easting_offset") { // verus
            // prod: if !unit.is_empty() && unit != "metre" {
            if !blank(&unit) && !reads(&unit, "metre") { // verus
                return None;
            }
            easting = true;
            x = Some(band);
        // prod: } else if projected && desc == "northing_offset" {
        } else if projected && reads(&desc, "northing_offset") { // verus
            // prod: if !unit.is_empty() && unit != "metre" {
            if !blank(&unit) && !reads(&unit, "metre") { // verus
                return None;
            }
            easting = true;
            y = Some(band);
        // prod: } else if matches!(
        // prod: desc.as_str(),
        // prod: "ellipsoidal_height_offset" | "geoid_undulation" | "hydroid_height" | "vertical_offset"
        // prod: ) {
        } else if reads(&desc, "ellipsoidal_height_offset") || reads(&desc, "geoid_undulation") || reads(&desc, "hydroid_height") || reads(&desc, "vertical_offset") { // verus
            // prod: if !unit.is_empty() && unit != "metre" {
            if !blank(&unit) && !reads(&unit, "metre") { // verus
                return None;
            }
            z = Some(band);
        }
    }
    // prod: if node.spp >= 2 && y.is_none() && x.is_none() && kind == "HORIZONTAL_OFFSET" {
    if node.spp >= 2 && y.is_none() && x.is_none() && named(kind, "HORIZONTAL_OFFSET") { // verus
        if projected {
            easting = true;
            x = Some(0);
            y = Some(1);
        } else {
            x = Some(1);
            y = Some(0);
        }
    }
    // prod: if (kind == "HORIZONTAL_OFFSET" || kind == "GEOGRAPHIC_3D_OFFSET")
    // prod: && (x.is_none() || y.is_none())
    if (named(kind, "HORIZONTAL_OFFSET") || named(kind, "GEOGRAPHIC_3D_OFFSET")) && (x.is_none() || y.is_none()) // verus
    {
        return None;
    }
    // prod: if matches!(
    // prod: kind,
    // prod: "ELLIPSOIDAL_HEIGHT_OFFSET"
    // prod: | "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL"
    // prod: | "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL"
    // prod: | "GEOGRAPHIC_3D_OFFSET"
    // prod: ) && z.is_none()
    // prod: {
    if (named(kind, "ELLIPSOIDAL_HEIGHT_OFFSET") || named(kind, "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL") || named(kind, "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL") || named(kind, "GEOGRAPHIC_3D_OFFSET")) && z.is_none() { // verus
        return None;
    }
    // prod: let method = match interp {
    // prod: Interp::Bilinear => "bilinear",
    // prod: Interp::Biquadratic => "biquadratic",
    // prod: Interp::FromGrid => {
    // prod: let text = set.meta_of(id, -1, "interpolation_method");
    // prod: if text.is_empty() {
    // prod: "bilinear"
    // prod: } else if text == "bilinear" || text == "biquadratic" {
    // prod: if text == "bilinear" {
    // prod: "bilinear"
    // prod: } else {
    // prod: "biquadratic"
    // prod: }
    // prod: } else {
    // prod: return None;
    // prod: }
    // prod: }
    // prod: };
    let method = method_of(set, id, interp)?; // verus
    // prod: let bilinear = method == "bilinear" || node.width < 3 || node.height < 3;
    let bilinear = named(method, "bilinear") || node.width < 3 || node.height < 3; // verus
    if matches!(height, Height::Skip) {
        z = None;
    }
    Some(Plan {
        x,
        y,
        z,
        easting,
        bilinear,
    })
}
// verus-mirror:end gridshift_plan_for

fn kinds_of(sets: &[GridSet]) -> Result<Kinds, CreateError>
    requires
        sets@.len() <= 30000,
        forall|k: int| 0 <= k < sets@.len() ==> (#[trigger] sets@[k]).wf() && sets@[k].roots@.len() <= 30000,
{
    // verus-mirror:start gridshift_classify_kinds
    let mut has_h = false;
    let mut has_3d = false;
    let mut has_ellip = false;
    let mut has_v2v = false;
    let mut has_g2v = false;
    let mut offset_x = String::new();
    let mut offset_y = String::new();
    let mut count = 0_i32;
    let mut projected = false;
    // prod: for set in sets {
    // verus-begin
    for at in 0..sets.len()
        invariant
            sets@.len() <= 30000,
            forall|k: int| 0 <= k < sets@.len() ==> (#[trigger] sets@[k]).wf() && sets@[k].roots@.len() <= 30000,
            count <= at * 30000,
            0 <= count,
    {
        let set = &sets[at];
    // verus-end
        if set.null {
            continue;
        }
        // prod: for &root in &set.roots {
        // verus-begin
        let ghost before = count;
        for turn in 0..set.roots.len()
            invariant
                set.wf(),
                set.roots@.len() <= 30000,
                at < 30000,
                before <= at * 30000,
                0 <= count <= before + turn,
        {
            let root = set.roots[turn];
        // verus-end
            count += 1;
            // prod: match set.kind_of(root).as_str() {
            // prod: "HORIZONTAL_OFFSET" => has_h = true,
            // prod: "GEOGRAPHIC_3D_OFFSET" => has_3d = true,
            // prod: "ELLIPSOIDAL_HEIGHT_OFFSET" => has_ellip = true,
            // prod: "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" => has_v2v = true,
            // prod: "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" => has_g2v = true,
            // prod: "" => return Err(CreateError::file("Missing TYPE metadata item in grid(s).")),
            // prod: _ => {
            // prod: return Err(CreateError::file(
            // prod: "Unhandled value for TYPE metadata item in grid(s).",
            // prod: ))
            // prod: }
            // prod: }
            // verus-begin
            let kind = set.kind_of(root);
            if reads(&kind, "HORIZONTAL_OFFSET") {
                has_h = true;
            } else if reads(&kind, "GEOGRAPHIC_3D_OFFSET") {
                has_3d = true;
            } else if reads(&kind, "ELLIPSOIDAL_HEIGHT_OFFSET") {
                has_ellip = true;
            } else if reads(&kind, "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL") {
                has_v2v = true;
            } else if reads(&kind, "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL") {
                has_g2v = true;
            } else {
                return Err(refused());
            }
            // verus-end
            // prod: if offset_x.is_empty() {
            if blank(&offset_x) { // verus
                offset_x = set.meta_of(root, 0, "constant_offset");
            }
            // prod: if offset_y.is_empty() {
            if blank(&offset_y) { // verus
                offset_y = set.meta_of(root, 1, "constant_offset");
            }
            projected = !set.nodes[root].extent.geographic;
        }
    }
    // prod: if (!offset_x.is_empty() || !offset_y.is_empty()) && count > 1 {
    if refused_offsets(&offset_x, &offset_y, count) { // verus
        // prod: return Err(CreateError::file(
        // prod: "Shift offset found in one grid. Only one grid with shift offset is supported at a time.",
        // prod: ));
        return Err(refused()); // verus
    }
    // prod: let verticals = i32::from(has_ellip) + i32::from(has_v2v) + i32::from(has_g2v);
    let verticals = (if has_ellip { 1i32 } else { 0 }) + (if has_v2v { 1i32 } else { 0 }) + (if has_g2v { 1i32 } else { 0 }); // verus
    if verticals > 1 {
        // prod: return Err(CreateError::file("Unsupported mix of grid types."));
        return Err(refused()); // verus
    }
    // verus-mirror:end gridshift_classify_kinds
    Ok(
        Kinds {
            horizontal: has_h,
            three: has_3d,
            ellipsoidal: has_ellip,
            between_verticals: has_v2v,
            to_vertical: has_g2v,
        },
    )
}

} // verus!

fn main() {}
