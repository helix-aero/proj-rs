use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone, Copy, PartialEq)]
enum Direction {
    Forward,
    Inverse,
}

#[derive(Clone, Copy, PartialEq)]
enum Instantiability {
    Any,
    InstantiableOnly,
}

#[derive(Clone, Copy)]
struct DegreeOrder {
    lon_lat: bool,
    lat_lon: bool,
}

struct Bounds {
    min_x: f64,
}

struct SourceAxes {
    code: u32,
}

struct Item {
    bounds: Bounds,
    target_bounds: Bounds,
    lon_lat_degree: bool,
    lat_lon_degree: bool,
    target_lon_lat_degree: bool,
    target_lat_lon_degree: bool,
    accuracy: f64,
    pseudo_area: f64,
    unknown_area: bool,
    priority: bool,
    offshore: bool,
    instantiable: bool,
}

struct Alternatives {
    items: Vec<Item>,
    source_axes: SourceAxes,
}

#[verifier::external_body]
fn holds(excluded: &[Option<usize>; 2], index: usize) -> bool {
    excluded.contains(&Some(index))
}

#[verifier::external_body]
const MOST: f64 = f64::MAX;

impl Alternatives {
    #[verifier::external_body]
    fn axes(&self, way: Direction) -> &SourceAxes {
        unimplemented!()
    }

    #[verifier::external_body]
    fn covers(bounds: &Bounds, order: DegreeOrder, point: Option<(f64, f64)>, axes: &SourceAxes) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn nearby(&self, point: Option<(f64, f64)>, way: Direction) -> (list: Option<&[usize]>)
        ensures
            list matches Some(list) ==> forall|i: int| 0 <= i < list@.len() ==> (#[trigger] list@[i]) < self.items@.len(),
    {
        unimplemented!()
    }

    // verus-mirror:start alternatives_pick
    // prod: fn pick(
    // prod: &self,
    // prod: candidates: impl Iterator<Item = usize>,
    // prod: point: Option<(f64, f64)>,
    // prod: excluded: &[Option<usize>; 2],
    // prod: instantiability: Instantiability,
    // prod: way: Direction,
    // prod: ) -> Option<usize> {
    // verus-begin
    fn pick(
        &self,
        candidates: &[usize],
        point: Option<(f64, f64)>,
        excluded: &[Option<usize>; 2],
        instantiability: Instantiability,
        way: Direction,
    ) -> (result: Option<usize>)
        requires
            forall|i: int| 0 <= i < candidates@.len() ==> (#[trigger] candidates@[i]) < self.items@.len(),
        ensures
            result matches Some(best) ==> best < self.items@.len(),
    {
    // verus-end
        let axes = self.axes(way);
        let mut best: Option<usize> = None;
        // prod: let mut best_accuracy = f64::MAX;
        let mut best_accuracy = MOST; // verus
        // prod: for index in candidates {
        // verus-begin
        for at in 0..candidates.len()
            invariant
                forall|i: int| 0 <= i < candidates@.len() ==> (#[trigger] candidates@[i]) < self.items@.len(),
                best matches Some(best) ==> best < self.items@.len(),
        {
            let index = candidates[at];
        // verus-end
            let item = &self.items[index];
            // prod: if excluded.contains(&Some(index)) {
            if holds(excluded, index) { // verus
                continue;
            }
            let covered = match way {
                Direction::Forward => Self::covers(
                    &item.bounds,
                    DegreeOrder {
                        lon_lat: item.lon_lat_degree,
                        lat_lon: item.lat_lon_degree,
                    },
                    point,
                    axes,
                ),
                Direction::Inverse => Self::covers(
                    &item.target_bounds,
                    DegreeOrder {
                        lon_lat: item.target_lon_lat_degree,
                        lat_lon: item.target_lat_lon_degree,
                    },
                    point,
                    axes,
                ),
            };
            if !covered {
                continue;
            }
            let accepted = match best {
                None => true,
                Some(chosen) => {
                    let chosen = &self.items[chosen];
                    let more_accurate = item.accuracy >= 0.0 && item.accuracy < best_accuracy;
                    let same_accuracy_smaller_area = item.accuracy == best_accuracy
                        && item.pseudo_area < chosen.pseudo_area
                        && !(item.unknown_area && !chosen.unknown_area)
                        && !chosen.priority;
                    (more_accurate || same_accuracy_smaller_area) && !item.offshore
                }
            };
            if !accepted
                || (instantiability == Instantiability::InstantiableOnly && !item.instantiable)
            {
                continue;
            }
            best = Some(index);
            best_accuracy = item.accuracy;
        }
        best
    }
    // verus-mirror:end alternatives_pick
}

#[derive(Clone, Copy)]
struct Coord {
    x: f64,
    y: f64,
}

enum AlternativeError {
    Network,
    MissingGrid,
    NoOperation,
}

#[derive(Clone, Copy)]
enum BestPolicy {
    Error,
    Warn,
    Discard,
}

impl Item {
    #[verifier::external_body]
    fn run(&self, coord: Coord, way: Direction) -> Option<Result<Coord, AlternativeError>> {
        unimplemented!()
    }
}

impl Alternatives {
    #[verifier::external_body]
    fn suggest(
        &self,
        point: Option<(f64, f64)>,
        excluded: &[Option<usize>; 2],
        instantiability: Instantiability,
        way: Direction,
    ) -> (best: Option<usize>)
        ensures
            best matches Some(best) ==> best < self.items@.len(),
    {
        unimplemented!()
    }

    fn retries(
        &self,
        policy: BestPolicy,
        start: Instantiability,
        point: Option<(f64, f64)>,
        coord: Coord,
        way: Direction,
    ) -> Result<Coord, AlternativeError> {
        let mut instantiability = start;
        // verus-mirror:start alternatives_retries
        let mut excluded: [Option<usize>; 2] = [None, None];
        for retry in 0..=2 {
            let Some(best) = self.suggest(point, &excluded, instantiability, way) else {
                break;
            };
            // prod: if retry > 0 {
            // `proj_context_errno_string(oldErrno)` is logged at debug level, then the retry.
            // prod: let failure = self.lock_last_failure().take();
            // prod: if let Some(text) = failure {
            // prod: log.push(LogLine::debug(text));
            // prod: }
            // prod: log.push(LogLine::debug(
            // prod: "Did not result in valid result. Attempting a retry with another operation.",
            // prod: ));
            // prod: }
            let item = &self.items[best];
            // prod: if self.current_index() != Some(best) {
            // prod: log.push(LogLine::debug(format!(
            // prod: "Using coordinate operation {}",
            // prod: item.name
            // prod: )));
            // prod: self.current.store(best, Ordering::Relaxed);
            // prod: }
            // prod: if let Some(operation) = item.pipeline(self.grids.as_deref()) {
            // prod: match apply(operation, coord, way) {
            // prod: Ok(result) => return Ok(result),
            // prod: Err(TransformError::NetworkUnavailable) => {
            // prod: return Err(AlternativeError::Network);
            // prod: }
            // prod: Err(_) => log_failure(operation, coord, way, log),
            // prod: }
            // prod: }
            // verus-begin
            if let Some(answer) = item.run(coord, way) {
                return answer;
            }
            // verus-end
            // A candidate whose grids are missing has no pipeline to run.
            // prod: *self.lock_last_failure() = (!item.instantiable).then_some(NO_INVERSE_OPERATION);
            // prod: match self.policy {
            // prod: BestPolicy::Error => {
            // The error text is the caller's to write: it is the failure of the point.
            // prod: return Err(AlternativeError::MissingGrid(item.grid_message.clone()));
            // prod: }
            // prod: BestPolicy::Warn => {
            // `pj_warn_about_missing_grid` logs at debug level, once per instance. The
            // first failure makes later retries skip the candidates that are not
            // instantiable. `swap` takes the warning: of the threads that fail at once,
            // only one logs it.
            // prod: if self.warn.swap(false, Ordering::Relaxed) {
            // prod: log.push(LogLine::debug(format!(
            // prod: "{}{WARN_SUFFIX}",
            // prod: item.grid_message
            // prod: )));
            // prod: }
            // prod: instantiability = Instantiability::InstantiableOnly;
            // prod: }
            // prod: BestPolicy::Discard => {}
            // prod: }
            // verus-begin
            match policy {
                BestPolicy::Error => {
                    return Err(AlternativeError::MissingGrid);
                }
                BestPolicy::Warn => {
                    instantiability = Instantiability::InstantiableOnly;
                }
                BestPolicy::Discard => {}
            }
            // verus-end
            if retry == 2 {
                break;
            }
            excluded[retry] = Some(best);
        }
        // verus-mirror:end alternatives_retries
        Err(AlternativeError::NoOperation)
    }
}

enum SourceKind {
    Other(u32),
}

struct Prepared {
    index: usize,
    accuracy: f64,
    pseudo_area: f64,
    unknown_area: bool,
    priority: bool,
    offshore: bool,
}

#[verifier::external_body]
fn covers(candidate: &Prepared, point: Option<(f64, f64)>, kind: &SourceKind) -> bool {
    unimplemented!()
}

fn best_of(candidates: &Vec<Prepared>, point: Option<(f64, f64)>, kind: SourceKind, count: usize) -> (best: Option<usize>)
    requires
        forall|i: int| 0 <= i < candidates@.len() ==> (#[trigger] candidates@[i]).index < count,
    ensures
        best matches Some(best) ==> best < count,
{
    // verus-mirror:start suggest_best
    let mut best: Option<usize> = None;
    // prod: let mut best_accuracy = f64::MAX;
    let mut best_accuracy = MOST; // verus
    // prod: for (position, candidate) in candidates.iter().enumerate() {
    // verus-begin
    for position in 0..candidates.len()
        invariant
            best matches Some(best) ==> best < candidates@.len(),
    {
        let candidate = &candidates[position];
    // verus-end
        if !covers(candidate, point, &kind) {
            continue;
        }
        let replaces = match best {
            None => true,
            Some(current) => {
                let chosen = &candidates[current];
                let better_accuracy =
                    candidate.accuracy >= 0.0 && candidate.accuracy < best_accuracy;
                let same_accuracy_smaller_area = candidate.accuracy == best_accuracy
                    && candidate.pseudo_area < chosen.pseudo_area
                    && !(candidate.unknown_area && !chosen.unknown_area)
                    && !chosen.priority;
                (better_accuracy || same_accuracy_smaller_area) && !candidate.offshore
            }
        };
        if replaces {
            best = Some(position);
            best_accuracy = candidate.accuracy;
        }
    }
    // prod: Ok(best.map(|position| candidates[position].index))
    match best { Some(position) => Some(candidates[position].index), None => None } // verus
    // verus-mirror:end suggest_best
}

enum TransformError {
    OutsideDomain,
    OutsideGrid,
}

#[derive(Clone, Copy)]
struct Extent {
    is_geographic: bool,
    west: f64,
    south: f64,
    east: f64,
    res_x: f64,
    res_y: f64,
}

struct Grid {
    width: usize,
    height: usize,
}

impl Grid {
    #[verifier::external_body]
    fn extent(&self) -> Extent {
        unimplemented!()
    }

    fn width(&self) -> (width: usize)
        ensures
            width == self.width,
    {
        self.width
    }

    fn height(&self) -> (height: usize)
        ensures
            height == self.height,
    {
        self.height
    }

    #[verifier::external_body]
    fn corner(&self, x: usize, y: usize, weight: f64, bands: [usize; 3]) -> Result<[f64; 3], TransformError>
        requires
            x < self.width,
            y < self.height,
    {
        unimplemented!()
    }
}

#[verifier::external_body]
const TAU: f64 = std::f64::consts::TAU;

#[verifier::external_body]
fn trunc_i32(value: f64) -> i32 {
    unimplemented!()
}

#[verifier::external_body]
fn index(value: i32) -> Result<usize, TransformError> {
    unimplemented!()
}

#[verifier::external_body]
fn dim(value: usize) -> f64 {
    unimplemented!()
}

// verus-mirror:start deformation_bilinear3
// prod: fn bilinear3(
// prod: grid: &Grid<'_>,
// prod: lam: f64,
// prod: phi: f64,
// prod: bands: [usize; 3],
// prod: ) -> Result<(f64, f64, f64), TransformError> {
// verus-begin
fn bilinear3(
    grid: &Grid,
    lam: f64,
    phi: f64,
    bands: [usize; 3],
) -> (result: Result<(f64, f64, f64), TransformError>)
    requires
        grid.width <= isize::MAX,
        grid.height <= isize::MAX,
{
// verus-end
    let extent = grid.extent();
    if !extent.is_geographic {
        return Err(TransformError::OutsideDomain);
    }
    let mut grid_x = (lam - extent.west) / extent.res_x;
    if lam < extent.west {
        // prod: grid_x = (lam + 2.0 * std::f64::consts::PI - extent.west) / extent.res_x;
        grid_x = (lam + TAU - extent.west) / extent.res_x; // verus
    } else if lam > extent.east {
        // prod: grid_x = (lam - 2.0 * std::f64::consts::PI - extent.west) / extent.res_x;
        grid_x = (lam - TAU - extent.west) / extent.res_x; // verus
    }
    let grid_y = (phi - extent.south) / extent.res_y;
    let ix = index(trunc_i32(grid_x))?;
    let iy = index(trunc_i32(grid_y))?;
    if ix >= grid.width() || iy >= grid.height() {
        return Err(TransformError::OutsideGrid);
    }
    let ix2 = (ix + 1).min(grid.width() - 1);
    let iy2 = (iy + 1).min(grid.height() - 1);
    // prod: let corner = |x, y, weight: f64| -> Result<[f64; 3], TransformError> {
    // prod: let mut out = [0.0; 3];
    // prod: if weight == 0.0 {
    // prod: return Ok(out);
    // prod: }
    // prod: for (slot, &band) in out.iter_mut().zip(&bands) {
    // prod: *slot = grid
    // prod: .value_at(x, y, band)
    // prod: .filter(|value| !grid.is_nodata(*value, 1.0))
    // prod: .map(f64::from)
    // prod: .ok_or(TransformError::OutsideGrid)?;
    // prod: }
    // prod: Ok(out)
    // prod: };
    // verus-begin
    let corner = |x: usize, y: usize, weight: f64| -> Result<[f64; 3], TransformError>
        requires x < grid.width, y < grid.height,
        { grid.corner(x, y, weight, bands) };
    // verus-end
    let frct_x = grid_x - dim(ix);
    let frct_y = grid_y - dim(iy);
    let m10 = frct_x * (1.0 - frct_y);
    let m11 = frct_x * frct_y;
    let m01 = (1.0 - frct_x) * frct_y;
    let m00 = (1.0 - frct_x) * (1.0 - frct_y);
    let c00 = corner(ix, iy, m00)?;
    let c10 = corner(ix2, iy, m10)?;
    let c01 = corner(ix, iy2, m01)?;
    let c11 = corner(ix2, iy2, m11)?;
    // prod: let mix = |band: usize| m00 * c00[band] + m10 * c10[band] + m01 * c01[band] + m11 * c11[band];
    // verus-begin
    let mix = |band: usize| -> f64
        requires band < 3,
        { m00 * c00[band] + m10 * c10[band] + m01 * c01[band] + m11 * c11[band] };
    // verus-end
    Ok((mix(0), mix(1), mix(2)))
}
// verus-mirror:end deformation_bilinear3

} // verus!

fn main() {}
