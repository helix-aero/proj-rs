use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification[ <f64>::from_le_bytes ](bytes: [u8; 8]) -> f64
;

pub assume_specification[ <f32>::from_le_bytes ](bytes: [u8; 4]) -> f32
;

pub assume_specification[ <i32>::from_le_bytes ](bytes: [u8; 4]) -> i32
;

pub assume_specification[ <f64>::from_be_bytes ](bytes: [u8; 8]) -> f64
;

pub assume_specification[ <f32>::from_be_bytes ](bytes: [u8; 4]) -> f32
;

pub assume_specification[ <i32>::from_be_bytes ](bytes: [u8; 4]) -> i32
;

pub assume_specification[ <f64>::abs ](value: f64) -> f64
;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> bool
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
;

enum Fail {
    Missing,
    Invalid,
}

enum TransformError {
    OutsideGrid,
}

#[derive(Clone, Copy, PartialEq)]
enum Domain {
    Geographic,
    Projected,
}

#[derive(Clone, Copy)]
struct Extent {
    geographic: bool,
    west: f64,
    south: f64,
    east: f64,
    north: f64,
    res_x: f64,
    res_y: f64,
    inv_x: f64,
    inv_y: f64,
}

impl Extent {
    #[verifier::external_body]
    fn try_new(
        domain: Domain,
        west: f64,
        south: f64,
        east: f64,
        north: f64,
        res_x: f64,
        res_y: f64,
    ) -> Result<Self, ()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn full_world(self) -> bool {
        unimplemented!()
    }
}

struct LazyIfd {
    tiles: u8,
}

enum Samples {
    Flat(Vec<f32>),
    Lazy(LazyIfd),
    Undecoded,
}

struct HorizSpec {
    lat: usize,
    lon: usize,
    to_radian: f64,
    positive_east: bool,
}

struct Node {
    width: i32,
    height: i32,
    extent: Extent,
    bottom_up: bool,
    spp: usize,
    samples: Samples,
    scale: Vec<f64>,
    offset: Vec<f64>,
    nodata: Option<f32>,
    meta: BTreeMap<(i32, String), String>,
    grid_name: String,
    parent_name: String,
    children: Vec<usize>,
    inherit: Option<usize>,
    horizontal: Option<HorizSpec>,
    vertical: Option<usize>,
}

enum Attach {
    ParentName,
    Extent,
}

struct GridSet {
    nodes: Vec<Node>,
    roots: Vec<usize>,
    first_root: Option<usize>,
    null: bool,
}

struct Shift {
    x: f64,
    y: f64,
    z: f64,
}

struct Plan {
    x: Option<usize>,
    y: Option<usize>,
    z: Option<usize>,
    easting: bool,
    bilinear: bool,
}

fn second_of(first: Option<usize>, second: Option<usize>) -> Option<usize> {
    if first.is_some() { second } else { None }
}

#[verifier::external_body]
fn finish_shift(shift: Shift, plan: &Plan) -> Shift {
    unimplemented!()
}

#[verifier::external_body]
fn every_node(node: &Node, sample: usize, rows: RangeInclusive<i32>, columns: RangeInclusive<i32>) -> bool
    requires
        node.wf(),
{
    unimplemented!()
}

#[verifier::external_body]
fn quadratic(t: f64, f0: f64, f1: f64, f2: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn bilinear(fx: f64, fy: f64, v00: f64, v10: f64, v01: f64, v11: f64) -> f64 {
    unimplemented!()
}

const REL: f64 = 1e-5;

#[verifier::external_body]
const PI: f64 = std::f64::consts::PI;

#[verifier::external_body]
const TAU: f64 = std::f64::consts::TAU;

#[verifier::external_body]
fn infinity() -> f32 {
    f32::INFINITY
}

#[verifier::external_body]
fn nan() -> f32 {
    f32::NAN
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn in_turn(value: f64) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn floor_i32(value: f64) -> (floor: i32)
    ensures
        floor < i32::MAX,
{
    unimplemented!()
}

#[verifier::external_body]
fn f32_from_f64(value: f64) -> f32 {
    unimplemented!()
}

#[verifier::external_body]
fn round_factor(raw: f32, factor: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn wrap_mod(value: f64, width: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn is_ctable2(bytes: &[u8]) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn snap_index(index: i32, fraction: f64, limit: i32) -> (result: Option<(i32, f64)>)
    requires
        index < i32::MAX,
        limit > 0,
    ensures
        result matches Some((place, _)) ==> -1 <= place < limit && (limit > 1 ==> 0 <= place && place + 1 < limit)
            && index - 1 <= place <= index + 1,
{
    unimplemented!()
}

#[verifier::external_body]
fn later(lazy: &LazyIfd, x: usize, y: usize, sample: usize) -> Option<f32> {
    unimplemented!()
}

spec fn at(values: Seq<f32>, index: int) -> Option<f32> {
    if 0 <= index < values.len() { Some(values[index]) } else { None }
}

impl Samples {
    // verus-mirror:start samples_get
    // prod: pub(super) fn get(
    fn get( // verus
        &self,
        x: usize,
        y: usize,
        sample: usize,
        width: usize,
        spp: usize,
    // prod: ) -> Option<f32> {
    // verus-begin
    ) -> (result: Option<f32>)
        ensures
            spp > 0 ==> (self matches Samples::Flat(values) ==> result == at(values@, (y * width + x) * spp + sample)),
            self is Undecoded ==> result is Some,
    {
        proof {
            assert(0 <= y * width) by (nonlinear_arith);
            assert(0 <= (y * width + x) * spp) by (nonlinear_arith) requires 0 <= y * width + x;
            if spp > 0 {
                assert(y * width + x <= (y * width + x) * spp) by (nonlinear_arith) requires 0 <= y * width + x, 1 <= spp;
            }
        }
    // verus-end
        match self {
            Self::Flat(values) => {
                assert(values.len() == values@.len()); // verus
                let index = y
                    .checked_mul(width)?
                    .checked_add(x)?
                    .checked_mul(spp)?
                    .checked_add(sample)?;
                assert(values.len() == values@.len()); // verus
                values.get(index).copied()
            }
            Self::Lazy(lazy) => {
                // prod: let (chunk, inside) = lazy.geo.locate(x, y, sample)?;
                // prod: let read = lazy
                    // prod: .tiles
                    // prod: .get(chunk)?
                    // prod: .lock()
                    // prod: .unwrap_or_else(PoisonError::into_inner)
                    // prod: .as_deref()
                    // prod: .map(|values| values.get(inside).copied());
                // prod: match read {
                    // prod: Some(value) => value,
                    // prod: None => kept(lazy, chunk).map_or_else(
                        // prod: || {
                            // prod: note_missing(lazy, chunk);
                            // prod: None
                        // prod: },
                        // prod: |values| values.get(inside).copied(),
                    // prod: ),
                // prod: }
                later(lazy, x, y, sample) // verus
            }
            // prod: Self::Undecoded => Some(f32::INFINITY),
            Self::Undecoded => Some(infinity()), // verus
        }
    }
    // verus-mirror:end samples_get
}

impl Node {
    spec fn wf(self) -> bool {
        &&& self.width > 0
        &&& self.height > 0
        &&& (self.samples matches Samples::Flat(values) ==>
            values@.len() == self.width * self.height * self.spp && values@.len() <= usize::MAX)
    }

    spec fn as_built(self, node: Self) -> bool {
        &&& self.width == node.width
        &&& self.height == node.height
        &&& self.spp == node.spp
        &&& self.bottom_up == node.bottom_up
        &&& self.samples == node.samples
    }

    spec fn has(self, sample: int, x: int, y: int) -> bool {
        0 <= x < self.width && 0 <= y < self.height && 0 <= sample < self.spp
    }

    spec fn place(self, sample: int, x: int, y: int) -> int {
        let row = if self.bottom_up { y } else { self.height - 1 - y };
        (row * self.width + x) * self.spp + sample
    }

    proof fn in_samples(self, sample: int, x: int, y: int)
        requires
            self.wf(),
            self.has(sample, x, y),
        ensures
            0 <= self.place(sample, x, y) < self.width * self.height * self.spp,
    {
        let row = if self.bottom_up { y } else { self.height - 1 - y };
        let width = self.width as int;
        let height = self.height as int;
        let spp = self.spp as int;
        assert(0 <= row * width) by (nonlinear_arith) requires 0 <= row, 0 < width;
        assert(row * width + width <= width * height) by (nonlinear_arith) requires row + 1 <= height, 0 < width;
        let pixel = row * width + x;
        assert(0 <= pixel * spp) by (nonlinear_arith) requires 0 <= pixel, 0 < spp;
        assert(pixel * spp + spp <= width * height * spp) by (nonlinear_arith)
            requires pixel + 1 <= width * height, 0 < spp;
    }

    #[verifier::external_body]
    fn nodata_value(&self, value: f32) -> bool {
        unimplemented!()
    }

    // verus-mirror:start node_value
    // prod: fn value(&self, sample: usize, x: i32, y: i32) -> Option<f32> {
    // verus-begin
    fn value(&self, sample: usize, x: i32, y: i32) -> (result: Option<f32>)
        requires
            self.wf(),
        ensures
            result is Some ==> self.has(sample as int, x as int, y as int),
            self.has(sample as int, x as int, y as int) && !(self.samples is Lazy) ==> result is Some,
            self.has(sample as int, x as int, y as int) && self.nodata is None && self.scale@.len() == 0 ==>
                (self.samples matches Samples::Flat(values) ==> result == Some(
                    values@[self.place(sample as int, x as int, y as int)],
                )),
    {
        proof {
            if self.has(sample as int, x as int, y as int) {
                self.in_samples(sample as int, x as int, y as int);
            }
        }
    // verus-end
        if x < 0 || y < 0 || x >= self.width || y >= self.height || sample >= self.spp {
            return None;
        }
        let y_tiff = if self.bottom_up {
            y
        } else {
            self.height - 1 - y
        };
        let x_us = usize::try_from(x).ok()?;
        let y_us = usize::try_from(y_tiff).ok()?;
        let width = usize::try_from(self.width).ok()?;
        let raw = self.samples.get(x_us, y_us, sample, width, self.spp)?;
        if self.nodata.is_some_and(|nodata| raw == nodata) {
            return Some(raw);
        }
        if let Some(&scale) = self.scale.get(sample) {
            let offset = self.offset.get(sample).copied().unwrap_or(0.0);
            return Some(f32_from_f64(f64::from(raw) * scale + offset));
        }
        Some(raw)
    }
    // verus-mirror:end node_value
}

impl GridSet {
    #[verifier::external_body]
    fn fresh() -> (set: Self)
        ensures
            set.nodes@.len() == 0,
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn insert(&mut self, node: Node, attach: Attach)
        requires
            node.children@.len() == 0,
        ensures
            final(self).nodes@.len() == old(self).nodes@.len() + 1,
            old(self).nodes@.len() == 0 ==> final(self).nodes@[0].as_built(node),
    {
        unimplemented!()
    }

    // verus-mirror:start gridset_from_gtx
    // prod: fn from_gtx(bytes: &[u8]) -> Result<Self, Fail> {
    // verus-begin
    fn from_gtx(bytes: &[u8]) -> (result: Result<Self, Fail>)
        ensures
            result matches Ok(set) ==> set.nodes@.len() == 1 && set.nodes@[0].wf(),
    {
    // verus-end
        if bytes.len() < 40 {
            return Err(Fail::Invalid);
        }
        let yorigin = be_f64(bytes, 0)?;
        let mut xorigin = be_f64(bytes, 8)?;
        let ystep = be_f64(bytes, 16)?;
        let xstep = be_f64(bytes, 24)?;
        let rows = be_i32(bytes, 32)?;
        let columns = be_i32(bytes, 36)?;
        if columns <= 0
            || rows <= 0
            // prod: || !(-360.0..=360.0).contains(&xorigin)
            || !in_turn(xorigin) // verus
            // prod: || !(-90.0..=90.0).contains(&yorigin)
            || !in_turn(yorigin) // verus
            || xstep <= 0.0
            || ystep <= 0.0
        {
            return Err(Fail::Invalid);
        }
        if xorigin >= 180.0 {
            xorigin -= 360.0;
        }
        let width_us = usize::try_from(columns).map_err(|_| Fail::Invalid)?;
        let height_us = usize::try_from(rows).map_err(|_| Fail::Invalid)?;
        let count = width_us.checked_mul(height_us).ok_or(Fail::Invalid)?;
        let end = count
            .checked_mul(4)
            // prod: .and_then(|size| size.checked_add(40))
            // verus-begin
            .and_then(|size: usize| -> (last: Option<usize>)
                ensures last matches Some(place) ==> place == size + 40,
                { size.checked_add(40) })
            // verus-end
            .ok_or(Fail::Invalid)?;
        let data = bytes.get(40..end).ok_or(Fail::Invalid)?;
        assert(data.len() == data@.len()); // verus
        let mut samples = Vec::with_capacity(count);
        // prod: for index in 0..count {
        // verus-begin
        for index in it: 0..count
            invariant
                it.seq().len() == count,
                samples@.len() == 1 * it.index(),
                count * 4 <= data@.len() <= usize::MAX,
        {
        // verus-end
            let mut value = be_f32(data, index * 4)?;
            // Official GTX nodata. Stored as NaN so bilinear skips the corner.
            if (f64::from(value) + 88.8888).abs() < 1e-3 {
                // prod: value = f32::NAN;
                value = nan(); // verus
            }
            samples.push(value);
        }
        let deg = PI / 180.0;
        let west = xorigin * deg;
        let south = yorigin * deg;
        let res_x = xstep * deg;
        let res_y = ystep * deg;
        let east = west + res_x * (f64::from(columns) - 1.0);
        let north = south + res_y * (f64::from(rows) - 1.0);
        let extent = Extent::try_new(Domain::Geographic, west, south, east, north, res_x, res_y)
            .map_err(|()| Fail::Invalid)?;
        let mut set = Self::fresh();
        set.insert(
            Node {
                width: columns,
                height: rows,
                extent,
                bottom_up: true,
                spp: 1,
                samples: Samples::Flat(samples),
                scale: Vec::new(),
                offset: Vec::new(),
                // prod: nodata: Some(f32::NAN),
                nodata: Some(nan()), // verus
                meta: BTreeMap::new(),
                grid_name: String::new(),
                parent_name: String::new(),
                children: Vec::new(),
                inherit: None,
                horizontal: None,
                vertical: Some(0),
            },
            Attach::Extent,
        );
        if set.roots.is_empty() {
            return Err(Fail::Invalid);
        }
        Ok(set)
    }
    // verus-mirror:end gridset_from_gtx

    // verus-mirror:start gridset_from_ctable2
    // prod: fn from_ctable2(bytes: &[u8]) -> Result<Self, Fail> {
    // verus-begin
    fn from_ctable2(bytes: &[u8]) -> (result: Result<Self, Fail>)
        ensures
            result matches Ok(set) ==> set.nodes@.len() == 1 && set.nodes@[0].wf(),
    {
    // verus-end
        if bytes.len() < 160 || !is_ctable2(bytes) {
            return Err(Fail::Invalid);
        }
        let west = le_f64(bytes, 96)?;
        let south = le_f64(bytes, 104)?;
        let res_x = le_f64(bytes, 112)?;
        let res_y = le_f64(bytes, 120)?;
        let width = le_i32(bytes, 128)?;
        let height = le_i32(bytes, 132)?;
        if width <= 0
            || height <= 0
            || west.abs() > 4.0 * PI
            || south.abs() > PI + 1e-5
            || res_x <= 1e-10
            || res_y <= 1e-10
        {
            return Err(Fail::Invalid);
        }
        let count = usize::try_from(width)
            .ok()
            // prod: .and_then(|w| usize::try_from(height).ok().and_then(|h| w.checked_mul(h)))
            // verus-begin
            .and_then(|w: usize| -> (nodes: Option<usize>)
                ensures nodes matches Some(n) ==> n == w * height,
                { usize::try_from(height).ok().and_then(|h: usize| -> (nodes: Option<usize>)
                    ensures nodes matches Some(n) ==> n == w * h,
                    { w.checked_mul(h) }) })
            // verus-end
            .ok_or(Fail::Invalid)?;
        let data = bytes.get(160..).ok_or(Fail::Invalid)?;
        let needed = count.checked_mul(8).ok_or(Fail::Invalid)?;
        if data.len() < needed {
            return Err(Fail::Invalid);
        }
        // First float is longitude, second is latitude. Already radians.
        assert(data.len() == data@.len()); // verus
        let mut samples = Vec::with_capacity(count * 2);
        // prod: for index in 0..count {
        // verus-begin
        for index in it: 0..count
            invariant
                it.seq().len() == count,
                samples@.len() == 2 * it.index(),
                count * 8 <= data@.len() <= usize::MAX,
        {
        // verus-end
            samples.push(le_f32(data, index * 8)?);
            samples.push(le_f32(data, index * 8 + 4)?);
        }
        let east = west + res_x * (f64::from(width) - 1.0);
        let north = south + res_y * (f64::from(height) - 1.0);
        let extent = Extent::try_new(Domain::Geographic, west, south, east, north, res_x, res_y)
            .map_err(|()| Fail::Invalid)?;
        let mut set = Self::fresh();
        set.insert(
            Node {
                width,
                height,
                extent,
                bottom_up: true,
                spp: 2,
                samples: Samples::Flat(samples),
                scale: Vec::new(),
                offset: Vec::new(),
                nodata: None,
                meta: BTreeMap::new(),
                grid_name: String::new(),
                parent_name: String::new(),
                children: Vec::new(),
                inherit: None,
                horizontal: Some(HorizSpec {
                    lat: 1,
                    lon: 0,
                    to_radian: 1.0,
                    positive_east: false,
                }),
                vertical: None,
            },
            Attach::Extent,
        );
        if set.roots.is_empty() {
            return Err(Fail::Invalid);
        }
        Ok(set)
    }
    // verus-mirror:end gridset_from_ctable2
}

// verus-mirror:start h_corner
// prod: fn h_corner(node: &Node, x: i32, y: i32) -> Option<(f64, f64)> {
// verus-begin
fn h_corner(node: &Node, x: i32, y: i32) -> (result: Option<(f64, f64)>)
    requires
        node.wf(),
    ensures
        result is Some ==> 0 <= x < node.width && 0 <= y < node.height,
{
// verus-end
    let spec = node.horizontal.as_ref()?;
    let lat = node.value(spec.lat, x, y)?;
    let lon = node.value(spec.lon, x, y)?;
    if node.nodata_value(lat) || node.nodata_value(lon) {
        return None;
    }
    let lat_r = round_factor(lat, spec.to_radian);
    let mut lon_r = round_factor(lon, spec.to_radian);
    if !spec.positive_east {
        // prod: lon_r = -lon_r;
        lon_r = minus(lon_r); // verus
    }
    Some((lon_r, lat_r))
}
// verus-mirror:end h_corner

// verus-mirror:start h_interpolate
// prod: fn h_interpolate(node: &Node, east: f64, north: f64) -> Option<(f64, f64)> {
// verus-begin
fn h_interpolate(node: &Node, east: f64, north: f64) -> Option<(f64, f64)>
    requires
        node.wf(),
{
// verus-end
    let x = east / node.extent.res_x;
    let y = north / node.extent.res_y;
    let mut ix = floor_i32(x);
    let mut iy = floor_i32(y);
    let mut fx = x - f64::from(ix);
    let mut fy = y - f64::from(iy);
    (ix, fx) = snap_index(ix, fx, node.width)?;
    (iy, fy) = snap_index(iy, fy, node.height)?;
    let (lon00, lat00) = h_corner(node, ix, iy)?;
    let (lon10, lat10) = h_corner(node, ix + 1, iy)?;
    let (lon01, lat01) = h_corner(node, ix, iy + 1)?;
    let (lon11, lat11) = h_corner(node, ix + 1, iy + 1)?;
    let mut west = 1.0 - fx;
    let mut east_w = fx;
    let mut north_w = west;
    let mut north_e = east_w;
    north_e *= fy;
    north_w *= fy;
    let south = 1.0 - fy;
    west *= south;
    east_w *= south;
    Some((
        west * lon00 + east_w * lon10 + north_w * lon01 + north_e * lon11,
        west * lat00 + east_w * lat10 + north_w * lat01 + north_e * lat11,
    ))
}
// verus-mirror:end h_interpolate

// verus-mirror:start sample_raw
// prod: fn sample_raw(node: &Node, sample: usize, x: i32, y: i32) -> Option<f64> {
// verus-begin
fn sample_raw(node: &Node, sample: usize, x: i32, y: i32) -> (result: Option<f64>)
    requires
        node.wf(),
    ensures
        result is Some ==> node.has(sample as int, x as int, y as int),
{
// verus-end
    let value = node.value(sample, x, y)?;
    if node.nodata_value(value) {
        return None;
    }
    Some(f64::from(value))
}
// verus-mirror:end sample_raw

// verus-mirror:start remaining_corners
fn remaining_corners(
    node: &Node,
    sample: usize,
    (ix, iy): (i32, i32),
    (fx, fy): (f64, f64),
)
    -> Option<f64>
    // verus-begin
    requires
        node.wf(),
        ix < i32::MAX,
        iy < i32::MAX,
    // verus-end
{
    let corners = [
        (ix, iy, (1.0 - fx) * (1.0 - fy)),
        (ix + 1, iy, fx * (1.0 - fy)),
        (ix, iy + 1, (1.0 - fx) * fy),
        (ix + 1, iy + 1, fx * fy),
    ];
    let mut sum = 0.0;
    let mut total = 0.0;
    // prod: for (x, y, weight) in corners {
    // verus-begin
    for at in 0..4usize
        invariant node.wf(),
    {
        let (x, y, weight) = corners[at];
    // verus-end
        if let Some(value) = sample_raw(node, sample, x, y) {
            sum += value * weight;
            total += weight;
        }
    }
    (total > 0.0).then_some(sum / total)
}
// verus-mirror:end remaining_corners

// verus-mirror:start g_shift
fn g_shift(plan: &Plan, take: impl Fn(usize) -> Option<f64>) -> Option<Shift>
    requires forall|sample: usize| #[trigger] call_requires(take, (sample,)), // verus
{
    let (Some(x), Some(y)) = (plan.x, plan.y) else {
        return Some(Shift {
            x: 0.0,
            y: 0.0,
            z: match plan.z {
                Some(sample) => take(sample)?,
                None => 0.0,
            },
        });
    };
    let shift = Shift {
        x: take(x)?,
        y: take(y)?,
        z: match plan.z {
            Some(sample) => take(sample)?,
            None => 0.0,
        },
    };
    Some(finish_shift(shift, plan))
}
// verus-mirror:end g_shift

// verus-mirror:start g_interpolate
// prod: fn g_interpolate(set: &GridSet, id: usize, xy: (f64, f64), plan: &Plan) -> Option<Shift> {
// verus-begin
fn g_interpolate(set: &GridSet, id: usize, xy: (f64, f64), plan: &Plan) -> Option<Shift>
    requires
        id < set.nodes@.len(),
        set.nodes@[id as int].wf(),
{
// verus-end
    let node = &set.nodes[id];
    let extent = node.extent;
    let x = (xy.0 - extent.west) * extent.inv_x;
    let y = (xy.1 - extent.south) * extent.inv_y;
    let mut ix = floor_i32(x);
    let mut iy = floor_i32(y);
    let mut fx = x - f64::from(ix);
    let mut fy = y - f64::from(iy);
    (ix, fx) = snap_index(ix, fx, node.width)?;
    (iy, fy) = snap_index(iy, fy, node.height)?;
    // prod: if let (None, Some(sample)) = (plan.x.and(plan.y), plan.z) {
    if let (None, Some(sample)) = (second_of(plan.x, plan.y), plan.z) { // verus
        // prod: let complete =
        // prod: (iy..=iy + 1).all(|y| (ix..=ix + 1).all(|x| sample_raw(node, sample, x, y).is_some()));
        let complete = every_node(node, sample, iy..=iy + 1, ix..=ix + 1); // verus
        if !complete {
            let z = remaining_corners(node, sample, (ix, iy), (fx, fy))?;
            return Some(Shift { x: 0.0, y: 0.0, z });
        }
    }
    if plan.bilinear {
        // prod: return g_shift(plan, |sample| {
        return g_shift(plan, |sample: usize| -> Option<f64> { // verus
            let v00 = sample_raw(node, sample, ix, iy)?;
            let v10 = sample_raw(node, sample, ix + 1, iy)?;
            let v01 = sample_raw(node, sample, ix, iy + 1)?;
            let v11 = sample_raw(node, sample, ix + 1, iy + 1)?;
            Some(bilinear(fx, fy, v00, v10, v01, v11))
        });
    }
    if (fx <= 0.5 && ix > 0) || ix + 2 == node.width {
        ix -= 1;
        fx += 1.0;
    }
    if (fy <= 0.5 && iy > 0) || iy + 2 == node.height {
        iy -= 1;
        fy += 1.0;
    }
    // prod: g_shift(plan, |sample| {
    g_shift(plan, |sample: usize| -> Option<f64> { // verus
        let mut rows = [0.0; 3];
        // prod: for (value, y) in rows.iter_mut().zip(iy..iy + 3) {
        // verus-begin
        for (value, y) in rows.iter_mut().zip(iy..iy + 3)
            invariant
                node.wf(),
                -2 <= ix <= i32::MAX - 3,
        {
        // verus-end
            let x0 = sample_raw(node, sample, ix, y)?;
            let x1 = sample_raw(node, sample, ix + 1, y)?;
            let x2 = sample_raw(node, sample, ix + 2, y)?;
            *value = quadratic(fx, x0, x1, x2);
        }
        Some(quadratic(fy, rows[0], rows[1], rows[2]))
    })
}
// verus-mirror:end g_interpolate

// verus-mirror:start bilinear_sample
// prod: fn bilinear_sample(node: &Node, sample: usize, lon: f64, lat: f64) -> Result<f64, TransformError> {
// verus-begin
fn bilinear_sample(node: &Node, sample: usize, lon: f64, lat: f64) -> Result<f64, TransformError>
    requires
        node.wf(),
{
// verus-end
    let extent = node.extent;
    if !extent.geographic {
        return Err(TransformError::OutsideGrid);
    }
    let width = f64::from(node.width);
    let mut grid_x = (lon - extent.west) * extent.inv_x;
    if lon < extent.west {
        grid_x = if extent.full_world() {
            wrap_mod(grid_x, width)
        } else {
            (lon + TAU - extent.west) * extent.inv_x
        };
    } else if lon > extent.east {
        grid_x = if extent.full_world() {
            wrap_mod(grid_x, width)
        } else {
            (lon - TAU - extent.west) * extent.inv_x
        };
    }
    let grid_y = (lat - extent.south) * extent.inv_y;
    let ix = floor_i32(grid_x);
    let iy = floor_i32(grid_y);
    if ix < 0 || ix >= node.width || iy < 0 || iy >= node.height {
        return Err(TransformError::OutsideGrid);
    }
    let fx = grid_x - f64::from(ix);
    let fy = grid_y - f64::from(iy);
    let ix2 = if ix + 1 >= node.width {
        if extent.full_world() {
            0
        } else {
            node.width - 1
        }
    } else {
        ix + 1
    };
    let iy2 = if iy + 1 >= node.height {
        node.height - 1
    } else {
        iy + 1
    };
    let read = |x, y| node.value(sample, x, y).ok_or(TransformError::OutsideGrid);
    let a = read(ix, iy)?;
    let b = read(ix2, iy)?;
    let c = read(ix, iy2)?;
    let d = read(ix2, iy2)?;
    let valid = |value: f32| !node.nodata_value(value);
    let corners = [(a, valid(a)), (b, valid(b)), (c, valid(c)), (d, valid(d))];
    let count = corners.iter().filter(|(_, ok)| *ok).count();
    if count == 0 {
        return Err(TransformError::OutsideGrid);
    }
    let xy = fx * fy;
    let weights = [1.0 - fx - fy + xy, fx - xy, fy - xy, xy];
    let values = [f64::from(a), f64::from(b), f64::from(c), f64::from(d)];
    if count == 4 {
        let mut sum = 0.0;
        for index in 0..4 {
            sum += values[index] * weights[index];
        }
        return Ok(sum);
    }
    let mut sum = 0.0;
    let mut weight = 0.0;
    for index in 0..4 {
        if corners[index].1 {
            sum += values[index] * weights[index];
            weight += weights[index];
        }
    }
    if weight == 0.0 {
        return Err(TransformError::OutsideGrid);
    }
    Ok(sum / weight)
}
// verus-mirror:end bilinear_sample

// verus-mirror:start gs_le_f64
// prod: fn le_f64(bytes: &[u8], offset: usize) -> Result<f64, Fail> {
// verus-begin
fn le_f64(bytes: &[u8], offset: usize) -> (result: Result<f64, Fail>)
    requires
        offset + 8 <= usize::MAX,
    ensures
        result is Ok <==> offset + 8 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 8).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 8];
    raw.copy_from_slice(slice);
    Ok(f64::from_le_bytes(raw))
}
// verus-mirror:end gs_le_f64

// verus-mirror:start gs_le_f32
// prod: fn le_f32(bytes: &[u8], offset: usize) -> Result<f32, Fail> {
// verus-begin
fn le_f32(bytes: &[u8], offset: usize) -> (result: Result<f32, Fail>)
    requires
        offset + 4 <= usize::MAX,
    ensures
        result is Ok <==> offset + 4 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 4).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 4];
    raw.copy_from_slice(slice);
    Ok(f32::from_le_bytes(raw))
}
// verus-mirror:end gs_le_f32

// verus-mirror:start gs_le_i32
// prod: fn le_i32(bytes: &[u8], offset: usize) -> Result<i32, Fail> {
// verus-begin
fn le_i32(bytes: &[u8], offset: usize) -> (result: Result<i32, Fail>)
    requires
        offset + 4 <= usize::MAX,
    ensures
        result is Ok <==> offset + 4 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 4).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 4];
    raw.copy_from_slice(slice);
    Ok(i32::from_le_bytes(raw))
}
// verus-mirror:end gs_le_i32

// verus-mirror:start gs_be_f64
// prod: fn be_f64(bytes: &[u8], offset: usize) -> Result<f64, Fail> {
// verus-begin
fn be_f64(bytes: &[u8], offset: usize) -> (result: Result<f64, Fail>)
    requires
        offset + 8 <= usize::MAX,
    ensures
        result is Ok <==> offset + 8 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 8).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 8];
    raw.copy_from_slice(slice);
    Ok(f64::from_be_bytes(raw))
}
// verus-mirror:end gs_be_f64

// verus-mirror:start gs_be_f32
// prod: fn be_f32(bytes: &[u8], offset: usize) -> Result<f32, Fail> {
// verus-begin
fn be_f32(bytes: &[u8], offset: usize) -> (result: Result<f32, Fail>)
    requires
        offset + 4 <= usize::MAX,
    ensures
        result is Ok <==> offset + 4 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 4).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 4];
    raw.copy_from_slice(slice);
    Ok(f32::from_be_bytes(raw))
}
// verus-mirror:end gs_be_f32

// verus-mirror:start gs_be_i32
// prod: fn be_i32(bytes: &[u8], offset: usize) -> Result<i32, Fail> {
// verus-begin
fn be_i32(bytes: &[u8], offset: usize) -> (result: Result<i32, Fail>)
    requires
        offset + 4 <= usize::MAX,
    ensures
        result is Ok <==> offset + 4 <= bytes@.len(),
{
// verus-end
    let slice = bytes.get(offset..offset + 4).ok_or(Fail::Invalid)?;
    let mut raw = [0_u8; 4];
    raw.copy_from_slice(slice);
    Ok(i32::from_be_bytes(raw))
}
// verus-mirror:end gs_be_i32

} // verus!

fn main() {}
