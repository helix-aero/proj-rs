use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(std::str::Utf8Error);

pub assume_specification[ std::str::from_utf8 ](bytes: &[u8]) -> Result<&str, std::str::Utf8Error>
;

pub assume_specification[ <usize>::div_ceil ](value: usize, by: usize) -> (result: usize)
    requires
        by > 0,
    ensures
        result == (value + by - 1) / (by as int),
;

pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (copy: Vec<T>)
    ensures
        copy@.len() == slice@.len(),
;

pub assume_specification<T, A: std::alloc::Allocator>[ Vec::<T, A>::shrink_to_fit ](list: &mut Vec<T, A>)
    ensures
        final(list)@ == old(list)@,
;

pub assume_specification[ <f64>::abs ](value: f64) -> f64
;

pub assume_specification[ <f64>::from_le_bytes ](bytes: [u8; 8]) -> f64
;

pub assume_specification[ <f32>::from_le_bytes ](bytes: [u8; 4]) -> f32
;

pub assume_specification[ <i32>::from_le_bytes ](bytes: [u8; 4]) -> i32
;

#[derive(Clone, Copy, PartialEq)]
enum Missing {
    Never,
    Gtx,
    Tiff(Option<f32>),
}

struct Grid {
    width: usize,
    height: usize,
    samples: usize,
    values: Vec<f32>,
    west: f64,
    south: f64,
    east: f64,
    north: f64,
    res_x: f64,
    res_y: f64,
    geographic: bool,
    desc: Vec<String>,
    unit: Vec<String>,
    missing: Missing,
}

struct Entry {
    tag: u16,
    kind: u16,
    n: u32,
    raw: u32,
}

struct Placed {
    west: f64,
    south: f64,
    east: f64,
    north: f64,
    res_x: f64,
    res_y: f64,
    geographic: bool,
    bottom_up: bool,
}

struct Bands {
    desc: Vec<String>,
    unit: Vec<String>,
    scale: Vec<f64>,
    offset: Vec<f64>,
}

enum Predictor {
    Float,
}

enum ByteOrder {
    Little,
}

const DEFLATE_MOST: usize = 1032;

#[verifier::external_body]
const DEG_TO_RAD: f64 = std::f64::consts::PI / 180.0;

#[verifier::external_body]
fn half_turn() -> f64 {
    std::f64::consts::PI
}

#[verifier::external_body]
fn in_turn(value: f64) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn dim(value: usize) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn scaled(value: f32, scale: f64, offset: f64) -> f32 {
    unimplemented!()
}

#[verifier::external_body]
fn bytes_of(blocks: &Vec<Vec<u8>>) -> usize {
    blocks.iter().map(Vec::len).sum::<usize>()
}

#[verifier::external_body]
fn any_cut_off(entries: &Vec<Entry>, bytes: &[u8]) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn without_padding(text: &str) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn zlib_decode(data: &[u8]) -> Option<Vec<u8>> {
    unimplemented!()
}

#[verifier::external_body]
fn undo_predictor(
    out: &mut [u8],
    row_bytes: usize,
    stride: usize,
    bits: u32,
    predictor: Predictor,
    order: ByteOrder,
) -> Result<(), ()> {
    unimplemented!()
}

#[verifier::external_body]
fn gdal_nodata(entries: &[Entry], bytes: &[u8]) -> Option<f32> {
    unimplemented!()
}

#[verifier::external_body]
fn gdal_bands(entries: &[Entry], bytes: &[u8], samples: usize) -> (bands: Bands)
    ensures
        bands.desc@.len() == samples,
        bands.unit@.len() == samples,
        bands.scale@.len() == samples,
        bands.offset@.len() == samples,
{
    unimplemented!()
}

spec fn down(height: usize, block_h: usize) -> int {
    (height + block_h - 1) / (block_h as int)
}

proof fn ceil_at_most(a: int, b: int)
    requires
        a > 0,
        b > 0,
    ensures
        0 <= (a + b - 1) / b <= a,
{
    let c = (a + b - 1) / b;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a + b - 1, b);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a + b - 1, b);
    assert(c <= a) by (nonlinear_arith) requires b * c <= a + b - 1, a > 0, b > 0;
}

proof fn in_grid(y: int, x: int, sample: int, height: int, width: int, samples: int)
    requires
        0 <= y < height,
        0 <= x < width,
        0 <= sample < samples,
    ensures
        0 <= y * width,
        0 <= (y * width + x) * samples,
        (y * width + x) * samples + sample < width * height * samples,
        y * width + x < width * height * samples,
{
    assert(0 <= y * width) by (nonlinear_arith) requires 0 <= y, 0 < width;
    assert(y * width + width <= width * height) by (nonlinear_arith) requires y + 1 <= height, 0 < width;
    let pixel = y * width + x;
    let all = width * height;
    assert(0 <= pixel * samples) by (nonlinear_arith) requires 0 <= pixel, 0 < samples;
    assert(pixel * samples + samples <= all * samples) by (nonlinear_arith) requires pixel + 1 <= all, 0 < samples;
    assert(all <= all * samples) by (nonlinear_arith) requires 0 < all, 1 <= samples;
}

impl Grid {
    spec fn wf(self) -> bool {
        &&& self.width > 0
        &&& self.height > 0
        &&& self.samples > 0
        &&& self.values@.len() == self.width * self.height * self.samples
        &&& self.desc@.len() == self.samples
        &&& self.unit@.len() == self.samples
    }

    // verus-mirror:start grid_value
    // prod: pub(super) fn value(&self, x: usize, y: usize, sample: usize) -> Option<f32> {
    // verus-begin
    fn value(&self, x: usize, y: usize, sample: usize) -> (result: Option<f32>)
        requires
            self.wf(),
        ensures
            result is Some <==> x < self.width && y < self.height && sample < self.samples,
            result matches Some(value) ==> value == self.values@[(y * self.width + x) * self.samples + sample],
    {
        proof {
            if x < self.width && y < self.height && sample < self.samples {
                in_grid(y as int, x as int, sample as int, self.height as int, self.width as int, self.samples as int);
                assert(self.values.len() == self.values@.len());
            }
        }
    // verus-end
        if x >= self.width || y >= self.height || sample >= self.samples {
            return None;
        }
        self.values
            .get(((y * self.width) + x) * self.samples + sample)
            .copied()
    }
    // verus-mirror:end grid_value
}

// verus-mirror:start tiff_open_tiff
// prod: pub(super) fn open_tiff(bytes: &[u8]) -> Option<Grid> {
// verus-begin
fn open_tiff(bytes: &[u8]) -> (result: Option<Grid>)
    ensures
        result matches Some(grid) ==> grid.wf(),
{
// verus-end
    if bytes.len() < 8 || bytes[0] != b'I' || bytes[1] != b'I' || u16_at(bytes, 2)? != 42 {
        return None;
    }
    let mut ifd = usize::try_from(u32_at(bytes, 4)?).ok()?;
    let mut entries = Vec::new();
    let count = usize::from(u16_at(bytes, ifd)?);
    ifd += 2;
    // prod: for _ in 0..count {
    // verus-begin
    for _ in it: 0..count
        invariant
            count <= u16::MAX,
            it.seq().len() == count,
            ifd <= u32::MAX + 2 + 12 * it.index(),
    {
    // verus-end
        let tag = u16_at(bytes, ifd)?;
        let kind = u16_at(bytes, ifd + 2)?;
        let n = u32_at(bytes, ifd + 4)?;
        let raw = u32_at(bytes, ifd + 8)?;
        entries.push(Entry { tag, kind, n, raw });
        ifd += 12;
    }
    // prod: if entries.iter().any(|entry| cut_off(entry, bytes)) {
    if any_cut_off(&entries, bytes) { // verus
        return None;
    }
    let width = entry_usize(&entries, bytes, 256)?;
    let height = entry_usize(&entries, bytes, 257)?;
    if width == 0 || height == 0 || width > 100_000 || height > 100_000 {
        return None;
    }
    let samples = entry_usize(&entries, bytes, 277).unwrap_or(1);
    if samples == 0 || samples > 16 {
        return None;
    }
    let compression = entry_u16(&entries, 259).unwrap_or(1);
    if compression != 1 && compression != 8 {
        return None;
    }
    let planar = entry_u16(&entries, 284).unwrap_or(1);
    let rows_per = entry_usize(&entries, bytes, 278).unwrap_or(height);
    if rows_per == 0 {
        return None;
    }
    let tile = match (
        entry_usize(&entries, bytes, 322),
        entry_usize(&entries, bytes, 323),
    ) {
        (Some(tile_w), Some(tile_h)) if tile_w > 0 && tile_h > 0 => Some((tile_w, tile_h)),
        (None, None) => None,
        _ => return None,
    };
    let predictor = entry_u16(&entries, 317).unwrap_or(1);
    if predictor != 1 && predictor != 3 {
        return None;
    }
    let bits = entry_shorts(&entries, bytes, 258)?;
    let formats = entry_shorts(&entries, bytes, 339)?;
    if bits.len() != samples || formats.len() != samples {
        return None;
    }
    if bits.iter().any(|bit| *bit != 32) || formats.iter().any(|fmt| *fmt != 3) {
        return None;
    }
    let (block_w, block_h, offsets_tag, counts_tag) = match tile {
        Some((tile_w, tile_h)) => (tile_w, tile_h, 324, 325),
        None => (width, rows_per, 273, 279),
    };
    let across = width.div_ceil(block_w);
    // verus-begin
    proof {
        ceil_at_most(width as int, block_w as int);
        ceil_at_most(height as int, block_h as int);
        assert(0 <= across * down(height, block_h) <= 100_000 * 100_000) by (nonlinear_arith)
            requires 0 <= across <= 100_000, 0 <= down(height, block_h) <= 100_000;
    }
    // verus-end
    let per_plane = across * height.div_ceil(block_h);
    let offsets = entry_u32s(&entries, bytes, offsets_tag)?;
    let counts = entry_u32s(&entries, bytes, counts_tag)?;
    let planes = if planar == 2 { samples } else { 1 };
    // verus-begin
    assert(0 <= per_plane * planes <= 100_000 * 100_000 * 16) by (nonlinear_arith)
        requires 0 <= per_plane <= 100_000 * 100_000, 0 < planes <= 16;
    // verus-end
    if offsets.len() != per_plane * planes || counts.len() != offsets.len() {
        return None;
    }
    let stride = if planar == 2 { 1 } else { samples };
    let row_bytes = block_w.checked_mul(4)?.checked_mul(stride)?;
    let block_bytes = row_bytes.checked_mul(block_h.min(height))?;
    let mut blocks = Vec::with_capacity(offsets.len());
    let mut left = bytes.len().saturating_mul(DEFLATE_MOST);
    for (offset, count) in offsets.iter().zip(counts.iter()) {
        let start = usize::try_from(*offset).ok()?;
        let size = usize::try_from(*count).ok()?;
        let raw = bytes.get(start..start + size)?;
        let decoded = if compression == 8 {
            let mut decoded = zlib_decode(raw)?;
            decoded.truncate(block_bytes);
            decoded.shrink_to_fit();
            decoded
        } else {
            raw[..size.min(block_bytes)].to_vec()
        };
        left = left.checked_sub(decoded.len())?;
        blocks.push(decoded);
    }
    if predictor == 3 {
        // prod: for block in &mut blocks {
        for block in blocks.iter_mut() { // verus
            undo_predictor(
                block,
                row_bytes,
                stride,
                32,
                Predictor::Float,
                ByteOrder::Little,
            )
            .ok()?;
        }
    }
    let placed = tiff_extent(&entries, bytes, width, height)?;
    let Placed {
        west,
        south,
        east,
        north,
        res_x,
        res_y,
        geographic,
        bottom_up,
    } = placed;
    let Bands {
        desc,
        unit,
        scale,
        offset,
    } = gdal_bands(&entries, bytes, samples);
    let missing = Missing::Tiff(gdal_nodata(&entries, bytes));
    let count = width.checked_mul(height)?.checked_mul(samples)?;
    // prod: if blocks.iter().map(Vec::len).sum::<usize>() / 4 < count {
    if bytes_of(&blocks) / 4 < count { // verus
        return None;
    }
    let mut values = vec![0.0_f32; count];
    for tiff_row in 0..height
        // verus-begin
        invariant
            values@.len() == count == width * height * samples,
            width <= 100_000,
            height <= 100_000,
            samples <= 16,
            block_w > 0,
            block_h > 0,
            block_w <= u32::MAX,
            across <= 100_000,
            per_plane <= 100_000 * 100_000,
            scale@.len() == samples,
            offset@.len() == samples,
        // verus-end
    {
        let y_south = if bottom_up {
            tiff_row
        } else {
            height - 1 - tiff_row
        };
        // verus-begin
        proof {
            vstd::arithmetic::div_mod::lemma_div_nonincreasing(tiff_row as int, block_h as int);
            vstd::arithmetic::div_mod::lemma_mod_decreases(tiff_row as nat, block_h as nat);
        }
        // verus-end
        let block_row = tiff_row / block_h;
        let row_in_block = tiff_row % block_h;
        for x in 0..width
            // verus-begin
            invariant
                values@.len() == count == width * height * samples,
                width <= 100_000,
                height <= 100_000,
                samples <= 16,
                block_w > 0,
                block_h > 0,
                block_w <= u32::MAX,
                across <= 100_000,
                per_plane <= 100_000 * 100_000,
                scale@.len() == samples,
                offset@.len() == samples,
                y_south < height,
                block_row <= tiff_row < height,
                row_in_block <= tiff_row,
            // verus-end
        {
            // verus-begin
            proof {
                vstd::arithmetic::div_mod::lemma_div_nonincreasing(x as int, block_w as int);
                vstd::arithmetic::div_mod::lemma_mod_decreases(x as nat, block_w as nat);
                assert(0 <= block_row * across <= 100_000 * 100_000) by (nonlinear_arith)
                    requires 0 <= block_row <= 100_000, 0 <= across <= 100_000;
                assert(0 <= row_in_block * block_w <= 100_000 * u32::MAX) by (nonlinear_arith)
                    requires 0 <= row_in_block <= 100_000, 0 <= block_w <= u32::MAX;
            }
            // verus-end
            let index_in_plane = block_row * across + x / block_w;
            let col_in_block = x % block_w;
            for sample in 0..samples
                // verus-begin
                invariant
                    values@.len() == count == width * height * samples,
                    width <= 100_000,
                    height <= 100_000,
                    samples <= 16,
                    block_w > 0,
                    block_h > 0,
                    block_w <= u32::MAX,
                    across <= 100_000,
                    per_plane <= 100_000 * 100_000,
                    scale@.len() == samples,
                    offset@.len() == samples,
                    y_south < height,
                    x < width,
                    index_in_plane <= 100_000 * 100_000 + 100_000,
                    row_in_block * block_w <= 100_000 * u32::MAX,
                    col_in_block <= x,
                // verus-end
            {
                // verus-begin
                proof {
                    let place = row_in_block * block_w + col_in_block;
                    assert(0 <= sample * per_plane <= 16 * 100_000 * 100_000) by (nonlinear_arith)
                        requires 0 <= sample < 16, 0 <= per_plane <= 100_000 * 100_000;
                    assert(0 <= row_in_block * block_w) by (nonlinear_arith);
                    assert(0 <= place * samples <= 16 * (100_000 * u32::MAX + 100_000)) by (nonlinear_arith)
                        requires 0 <= place <= 100_000 * u32::MAX + 100_000, 0 <= samples <= 16;
                    in_grid(y_south as int, x as int, sample as int, height as int, width as int, samples as int);
                }
                // verus-end
                let block_index = if planar == 2 {
                    sample * per_plane + index_in_plane
                } else {
                    index_in_plane
                };
                let block = blocks.get(block_index)?;
                let pixel = if planar == 2 {
                    (row_in_block * block_w + col_in_block) * 4
                } else {
                    (row_in_block * block_w + col_in_block) * samples * 4 + sample * 4
                };
                let value = f32_at(block, pixel, true)?;
                let slot = (y_south * width + x) * samples + sample;
                values[slot] = if missing == Missing::Tiff(Some(value)) {
                    value
                } else {
                    scaled(value, scale[sample], offset[sample])
                };
            }
        }
    }
    Some(Grid {
        width,
        height,
        samples,
        values,
        west,
        south,
        east,
        north,
        res_x,
        res_y,
        geographic,
        desc,
        unit,
        missing,
    })
}
// verus-mirror:end tiff_open_tiff

// verus-mirror:start tiff_find
fn find(entries: &[Entry], tag: u16) -> Option<&Entry> {
    entries.iter().find(|entry| entry.tag == tag)
}
// verus-mirror:end tiff_find

// verus-mirror:start tiff_entry_u16
fn entry_u16(entries: &[Entry], tag: u16) -> Option<u16> {
    let entry = find(entries, tag)?;
    if entry.kind == 3 && entry.n == 1 {
        u16::try_from(entry.raw & 0xffff).ok()
    } else if entry.kind == 4 && entry.n == 1 {
        u16::try_from(entry.raw).ok()
    } else {
        None
    }
}
// verus-mirror:end tiff_entry_u16

// verus-mirror:start tiff_entry_usize
// prod: fn entry_usize(entries: &[Entry], bytes: &[u8], tag: u16) -> Option<usize> {
// verus-begin
fn entry_usize(entries: &[Entry], bytes: &[u8], tag: u16) -> (result: Option<usize>)
    ensures
        result matches Some(value) ==> value <= u32::MAX,
{
// verus-end
    let entry = find(entries, tag)?;
    let value = if entry.n == 1 && (entry.kind == 3 || entry.kind == 4) {
        if entry.kind == 3 {
            entry.raw & 0xffff
        } else {
            entry.raw
        }
    } else {
        let values = entry_u32s(entries, bytes, tag)?;
        *values.first()?
    };
    usize::try_from(value).ok()
}
// verus-mirror:end tiff_entry_usize

// verus-mirror:start tiff_entry_shorts
// prod: fn entry_shorts(entries: &[Entry], bytes: &[u8], tag: u16) -> Option<Vec<u16>> {
// verus-begin
fn entry_shorts(entries: &[Entry], bytes: &[u8], tag: u16) -> (result: Option<Vec<u16>>)
    ensures
        result matches Some(list) ==> 0 < list@.len() <= u32::MAX,
{
// verus-end
    let entry = find(entries, tag)?;
    if entry.kind != 3 {
        return None;
    }
    let n = usize::try_from(entry.n).ok()?;
    if n == 0 {
        return None;
    }
    if n == 1 {
        return Some(vec![u16::try_from(entry.raw & 0xffff).ok()?]);
    }
    if n == 2 && entry.kind == 3 {
        let lo = u16::try_from(entry.raw & 0xffff).ok()?;
        let hi = u16::try_from(entry.raw >> 16).ok()?;
        return Some(vec![lo, hi]);
    }
    let start = usize::try_from(entry.raw).ok()?;
    let mut out = Vec::with_capacity(n.min(bytes.len()));
    // prod: for index in 0..n {
    // verus-begin
    for index in it: 0..n
        invariant
            n <= u32::MAX,
            start <= u32::MAX,
            it.seq().len() == n,
            out@.len() == it.index(),
    {
    // verus-end
        out.push(u16_at(bytes, start + index * 2)?);
    }
    Some(out)
}
// verus-mirror:end tiff_entry_shorts

// verus-mirror:start tiff_entry_u32s
fn entry_u32s(entries: &[Entry], bytes: &[u8], tag: u16) -> Option<Vec<u32>> {
    let entry = find(entries, tag)?;
    let n = usize::try_from(entry.n).ok()?;
    if entry.kind == 3 {
        return Some(
            entry_shorts(entries, bytes, tag)?
                .into_iter()
                .map(u32::from)
                .collect(),
        );
    }
    if entry.kind != 4 {
        return None;
    }
    if n == 1 {
        return Some(vec![entry.raw]);
    }
    let start = usize::try_from(entry.raw).ok()?;
    let mut out = Vec::with_capacity(n.min(bytes.len()));
    for index in 0..n
        invariant n <= u32::MAX, start <= u32::MAX, // verus
    {
        out.push(u32_at(bytes, start + index * 4)?);
    }
    Some(out)
}
// verus-mirror:end tiff_entry_u32s

// verus-mirror:start tiff_entry_f64s
fn entry_f64s(entries: &[Entry], bytes: &[u8], tag: u16) -> Option<Vec<f64>> {
    let entry = find(entries, tag)?;
    if entry.kind != 12 {
        return None;
    }
    let n = usize::try_from(entry.n).ok()?;
    let start = usize::try_from(entry.raw).ok()?;
    let mut out = Vec::with_capacity(n.min(bytes.len()));
    for index in 0..n
        invariant n <= u32::MAX, start <= u32::MAX, // verus
    {
        out.push(f64_at(bytes, start + index * 8, true)?);
    }
    Some(out)
}
// verus-mirror:end tiff_entry_f64s

// verus-mirror:start tiff_tiff_extent
fn tiff_extent(entries: &[Entry], bytes: &[u8], width: usize, height: usize) -> Option<Placed>
    requires width > 0, height > 0, // verus
{
    let mut geographic = true;
    let mut pixel_is_area = false;
    if let Some(keys) = entry_shorts(entries, bytes, 34735) {
        if keys.len() < 4 || keys.len() % 4 != 0 || keys[0] != 1 {
            return None;
        }
        let mut index = 4;
        while index + 3 < keys.len()
            invariant index <= keys@.len() + 4, keys@.len() <= u32::MAX, // verus
            decreases keys@.len() + 4 - index, // verus
        {
            let key = keys[index];
            let value = keys[index + 3];
            if key == 1024 {
                if value == 1 {
                    geographic = false;
                } else if value != 2 {
                    return None;
                }
            } else if key == 1025 && value == 1 {
                pixel_is_area = true;
            }
            index += 4;
        }
    }
    let (h_res, v_res, mut west, mut north) =
        if let Some(matrix) = entry_f64s(entries, bytes, 34264) {
            if matrix.len() != 16 || matrix[1] != 0.0 || matrix[4] != 0.0 {
                return None;
            }
            // prod: (matrix[0], -matrix[5], matrix[3], matrix[7])
            (matrix[0], minus(matrix[5]), matrix[3], matrix[7]) // verus
        } else {
            let scale = entry_f64s(entries, bytes, 33550)?;
            let tie = entry_f64s(entries, bytes, 33922)?;
            if scale.len() != 3 || tie.len() != 6 {
                return None;
            }
            let h = scale[0];
            let v = scale[1];
            (h, v, tie[3] - tie[0] * h, tie[4] + tie[1] * v)
        };
    if pixel_is_area {
        west += 0.5 * h_res;
        north -= 0.5 * v_res;
    }
    let mul = if geographic { DEG_TO_RAD } else { 1.0 };
    let extent_west = west * mul;
    let mut extent_north = north * mul;
    let res_x = h_res * mul;
    let res_y = v_res.abs() * mul;
    let extent_east = (west + h_res * dim(width - 1)) * mul;
    let mut extent_south = (north - v_res * dim(height - 1)) * mul;
    let bottom_up = v_res < 0.0;
    if v_res < 0.0 {
        std::mem::swap(&mut extent_north, &mut extent_south);
    }
    // prod: let pi = std::f64::consts::PI;
    let pi = half_turn(); // verus
    let sane = (!geographic
        || (extent_west.abs() <= 4.0 * pi
            && extent_east.abs() <= 4.0 * pi
            && extent_north.abs() <= pi + 1e-5
            && extent_south.abs() <= pi + 1e-5))
        && extent_west < extent_east
        && extent_south < extent_north
        && res_x > 1e-10
        && res_y > 1e-10;
    if !sane {
        return None;
    }
    Some(Placed {
        west: extent_west,
        south: extent_south,
        east: extent_east,
        north: extent_north,
        res_x,
        res_y,
        geographic,
        bottom_up,
    })
}
// verus-mirror:end tiff_tiff_extent

// verus-mirror:start tiff_ascii
fn ascii(entries: &[Entry], bytes: &[u8], tag: u16) -> Option<String> {
    let entry = find(entries, tag)?;
    if entry.kind != 2 {
        return None;
    }
    let len = usize::try_from(entry.n).ok()?;
    let mut raw: Vec<u8> = Vec::new();
    if len <= 4 {
        for slot in 0..entry.n
            invariant entry.n <= 4, // verus
        {
            assert((8 * slot) < 32); // verus
            raw.push(u8::try_from((entry.raw >> (8 * slot)) & 0xff).ok()?);
        }
    } else {
        let start = usize::try_from(entry.raw).ok()?;
        raw.extend_from_slice(bytes.get(start..start.checked_add(len)?)?);
    }
    let text = std::str::from_utf8(&raw).ok()?;
    // prod: Some(text.trim_end_matches('\0').to_owned())
    Some(without_padding(text)) // verus
}
// verus-mirror:end tiff_ascii

// verus-mirror:start tiff_u16_at
fn u16_at(bytes: &[u8], offset: usize) -> Option<u16>
    requires offset + 2 <= usize::MAX, // verus
{
    let chunk = bytes.get(offset..offset + 2)?;
    Some(u16::from_le_bytes([chunk[0], chunk[1]]))
}
// verus-mirror:end tiff_u16_at

// verus-mirror:start tiff_u32_at
fn u32_at(bytes: &[u8], offset: usize) -> Option<u32>
    requires offset + 4 <= usize::MAX, // verus
{
    let chunk = bytes.get(offset..offset + 4)?;
    Some(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]))
}
// verus-mirror:end tiff_u32_at

// verus-mirror:start grid_open_gtx
// prod: fn open_gtx(bytes: &[u8]) -> Option<Grid> {
// verus-begin
fn open_gtx(bytes: &[u8]) -> (result: Option<Grid>)
    ensures
        result matches Some(grid) ==> grid.wf(),
{
// verus-end
    if bytes.len() < 40 {
        return None;
    }
    let yorigin = f64_at(bytes, 0, false)?;
    let mut xorigin = f64_at(bytes, 8, false)?;
    let ystep = f64_at(bytes, 16, false)?;
    let xstep = f64_at(bytes, 24, false)?;
    let rows = i32_at(bytes, 32, false)?;
    let columns = i32_at(bytes, 36, false)?;
    if columns <= 0
        || rows <= 0
        // prod: || !(-360.0..=360.0).contains(&xorigin)
        || !in_turn(xorigin) // verus
        // prod: || !(-90.0..=90.0).contains(&yorigin)
        || !in_turn(yorigin) // verus
        || !(xstep > 0.0 && ystep > 0.0)
    {
        return None;
    }
    if xorigin >= 180.0 {
        xorigin -= 360.0;
    }
    let width = usize::try_from(columns).ok()?;
    let height = usize::try_from(rows).ok()?;
    let count = width.checked_mul(height)?;
    let data = bytes.get(40..count.checked_mul(4)?.checked_add(40)?)?;
    // verus-begin
    assert(data.len() == data@.len());
    assert(0 < width * height) by (nonlinear_arith) requires 0 < width, 0 < height;
    // verus-end
    let mut values = Vec::with_capacity(count);
    // prod: for index in 0..count {
    // verus-begin
    for index in it: 0..count
        invariant
            it.seq().len() == count,
            values@.len() == 1 * it.index(),
            4 * count <= data@.len(),
            data.len() == data@.len(),
    {
    // verus-end
        values.push(f32_at(data, index * 4, false)?);
    }
    let west = xorigin * DEG_TO_RAD;
    let south = yorigin * DEG_TO_RAD;
    let res_x = xstep * DEG_TO_RAD;
    let res_y = ystep * DEG_TO_RAD;
    Some(Grid {
        width,
        height,
        samples: 1,
        values,
        west,
        south,
        east: west + res_x * dim(width - 1),
        north: south + res_y * dim(height - 1),
        res_x,
        res_y,
        geographic: true,
        desc: vec![String::new()],
        unit: vec![String::new()],
        missing: Missing::Gtx,
    })
}
// verus-mirror:end grid_open_gtx

// verus-mirror:start grid_open_ctable2
// prod: fn open_ctable2(bytes: &[u8]) -> Option<Grid> {
// verus-begin
fn open_ctable2(bytes: &[u8]) -> (result: Option<Grid>)
    ensures
        result matches Some(grid) ==> grid.wf(),
{
// verus-end
    if bytes.len() < 160 {
        return None;
    }
    // Little-endian on this host. PROJ swaps only when the host is big-endian.
    let west = f64_at(bytes, 96, true)?;
    let south = f64_at(bytes, 104, true)?;
    let res_x = f64_at(bytes, 112, true)?;
    let res_y = f64_at(bytes, 120, true)?;
    // prod: if west.abs() > 4.0 * std::f64::consts::PI
    if west.abs() > 4.0 * half_turn() // verus
        // prod: || south.abs() > std::f64::consts::PI + 1e-5
        || south.abs() > half_turn() + 1e-5 // verus
        || res_x <= 1e-10
        || res_y <= 1e-10
    {
        return None;
    }
    let width = usize::try_from(i32_at(bytes, 128, true)?).ok()?;
    let height = usize::try_from(i32_at(bytes, 132, true)?).ok()?;
    if width == 0 || height == 0 {
        return None;
    }
    let count = width.checked_mul(height)?;
    let data = bytes.get(160..)?;
    if data.len() / 8 < count {
        return None;
    }
    // PROJ stores (lat, long) after an optional sign flip. deformation calls
    // `pj_hgrid_value`, which passes compensateNTConvention = false, so the
    // first float is east and the second is north, both in mm/year.
    // verus-begin
    assert(data.len() == data@.len());
    assert(0 < width * height) by (nonlinear_arith) requires 0 < width, 0 < height;
    // verus-end
    let mut values = Vec::with_capacity(count * 2);
    // prod: for index in 0..count {
    // verus-begin
    for index in it: 0..count
        invariant
            it.seq().len() == count,
            values@.len() == 2 * it.index(),
            8 * count <= data@.len(),
            data.len() == data@.len(),
    {
    // verus-end
        let east = f32_at(data, index * 8, true)?;
        let north = f32_at(data, index * 8 + 4, true)?;
        values.push(east);
        values.push(north);
    }
    Some(Grid {
        width,
        height,
        samples: 2,
        values,
        west,
        south,
        east: west + res_x * dim(width - 1),
        north: south + res_y * dim(height - 1),
        res_x,
        res_y,
        geographic: true,
        desc: vec!["east".to_owned(), "north".to_owned()],
        unit: vec![String::new(), String::new()],
        missing: Missing::Never,
    })
}
// verus-mirror:end grid_open_ctable2

// verus-mirror:start grid_f64_at
// prod: pub(super) fn f64_at(bytes: &[u8], offset: usize, little: bool) -> Option<f64> {
// verus-begin
fn f64_at(bytes: &[u8], offset: usize, little: bool) -> Option<f64>
    requires
        offset + 8 <= usize::MAX,
{
// verus-end
    let chunk = bytes.get(offset..offset + 8)?;
    let mut raw = [0u8; 8];
    raw.copy_from_slice(chunk);
    if !little {
        raw.reverse();
    }
    Some(f64::from_le_bytes(raw))
}
// verus-mirror:end grid_f64_at

// verus-mirror:start grid_f32_at
// prod: pub(super) fn f32_at(bytes: &[u8], offset: usize, little: bool) -> Option<f32> {
// verus-begin
fn f32_at(bytes: &[u8], offset: usize, little: bool) -> Option<f32>
    requires
        offset + 4 <= usize::MAX,
{
// verus-end
    let chunk = bytes.get(offset..offset + 4)?;
    let mut raw = [0u8; 4];
    raw.copy_from_slice(chunk);
    if !little {
        raw.reverse();
    }
    Some(f32::from_le_bytes(raw))
}
// verus-mirror:end grid_f32_at

// verus-mirror:start grid_i32_at
fn i32_at(bytes: &[u8], offset: usize, little: bool) -> Option<i32>
    requires offset + 4 <= usize::MAX, // verus
{
    let chunk = bytes.get(offset..offset + 4)?;
    let mut raw = [0u8; 4];
    raw.copy_from_slice(chunk);
    if !little {
        raw.reverse();
    }
    Some(i32::from_le_bytes(raw))
}
// verus-mirror:end grid_i32_at

} // verus!

fn main() {}
