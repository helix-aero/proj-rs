use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::abs ](value: f64) -> f64
;

#[verifier::external_body]
proof fn bytes_fit_in_memory(bytes: &[u8])
    ensures
        bytes@.len() <= isize::MAX,
{
}

enum Domain {
    Geographic,
}

struct Extent {
    inv_x: f64,
    inv_y: f64,
}

impl Extent {
    #[verifier::external_body]
    fn try_new(domain: Domain, west: f64, south: f64, east: f64, north: f64, res_x: f64, res_y: f64) -> Result<Self, ()> {
        unimplemented!()
    }
}

struct NtvGrid {
    width: i32,
    height: i32,
    extent: Extent,
    samples: Vec<f32>,
    grid_name: String,
    parent_name: String,
}

uninterp spec fn double_of(bytes: Seq<u8>) -> f64;

uninterp spec fn north(seconds: f64) -> f32;

uninterp spec fn east(seconds: f64) -> f32;

#[verifier::external_body]
fn arcsec(seconds: f64) -> (result: f32)
    ensures
        result == north(seconds),
{
    unimplemented!()
}

#[verifier::external_body]
fn arcsec_west(seconds: f64) -> (result: f32)
    ensures
        result == east(seconds),
{
    unimplemented!()
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn trunc_positive(value: f64) -> Result<i32, ()> {
    unimplemented!()
}

const HEADER: usize = 192;

const RECORD: usize = 16;

#[verifier::external_body]
const DEG_TO_RAD: f64 = std::f64::consts::PI / 180.0;

#[verifier::external_body]
fn read_i32(bytes: &[u8]) -> i32
    requires
        bytes@.len() >= 4,
{
    unimplemented!()
}

#[verifier::external_body]
fn read_f64(bytes: &[u8]) -> (result: f64)
    requires
        bytes@.len() >= 8,
    ensures
        bytes@.len() == 8 ==> result == double_of(bytes@),
{
    unimplemented!()
}

spec fn node(samples: Seq<f32>, data: Seq<u8>, cols: int, row: int, col: int) -> bool {
    let place = 2 * (row * cols + col);
    let record = 16 * (row * cols + (cols - 1 - col));
    &&& samples[place] == north(double_of(data.subrange(record, record + 8)))
    &&& samples[place + 1] == east(double_of(data.subrange(record + 8, record + 16)))
}

proof fn node_place(row: int, col: int, rows: int, cols: int)
    requires
        0 <= row < rows,
        0 <= col < cols,
    ensures
        0 <= row * cols,
        row * cols + col < rows * cols,
{
    assert(0 <= row * cols) by (nonlinear_arith) requires 0 <= row, 0 < cols;
    assert(row * cols + cols <= rows * cols) by (nonlinear_arith) requires row < rows, 0 < cols;
}

proof fn node_alone(row: int, col: int, other_row: int, other_col: int, cols: int)
    requires
        0 <= col < cols,
        0 <= other_col < cols,
        row != other_row || col != other_col,
    ensures
        row * cols + col != other_row * cols + other_col,
{
    if row < other_row {
        assert(row * cols + cols <= other_row * cols) by (nonlinear_arith) requires row < other_row, 0 < cols;
    } else if other_row < row {
        assert(other_row * cols + cols <= row * cols) by (nonlinear_arith) requires other_row < row, 0 < cols;
    }
}

// verus-mirror:start is_ntv1
// prod: pub(super) fn is_ntv1(bytes: &[u8]) -> bool {
fn is_ntv1(bytes: &[u8]) -> bool { // verus
    bytes.len() >= 160
        && bytes.starts_with(b"HEADER")
        && &bytes[96..102] == b"W GRID"
        && &bytes[144..160] == b"TO      NAD83   "
}
// verus-mirror:end is_ntv1

// verus-mirror:start ntv1_load
// prod: pub(super) fn load(bytes: &[u8]) -> Result<NtvGrid, ()> {
fn load(bytes: &[u8]) -> Result<NtvGrid, ()> { // verus
    if bytes.len() < HEADER || read_i32(&bytes[8..12]) != 12 {
        return Err(());
    }
    let south = read_f64(&bytes[24..32]) * DEG_TO_RAD;
    let north = read_f64(&bytes[40..48]) * DEG_TO_RAD;
    // prod: let east = -read_f64(&bytes[56..64]) * DEG_TO_RAD;
    let east = minus(read_f64(&bytes[56..64])) * DEG_TO_RAD; // verus
    // prod: let west = -read_f64(&bytes[72..80]) * DEG_TO_RAD;
    let west = minus(read_f64(&bytes[72..80])) * DEG_TO_RAD; // verus
    let res_y = read_f64(&bytes[88..96]) * DEG_TO_RAD;
    let res_x = read_f64(&bytes[104..112]) * DEG_TO_RAD;
    let extent = Extent::try_new(Domain::Geographic, west, south, east, north, res_x, res_y)?;
    let columns = trunc_positive(((east - west) * extent.inv_x + 0.5).abs() + 1.0)?;
    let rows = trunc_positive(((north - south) * extent.inv_y + 0.5).abs() + 1.0)?;
    // verus-begin
    assert(-0x4000_0000_0000_0000 <= columns * rows <= 0x4000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000 <= columns <= 0x7FFF_FFFF, -0x8000_0000 <= rows <= 0x7FFF_FFFF;
    // verus-end
    if i64::from(columns) * i64::from(rows) > i64::from(i32::MAX) {
        return Err(());
    }
    let cols = usize::try_from(columns).map_err(|_| ())?;
    let rows_us = usize::try_from(rows).map_err(|_| ())?;
    let records = cols.checked_mul(rows_us).ok_or(())?;
    let data_len = records.checked_mul(RECORD).ok_or(())?;
    let end = HEADER.checked_add(data_len).ok_or(())?;
    if bytes.len() < end {
        return Err(());
    }
    let data = &bytes[HEADER..end];
    // verus-begin
    let ghost width = cols as int;
    let ghost all = rows_us as int;
    assert(all * width == width * all) by (nonlinear_arith);
    // verus-end
    let mut samples = vec![0.0_f32; records * 2];
    for row in 0..rows_us
        // verus-begin
        invariant
            width == cols,
            all == rows_us,
            data@.len() == data_len == all * width * 16,
            samples@.len() == all * width * 2,
            forall|r: int, c: int| 0 <= r < row && 0 <= c < width ==> #[trigger] node(samples@, data@, width, r, c),
        // verus-end
    {
        for col in 0..cols
            // verus-begin
            invariant
                width == cols,
                all == rows_us,
                row < rows_us,
                data@.len() == data_len == all * width * 16,
                samples@.len() == all * width * 2,
                forall|r: int, c: int| 0 <= r < row && 0 <= c < width ==> #[trigger] node(samples@, data@, width, r, c),
                forall|c: int| 0 <= c < col ==> #[trigger] node(samples@, data@, width, row as int, c),
            // verus-end
        {
            // verus-begin
            proof {
                node_place(row as int, col as int, all, width);
                node_place(row as int, width - 1 - col, all, width);
            }
            let ghost before = samples@;
            // verus-end
            // NTv1 is organized from east to west (`NTv1Grid::valueAt`).
            let record = (row * cols + (cols - 1 - col)) * RECORD;
            let lat = read_f64(&data[record..record + 8]);
            let lon = read_f64(&data[record + 8..record + 16]);
            let dest = (row * cols + col) * 2;
            // prod: samples[dest] = f32_from_f64(lat * ARCSEC_TO_RAD);
            samples[dest] = arcsec(lat); // verus
            // West longitude positive: the compensated convention of `valueAt`.
            // prod: samples[dest + 1] = f32_from_f64(-lon * ARCSEC_TO_RAD);
            samples[dest + 1] = arcsec_west(lon); // verus
            // verus-begin
            proof {
                assert forall|r: int, c: int| 0 <= r < row && 0 <= c < width implies #[trigger] node(
                    samples@,
                    data@,
                    width,
                    r,
                    c,
                ) by {
                    assert(node(before, data@, width, r, c));
                    node_place(r, c, all, width);
                    node_alone(r, c, row as int, col as int, width);
                }
                assert forall|c: int| 0 <= c < col + 1 implies #[trigger] node(
                    samples@,
                    data@,
                    width,
                    row as int,
                    c,
                ) by {
                    if c != col {
                        assert(node(before, data@, width, row as int, c));
                    }
                }
            }
            // verus-end
        }
    }
    Ok(NtvGrid {
        width: columns,
        height: rows,
        extent,
        samples,
        grid_name: String::new(),
        parent_name: String::new(),
    })
}
// verus-mirror:end ntv1_load

} // verus!

fn main() {}
