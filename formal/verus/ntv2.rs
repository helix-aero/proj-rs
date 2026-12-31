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

uninterp spec fn in_radians(seconds: f32) -> f32;

uninterp spec fn opposite(value: f32) -> f32;

#[verifier::external_body]
fn negated(value: f32) -> (result: f32)
    ensures
        result == opposite(value),
{
    -value
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn trunc_positive(value: f64) -> Result<i32, ()> {
    unimplemented!()
}

#[derive(Clone, Copy)]
enum Order {
    Little,
    Big,
}

const RECORD: usize = 16;

const HEADER: usize = 11 * RECORD;

#[verifier::external_body]
const ARCSEC_TO_RAD: f64 = (std::f64::consts::PI / 180.0) / 3600.0;

uninterp spec fn single_of(bytes: Seq<u8>, order: Order) -> f32;

spec fn single_at(bytes: Seq<u8>, index: int, order: Order) -> f32 {
    single_of(bytes.subrange(4 * index, 4 * index + 4), order)
}

#[verifier::external_body]
fn single(bytes: [u8; 4], order: Order) -> (result: f32)
    ensures
        result == single_of(bytes@, order),
{
    unimplemented!()
}

#[verifier::external_body]
fn seconds_to_rad(seconds: f32) -> (result: f32)
    ensures
        result == in_radians(seconds),
{
    unimplemented!()
}

#[verifier::external_body]
fn latin8(bytes: &[u8]) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn read_u32(bytes: &[u8], order: Order) -> u32
    requires
        bytes@.len() >= 4,
{
    unimplemented!()
}

#[verifier::external_body]
fn read_f64(bytes: &[u8], order: Order) -> f64
    requires
        bytes@.len() >= 8,
{
    unimplemented!()
}

spec fn node(samples: Seq<f32>, data: Seq<u8>, order: Order, cols: int, row: int, col: int) -> bool {
    let place = 2 * (row * cols + col);
    let record = 4 * (row * cols + (cols - 1 - col));
    &&& samples[place] == in_radians(single_at(data, record, order))
    &&& samples[place + 1] == opposite(in_radians(single_at(data, record + 1, order)))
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

// verus-mirror:start is_ntv2
// prod: pub(super) fn is_ntv2(bytes: &[u8]) -> bool {
fn is_ntv2(bytes: &[u8]) -> bool { // verus
    bytes.len() >= 48 + 7 && bytes.starts_with(b"NUM_OREC") && &bytes[48..55] == b"GS_TYPE"
}
// verus-mirror:end is_ntv2

// verus-mirror:start ntv2_load
// prod: pub(super) fn load(bytes: &[u8]) -> Result<Vec<NtvGrid>, ()> {
fn load(bytes: &[u8]) -> Result<Vec<NtvGrid>, ()> { // verus
    if bytes.len() < HEADER || &bytes[56..63] != b"SECONDS" {
        return Err(());
    }
    let order = if bytes[8] == 11 {
        Order::Little
    } else {
        Order::Big
    };
    let count = read_u32(&bytes[40..44], order);
    if count == 0 || count > 10_000 {
        return Err(());
    }
    proof { bytes_fit_in_memory(bytes); } // verus
    let mut cursor = HEADER;
    let mut grids = Vec::new();
    for _ in 0..count
        invariant cursor <= bytes@.len() <= isize::MAX, // verus
    {
        if bytes.len() < cursor + HEADER {
            return Err(());
        }
        let header = &bytes[cursor..cursor + HEADER];
        cursor += HEADER;
        if &header[0..8] != b"SUB_NAME" {
            return Err(());
        }
        let grid_name = latin8(&header[8..16]);
        let parent_name = latin8(&header[24..32]);
        let south = read_f64(&header[72..80], order) * ARCSEC_TO_RAD;
        let north = read_f64(&header[88..96], order) * ARCSEC_TO_RAD;
        // prod: let east = -read_f64(&header[104..112], order) * ARCSEC_TO_RAD;
        let east = minus(read_f64(&header[104..112], order)) * ARCSEC_TO_RAD; // verus
        // prod: let west = -read_f64(&header[120..128], order) * ARCSEC_TO_RAD;
        let west = minus(read_f64(&header[120..128], order)) * ARCSEC_TO_RAD; // verus
        let res_y = read_f64(&header[136..144], order) * ARCSEC_TO_RAD;
        let res_x = read_f64(&header[152..160], order) * ARCSEC_TO_RAD;
        let extent = Extent::try_new(Domain::Geographic, west, south, east, north, res_x, res_y)?;
        let columns = trunc_positive(((east - west) * extent.inv_x + 0.5).abs() + 1.0)?;
        let rows = trunc_positive(((north - south) * extent.inv_y + 0.5).abs() + 1.0)?;
        if columns <= 0 || rows <= 0 {
            return Err(());
        }
        let gs_count = read_u32(&header[168..172], order);
        let columns_u = u32::try_from(columns).map_err(|_| ())?;
        let rows_u = u32::try_from(rows).map_err(|_| ())?;
        if columns_u == 0 || gs_count / columns_u != rows_u {
            return Err(());
        }
        let bytes_len = usize::try_from(gs_count)
            .map_err(|_| ())?
            .checked_mul(16)
            .ok_or(())?;
        let end = cursor.checked_add(bytes_len).ok_or(())?;
        if bytes.len() < end {
            return Err(());
        }
        let data = &bytes[cursor..end];
        cursor = end;
        let cols_us = usize::try_from(columns).map_err(|_| ())?;
        let rows_us = usize::try_from(rows).map_err(|_| ())?;
        // verus-begin
        let ghost cols = cols_us as int;
        let ghost all = rows_us as int;
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(gs_count as int, columns_u as int);
            assert(all * cols == cols * all) by (nonlinear_arith);
            assert(all * cols <= gs_count);
            assert(0 <= all * cols) by (nonlinear_arith) requires 0 <= all, 0 < cols;
        }
        // verus-end
        let mut samples = vec![0.0_f32; rows_us * cols_us * 2];
        for row in 0..rows_us
            // verus-begin
            invariant
                0 < cols == cols_us,
                all == rows_us,
                data@.len() == bytes_len == gs_count * 16,
                samples@.len() == all * cols * 2,
                all * cols <= gs_count,
                forall|r: int, c: int| 0 <= r < row && 0 <= c < cols ==> #[trigger] node(samples@, data@, order, cols, r, c),
            // verus-end
        {
            for col in 0..cols_us
                // verus-begin
                invariant
                    0 < cols == cols_us,
                    all == rows_us,
                    row < rows_us,
                    data@.len() == bytes_len == gs_count * 16,
                    samples@.len() == all * cols * 2,
                    all * cols <= gs_count,
                    forall|r: int, c: int| 0 <= r < row && 0 <= c < cols ==> #[trigger] node(samples@, data@, order, cols, r, c),
                    forall|c: int| cols - col <= c < cols ==> #[trigger] node(samples@, data@, order, cols, row as int, c),
                // verus-end
            {
                // verus-begin
                proof {
                    node_place(row as int, col as int, all, cols);
                    node_place(row as int, cols - 1 - col, all, cols);
                }
                let ghost before = samples@;
                // verus-end
                let record = (row * cols_us + col) * 4;
                let lat = read_f32_at(data, record, order)?;
                let lon = read_f32_at(data, record + 1, order)?;
                let dest_col = cols_us - 1 - col;
                let dest = (row * cols_us + dest_col) * 2;
                samples[dest] = seconds_to_rad(lat);
                // prod: samples[dest + 1] = -seconds_to_rad(lon);
                samples[dest + 1] = negated(seconds_to_rad(lon)); // verus
                // verus-begin
                proof {
                    assert forall|r: int, c: int| 0 <= r < row && 0 <= c < cols implies #[trigger] node(
                        samples@,
                        data@,
                        order,
                        cols,
                        r,
                        c,
                    ) by {
                        assert(node(before, data@, order, cols, r, c));
                        node_place(r, c, all, cols);
                        node_alone(r, c, row as int, dest_col as int, cols);
                    }
                    assert forall|c: int| cols - (col + 1) <= c < cols implies #[trigger] node(
                        samples@,
                        data@,
                        order,
                        cols,
                        row as int,
                        c,
                    ) by {
                        if c != dest_col {
                            assert(node(before, data@, order, cols, row as int, c));
                        }
                    }
                }
                // verus-end
            }
        }
        grids.push(NtvGrid {
            width: columns,
            height: rows,
            extent,
            samples,
            grid_name,
            parent_name,
        });
    }
    Ok(grids)
}
// verus-mirror:end ntv2_load

// verus-mirror:start ntv2_read_f32_at
// prod: fn read_f32_at(bytes: &[u8], index: usize, order: Order) -> Result<f32, ()> {
// verus-begin
fn read_f32_at(bytes: &[u8], index: usize, order: Order) -> (result: Result<f32, ()>)
    requires
        4 * index + 4 <= usize::MAX,
    ensures
        result matches Ok(value) ==> value == single_at(bytes@, index as int, order),
{
// verus-end
    let start = index.checked_mul(4).ok_or(())?;
    let end = start + 4;
    if end > bytes.len() {
        return Err(());
    }
    let mut buf = [0_u8; 4];
    buf.copy_from_slice(&bytes[start..end]);
    assert(buf@ =~= bytes@.subrange(4 * index as int, 4 * index as int + 4)); // verus
    // prod: Ok(match order {
    // prod: Order::Little => f32::from_le_bytes(buf),
    // prod: Order::Big => f32::from_be_bytes(buf),
    // prod: })
    Ok(single(buf, order)) // verus
}
// verus-mirror:end ntv2_read_f32_at

} // verus!

fn main() {}
