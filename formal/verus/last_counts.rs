use vstd::prelude::*;

macro_rules! format {
    ($($part:tt)*) => {
        message()
    };
}


verus! {

global size_of usize == 8;

#[verifier::external_body]
fn message() -> String {
    unimplemented!()
}

mod gie {
use super::*;

pub struct Counts {
    pub passed: u64,
    pub failed: u64,
    pub skipped: u64,
}

impl Counts {
    pub open spec fn total(&self) -> int {
        self.passed + self.failed + self.skipped
    }
}

pub enum Readiness {
    Ready,
    Rejected,
    RejectedNoInverse,
    Unsupported,
}

#[derive(Clone, Copy)]
pub struct Xyzt {
    x: f64,
    y: f64,
    z: f64,
    t: f64,
}

pub struct OpState {
    skip_rest: bool,
    readiness: Readiness,
    inverse: bool,
    accepted: Xyzt,
    tolerance: f64,
}

pub struct Operation;

#[verifier::external_body]
fn after_failure(args: &str) -> Option<&str> {
    args.strip_prefix("failure")
}

#[verifier::external_body]
fn fails_as_wanted(errno: &str, state: &OpState) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn operation_of(state: &OpState) -> Result<&Operation, ()> {
    unimplemented!()
}

#[verifier::external_body]
fn parse_gie_coord(args: &str) -> Option<(Xyzt, usize)> {
    unimplemented!()
}

#[verifier::external_body]
fn deg_to_rad(point: Xyzt) -> Xyzt {
    unimplemented!()
}

#[verifier::external_body]
fn deviation(state: &OpState, operation: &Operation, got: Xyzt, expected: Xyzt, inverse: bool) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn distance_of(operation: &Operation, inverse: bool, original: Xyzt, now: Xyzt) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn step(operation: &Operation, inverse: bool, point: Xyzt) -> Result<Xyzt, ()> {
    unimplemented!()
}

#[verifier::external_body]
fn trips_of(args: &str) -> usize {
    unimplemented!()
}

#[verifier::external_body]
fn tolerance_of(args: &str, other: f64) -> f64 {
    unimplemented!()
}

impl Operation {
    #[verifier::external_body]
    fn angular_input(&self, inverse: bool) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn forward(&self, point: Xyzt) -> Result<Xyzt, ()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn inverse(&self, point: Xyzt) -> Result<Xyzt, ()> {
        unimplemented!()
    }
}

// verus-mirror:start gie_score_expect
// prod: fn score_expect(args: &str, state: &OpState, counts: &mut Counts, notes: &mut Vec<String>) {
// verus-begin
fn score_expect(args: &str, state: &OpState, counts: &mut Counts, notes: &mut Vec<String>)
    requires
        old(counts).total() < u64::MAX,
    ensures
        final(counts).total() == old(counts).total() + 1,
{
// verus-end
    if state.skip_rest || matches!(state.readiness, Readiness::Unsupported) {
        counts.skipped += 1;
        return;
    }
    // prod: if let Some(errno) = args.strip_prefix("failure") {
    if let Some(errno) = after_failure(args) { // verus
        // prod: let wanted = errno.split_whitespace().nth(1);
        // prod: let got = match state.readiness {
        // prod: Readiness::Rejected => Some("invalid_op"),
        // prod: Readiness::RejectedNoInverse => Some("no_inverse_op"),
        // prod: Readiness::Ready => transform(state).err().map(errno_name),
        // prod: Readiness::Unsupported => None,
        // prod: };
        // prod: if got.is_some_and(|name| {
        // prod: wanted.is_none_or(|item| name.starts_with(item) || item.starts_with(name))
        // prod: }) {
        if fails_as_wanted(errno, state) { // verus
            counts.passed += 1;
        } else {
            counts.failed += 1;
            notes.push(format!(
                "failure errno [{:?}] wanted {wanted:?} got {got:?}",
                state.definition
            ));
        }
        return;
    }
    if !matches!(state.readiness, Readiness::Ready) {
        counts.failed += 1;
        notes.push(format!("rejected [{}] expected {args}", state.definition));
        return;
    }
    let Ok(operation) = operation_of(state) else {
        counts.failed += 1;
        notes.push(format!(
            "transform failed [{}] expected {args}",
            state.definition
        ));
        return;
    };
    let Some((expected, dims)) = parse_gie_coord(args) else {
        counts.failed += 1;
        notes.push(format!("could not parse expect {args}"));
        return;
    };
    let inverse = state.inverse;
    let input = if operation.angular_input(inverse) {
        deg_to_rad(state.accepted)
    } else {
        state.accepted
    };
    let transformed = if inverse {
        operation.inverse(input)
    } else {
        operation.forward(input)
    };
    let Ok(mut got) = transformed else {
        counts.failed += 1;
        notes.push(format!(
            "transform failed [{}] expected {args}",
            state.definition
        ));
        return;
    };
    if dims < 4 {
        got.t = 0.0;
    }
    if dims < 3 {
        got.z = 0.0;
    }
    let distance = deviation(state, operation, got, expected, inverse);
    if distance <= state.tolerance {
        counts.passed += 1;
    } else {
        counts.failed += 1;
        notes.push(format!(
            "deviation {distance} m > {} m [{}] expected {args} got {:.6} {:.6}",
            state.tolerance, state.definition, got.x, got.y
        ));
    }
}
// verus-mirror:end gie_score_expect

// verus-mirror:start gie_score_roundtrip
// prod: fn score_roundtrip(args: &str, state: &OpState, counts: &mut Counts, notes: &mut Vec<String>) {
// verus-begin
fn score_roundtrip(args: &str, state: &OpState, counts: &mut Counts, notes: &mut Vec<String>)
    requires
        old(counts).total() < u64::MAX,
    ensures
        final(counts).total() == old(counts).total() + 1,
{
// verus-end
    if state.skip_rest || !matches!(state.readiness, Readiness::Ready) {
        counts.skipped += 1;
        return;
    }
    let Ok(operation) = operation_of(state) else {
        counts.skipped += 1;
        return;
    };
    // prod: let mut parts = args.split_whitespace();
    // prod: let trips = parts
    // prod: .next()
    // prod: .and_then(|text| text.parse::<usize>().ok())
    // prod: .unwrap_or(100);
    // prod: let tolerance = parts
    // prod: .next()
    // prod: .and_then(scaled_tolerance)
    // prod: .unwrap_or(state.tolerance);
    let trips = trips_of(args); let tolerance = tolerance_of(args, state.tolerance); // verus
    let inverse = state.inverse;
    let mut coord = if operation.angular_input(inverse) {
        deg_to_rad(state.accepted)
    } else {
        state.accepted
    };
    let original = coord;
    let first = step(operation, inverse, coord);
    let Ok(mut coord_now) = first else {
        counts.failed += 1;
        // prod: notes.push("roundtrip failed on the first half-step".to_owned());
        notes.push(message()); // verus
        return;
    };
    coord = coord_now;
    for _ in 0..trips.saturating_sub(1)
        // verus-begin
        invariant
            counts.total() == old(counts).total() < u64::MAX,
        // verus-end
    {
        let back = match step(operation, !inverse, coord) {
            Ok(value) => value,
            Err(_) => {
                counts.failed += 1;
                return;
            }
        };
        match step(operation, inverse, back) {
            Ok(value) => coord = value,
            Err(_) => {
                counts.failed += 1;
                return;
            }
        }
    }
    coord_now = match step(operation, !inverse, coord) {
        Ok(value) => value,
        Err(_) => {
            counts.failed += 1;
            return;
        }
    };
    // prod: let distance = if original.x.is_nan()
    // prod: && coord_now.x.is_nan()
    // prod: && coord_now.y.is_nan()
    // prod: && coord_now.z.is_nan()
    // prod: {
    // prod: 0.0
    // prod: } else if operation.angular_input(inverse) {
    // prod: let (a, es) = operation.distance_ellipsoid();
    // prod: lpz_dist(a, es, original, coord_now)
    // prod: } else {
    // prod: xyz_dist(original, coord_now)
    // prod: };
    let distance = distance_of(operation, inverse, original, coord_now); // verus
    if distance <= tolerance {
        counts.passed += 1;
    } else {
        counts.failed += 1;
        notes.push(format!("roundtrip deviation {distance} m > {tolerance} m"));
    }
}
// verus-mirror:end gie_score_roundtrip
}

mod serve {
use super::*;

#[verifier::external_body]
fn rows_of_step(step: f64) -> (h: usize)
    ensures
        90 <= h <= 1800,
{
    (180.0 / step).round() as usize
}

#[verifier::external_body]
fn undulation_at(x: usize, y: usize) -> f32 {
    unimplemented!()
}

fn geoid_grid(step: f64) -> Vec<f32> {
    // verus-mirror:start serve_geoid_size
    // prod: let h = (180.0 / step).round() as usize;
    let h = rows_of_step(step); // verus
    let (w, rows) = (2 * h, h + 1);
    // verus-mirror:end serve_geoid_size
    proof { assert(rows * w <= 1801 * 3600) by (nonlinear_arith) requires 0 <= rows <= 1801, 0 <= w <= 3600; }
    let mut values: Vec<f32> = Vec::new();
    // verus-mirror:start serve_geoid_values
    // prod: let values: Vec<f32> = (0..rows * w)
    // prod: .map(|i| {
    // verus-begin
    for i in 0..rows * w
        invariant
            w >= 180,
    {
    // verus-end
            // prod: let lon = (-180.0 + step * num_f64(i % w)).to_radians();
            // prod: let lat = (-90.0 + step * num_f64(i / w)).to_radians();
            let (x, y) = (i % w, i / w); // verus
            // prod: op.convert_xyz(lon, lat, 0.0)
            // prod: .map_or(f32::NAN, |(_, _, z)| undulation(z))
            values.push(undulation_at(x, y)); // verus
    // prod: })
    // prod: .collect();
    } // verus
    // verus-mirror:end serve_geoid_values
    values
}

pub struct Point {
    x: f64,
}

#[verifier::external_body]
fn converted(point: &Point) -> Result<Point, String> {
    unimplemented!()
}

#[verifier::external_body]
fn no_point() -> Point {
    unimplemented!()
}

#[verifier::external_body]
fn lines_of(valid: &Vec<bool>) -> (lines: Vec<usize>)
    ensures
        forall|i: int| 0 <= i < lines@.len() ==> #[trigger] lines@[i] < valid@.len(),
{
    valid.iter().enumerate().filter(|(_, ok)| **ok).map(|(i, _)| i).collect()
}

fn convert_each(points: &mut Vec<Point>, valid: &Vec<bool>, mut errors: Vec<String>) -> Vec<String> {
        // verus-mirror:start serve_batch_lines
        // prod: let lines = valid
        // prod: .iter()
        // prod: .enumerate()
        // prod: .filter(|(_, ok)| **ok)
        // prod: .map(|(i, _)| i);
        let lines = lines_of(valid); // verus
        // prod: for (pt, line) in points.iter_mut().zip(lines) {
        // verus-begin
        let pairs = if points.len() < lines.len() { points.len() } else { lines.len() };
        for at in 0..pairs
            invariant
                pairs <= points@.len(),
                pairs <= lines@.len(),
                forall|i: int| 0 <= i < lines@.len() ==> #[trigger] lines@[i] < valid@.len(),
        {
            let line = lines[at];
            assert(line < valid@.len());
            let length = valid.len();
        // verus-end
            // prod: match t.forward(*pt) {
            // prod: Ok(q) => *pt = q,
            match converted(&points[at]) { // verus
                Ok(q) => points.set(at, q), // verus
                Err(e) => {
                    // prod: *pt = Point::xyz(f64::NAN, f64::NAN, f64::NAN);
                    points.set(at, no_point()); // verus
                    if errors.len() < 50 {
                        errors.push(format!(
                            "{{\"line\":{},\"error\":{}}}",
                            // prod: line + 1,
                            js(&e.to_string())
                        ));
                        let told = line + 1; // verus
                    }
                }
            }
        }
        // verus-mirror:end serve_batch_lines
    errors
}

pub struct Built {
    downloads: u64,
}

#[verifier::external_body]
fn built_again(downloads: u64) -> (built: Built)
    ensures
        built.downloads == downloads,
{
    unimplemented!()
}

fn grids_changed(built: &mut Built)
    requires
        old(built).downloads < u64::MAX,
    ensures
        final(built).downloads == old(built).downloads + 1,
{
        // verus-mirror:start serve_grids_changed
        let downloads = built.downloads + 1;
        *built = Built {
            downloads,
            // prod: ..Built::new(&self.offline)
        };
        // verus-mirror:end serve_grids_changed
}
}

mod grammar {
use super::*;

const YYEMPTY: i32 = -2;

const YYTERROR: i32 = 1;

const YYERROR_VERBOSE_ARGS_MAXIMUM: usize = 5;

pub struct Tables {
    pub yypact: &'static [i16],
    pub yycheck: &'static [i16],
    pub yypact_ninf: i32,
    pub yylast: i32,
    pub yyntokens: i32,
}

#[verifier::external_body]
fn cell(table: &[i16], index: i32) -> (value: i32)
    ensures
        -32768 <= value <= 32767,
{
    unimplemented!()
}

fn least(left: i32, right: i32) -> (least: i32)
    ensures
        least == (if left <= right { left } else { right }),
{
    if left <= right { left } else { right }
}

impl Tables {
    spec fn small(&self) -> bool {
        &&& 0 <= self.yyntokens <= 32767
        &&& 0 <= self.yylast <= 32767
    }

    #[verifier::external_body]
    fn name(&self, symbol: i32) -> String {
        unimplemented!()
    }

    fn syntax_arguments(&self, state: i32, yytoken: i32) -> Vec<String>
        requires
            self.small(),
    {
        // verus-mirror:start wkt_syntax_arguments
        let mut args: Vec<String> = Vec::new();
        if yytoken != YYEMPTY {
            let yyn = cell(self.yypact, state);
            args.push(self.name(yytoken));
            if yyn != self.yypact_ninf {
                let yyxbegin = if yyn < 0 { -yyn } else { 0 };
                // prod: let yyxend = (self.yylast - yyn + 1).min(self.yyntokens);
                let yyxend = least(self.yylast - yyn + 1, self.yyntokens); // verus
                for yyx in yyxbegin..yyxend
                    // verus-begin
                    invariant
                        0 <= yyxbegin,
                        yyxend <= 32767,
                        -32768 <= yyn <= 32767,
                    // verus-end
                {
                    if cell(self.yycheck, yyx + yyn) == yyx && yyx != YYTERROR {
                        if args.len() == YYERROR_VERBOSE_ARGS_MAXIMUM {
                            args.truncate(1);
                            break;
                        }
                        args.push(self.name(yyx));
                    }
                }
            }
        }
        // verus-mirror:end wkt_syntax_arguments
        args
    }
}
}

mod cache {
use super::*;

const ROW_BUDGET: usize = 512 << 10;

pub struct State {
    pub row_bytes: usize,
}

#[verifier::external_body]
fn is_known(state: &State, sql: &str) -> bool {
    unimplemented!()
}

fn charge(state: &mut State, sql: &str, rows: usize, params: usize, sql_len: usize, moved: bool)
    requires
        rows + params <= isize::MAX,
        sql_len <= isize::MAX - ROW_BUDGET,
        old(state).row_bytes <= isize::MAX,
    ensures
        final(state).row_bytes <= isize::MAX,
{
        // verus-mirror:start search_cache_charge
        // prod: let size = size_of_rows(rows) + params.iter().map(String::len).sum::<usize>();
        let size = rows + params; // verus
        // prod: let mut state = self.state();
        // prod: if self.generation.load(Ordering::Acquire) != generation
        if moved // verus
            || state.row_bytes + size > ROW_BUDGET
        {
            return;
        }
        state.row_bytes += size;
        // prod: let by_params = match state.rows.get_mut(sql) {
        // prod: Some(by_params) => by_params,
        // prod: None => {
        if !is_known(state, sql) { // verus
                // prod: state.row_bytes += sql.len();
                state.row_bytes += sql_len; // verus
                // prod: state.rows.entry(sql.into()).or_default()
            }
        // prod: };
        // verus-mirror:end search_cache_charge
}

pub enum Cell {
    Text(Vec<u8>),
    Other,
}

spec fn cell_bytes(cell: Cell, header: int) -> int {
    header + match cell {
        Cell::Text(text) => text@.len() as int,
        Cell::Other => 0,
    }
}

spec fn row_bytes(row: Seq<Cell>, header: int) -> int
    decreases row.len(),
{
    if row.len() == 0 {
        0
    } else {
        row_bytes(row.drop_last(), header) + cell_bytes(row.last(), header)
    }
}

spec fn rows_bytes(rows: Seq<Vec<Cell>>, list: int, header: int) -> int
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        rows_bytes(rows.drop_last(), list, header) + list + row_bytes(rows.last()@, header)
    }
}

proof fn a_part_is_no_larger(row: Seq<Cell>, header: int, count: int)
    requires
        0 <= count <= row.len(),
        header >= 0,
    ensures
        0 <= row_bytes(row.take(count), header) <= row_bytes(row, header),
    decreases row.len(),
{
    if count < row.len() {
        a_part_is_no_larger(row.drop_last(), header, count);
        assert(row.drop_last().take(count) =~= row.take(count));
    } else {
        assert(row.take(count) =~= row);
        if row.len() > 0 {
            a_part_is_no_larger(row.drop_last(), header, count - 1);
        }
    }
}

proof fn a_part_of_the_rows(rows: Seq<Vec<Cell>>, list: int, header: int, count: int)
    requires
        0 <= count <= rows.len(),
        header >= 0,
        list >= 0,
    ensures
        0 <= rows_bytes(rows.take(count), list, header) <= rows_bytes(rows, list, header),
    decreases rows.len(),
{
    if rows.len() > 0 {
        a_part_is_no_larger(rows.last()@, header, 0);
    }
    if count < rows.len() {
        a_part_of_the_rows(rows.drop_last(), list, header, count);
        assert(rows.drop_last().take(count) =~= rows.take(count));
    } else {
        assert(rows.take(count) =~= rows);
        if rows.len() > 0 {
            a_part_of_the_rows(rows.drop_last(), list, header, count - 1);
        }
    }
}

// verus-mirror:start search_cache_size_of_rows
// prod: fn size_of_rows(rows: &[Vec<Cell>]) -> usize {
// verus-begin
fn size_of_rows(rows: &[Vec<Cell>], list: usize, header: usize) -> (size: usize)
    requires
        rows_bytes(rows@, list as int, header as int) <= usize::MAX,
    ensures
        size == rows_bytes(rows@, list as int, header as int),
{
    let mut size: usize = 0;
// verus-end
    // prod: rows.iter()
    // prod: .map(|row| {
    // verus-begin
    for at in 0..rows.len()
        invariant
            rows_bytes(rows@, list as int, header as int) <= usize::MAX,
            size == rows_bytes(rows@.take(at as int), list as int, header as int),
    {
        let row = &rows[at];
        proof {
            a_part_of_the_rows(rows@, list as int, header as int, at + 1);
            assert(rows@.take(at + 1).drop_last() =~= rows@.take(at as int));
            a_part_is_no_larger(row@, header as int, 0);
        }
        let mut cells: usize = 0;
    // verus-end
            // prod: std::mem::size_of::<Vec<Cell>>()
            // prod: + row
            // prod: .iter()
            // prod: .map(|cell| {
            // verus-begin
            for place in 0..row.len()
                invariant
                    size + list + row_bytes(row@, header as int) <= usize::MAX,
                    cells == row_bytes(row@.take(place as int), header as int),
            {
                let cell = &row[place];
                proof {
                    a_part_is_no_larger(row@, header as int, place + 1);
                    assert(row@.take(place + 1).drop_last() =~= row@.take(place as int));
                }
            // verus-end
                        // prod: std::mem::size_of::<Cell>()
                        cells = cells + (header // verus
                            + match cell {
                                Cell::Text(text) => text.len(),
                                _ => 0,
                            }
                    ); // verus
                    // prod: })
            } // verus
                    // prod: .sum::<usize>()
        proof { assert(row@.take(row@.len() as int) =~= row@); } // verus
        size = size + (list + cells); // verus
        // prod: })
        // prod: .sum()
    } // verus
    proof { assert(rows@.take(rows@.len() as int) =~= rows@); } // verus
    size // verus
}
// verus-mirror:end search_cache_size_of_rows
}

mod rows {
use super::*;

#[verifier::external_body]
fn code_at(row: &u32, column: usize) -> Result<Option<i64>, ()>
    requires
        column < 29,
{
    unimplemented!()
}

#[verifier::external_body]
fn number_at(row: &u32, column: usize) -> Result<Option<f64>, ()>
    requires
        column < 29,
{
    unimplemented!()
}

#[verifier::external_body]
fn text_at(row: &u32, column: usize) -> Result<Option<String>, ()>
    requires
        column < 29,
{
    unimplemented!()
}

fn slots_of(row: &u32) -> Result<Vec<(i64, f64, Option<String>, Option<String>)>, ()> {
            // verus-mirror:start crs_conversion_slots
            let mut slots = Vec::new();
            for slot in 0..7 {
                // prod: let base = 1 + slot * 4;
                let slot: usize = slot; let base: usize = 1 + slot * 4; // verus
                // prod: let Some(param_code) = column_i64_opt(row, base)? else {
                let Some(param_code) = code_at(row, base)? else { // verus
                    continue;
                };
                // prod: let Some(value) = column_f64_opt(row, base + 1)? else {
                let Some(value) = number_at(row, base + 1)? else { // verus
                    continue;
                };
                slots.push((
                    param_code,
                    value,
                    // prod: column_text_opt(row, base + 2)?,
                    // prod: column_text_opt(row, base + 3)?,
                    text_at(row, base + 2)?, // verus
                    text_at(row, base + 3)?, // verus
                ));
            }
            // verus-mirror:end crs_conversion_slots
    Ok(slots)
}
}

} // verus!

fn main() {}
