use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification[ <f64>::is_nan ](value: f64) -> bool
;

const COLUMNS: usize = 48;

const ROWS: usize = 24;

const CELLS: usize = 1152;

#[derive(Clone, Copy)]
struct Bounds {
    min_x: f64,
}

#[derive(Clone, Copy)]
struct DegreeOrder {
    lon_lat: bool,
    lat_lon: bool,
}

#[derive(Clone, Copy)]
struct Scales {
    min_x: f64,
    min_y: f64,
    x_scale: f64,
    y_scale: f64,
}

#[derive(Clone, Copy)]
struct Cells {
    first: usize,
    last: usize,
}

uninterp spec fn empty(bounds: Bounds) -> bool;

uninterp spec fn columns_of(bounds: Bounds, scales: Scales) -> Cells;

uninterp spec fn rows_of(bounds: Bounds, scales: Scales) -> Cells;

#[verifier::external_body]
fn is_empty(bounds: &Bounds) -> (result: bool)
    ensures
        result == empty(*bounds),
{
    unimplemented!()
}

#[verifier::external_body]
fn span_of(bounds: &Bounds, scales: Scales) -> (spans: (Cells, Cells))
    ensures
        spans.0 == columns_of(*bounds, scales),
        spans.1 == rows_of(*bounds, scales),
        spans.0.last < COLUMNS,
        spans.1.last < ROWS,
{
    unimplemented!()
}

#[verifier::external_body]
fn cell(value: f64, origin: f64, scale: f64, count: usize) -> (place: usize)
    ensures
        place < count,
{
    unimplemented!()
}

#[verifier::external_body]
fn turned(value: f64) -> bool {
    unimplemented!()
}

spec fn covers(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, k: int, c: int) -> bool {
    let bounds = boxes[k].0;
    &&& !empty(bounds)
    &&& rows_of(bounds, scales).first <= c / 48 <= rows_of(bounds, scales).last
    &&& columns_of(bounds, scales).first <= c % 48 <= columns_of(bounds, scales).last
}

spec fn marked(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, k: int, row: int, column: int, c: int) -> int {
    if covers(boxes, scales, k, c) && (c / 48 < row || c / 48 == row && c % 48 < column) { 1 } else { 0 }
}

spec fn count(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, n: int, c: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { count(boxes, scales, n - 1, c) + if covers(boxes, scales, n - 1, c) { 1int } else { 0 } }
}

spec fn below(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, n: int, c: int) -> int
    decreases c,
{
    if c <= 0 { 0 } else { below(boxes, scales, n, c - 1) + count(boxes, scales, n, c - 1) }
}

proof fn count_is_bounded(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, n: int, c: int)
    requires
        0 <= n,
    ensures
        0 <= count(boxes, scales, n, c) <= n,
    decreases n,
{
    if n > 0 {
        count_is_bounded(boxes, scales, n - 1, c);
    }
}

proof fn count_grows(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, k: int, n: int, c: int)
    requires
        0 <= k < n,
        covers(boxes, scales, k, c),
    ensures
        count(boxes, scales, k, c) + 1 <= count(boxes, scales, n, c),
    decreases n,
{
    if k < n - 1 {
        count_grows(boxes, scales, k, n - 1, c);
    }
}

proof fn below_is_bounded(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, n: int, c: int)
    requires
        0 <= n,
        0 <= c,
    ensures
        0 <= below(boxes, scales, n, c) <= n * c,
    decreases c,
{
    if c > 0 {
        below_is_bounded(boxes, scales, n, c - 1);
        count_is_bounded(boxes, scales, n, c - 1);
        assert(n * c == n * (c - 1) + n) by (nonlinear_arith);
    }
}

proof fn below_grows(boxes: Seq<(Bounds, DegreeOrder)>, scales: Scales, n: int, c: int, d: int)
    requires
        0 <= n,
        0 <= c <= d,
    ensures
        below(boxes, scales, n, c) <= below(boxes, scales, n, d),
    decreases d - c,
{
    if c < d {
        below_grows(boxes, scales, n, c, d - 1);
        count_is_bounded(boxes, scales, n, d - 1);
    }
}

struct BoxIndex {
    min_x: f64,
    min_y: f64,
    x_scale: f64,
    y_scale: f64,
    offsets: Vec<usize>,
    entries: Vec<usize>,
    any_lon_lat: bool,
    any_lat_lon: bool,
}

spec fn listed(offsets: Seq<usize>, entries: Seq<usize>) -> bool {
    &&& offsets.len() == CELLS + 1
    &&& forall|c: int, d: int| 0 <= c <= d <= CELLS ==> #[trigger] offsets[c] <= #[trigger] offsets[d]
    &&& offsets[CELLS as int] <= entries.len()
}

fn lists(boxes: &[(Bounds, DegreeOrder)], scales: Scales) -> (lists: (Vec<usize>, Vec<usize>))
    requires
        boxes@.len() <= 0x100_0000_0000,
    ensures
        listed(lists.0@, lists.1@),
        forall|c: int| 0 <= c <= CELLS ==> #[trigger] lists.0@[c] == below(boxes@, scales, boxes@.len() as int, c),
        lists.1@.len() == lists.0@[CELLS as int],
        forall|e: int| 0 <= e < lists.1@.len() ==> (#[trigger] lists.1@[e]) < boxes@.len(),
{
    let ghost n = boxes@.len() as int;
    // verus-mirror:start box_index_lists
    let mut offsets = vec![0_usize; COLUMNS * ROWS + 1];
    // prod: for (bounds, _) in boxes.iter().filter(|(bounds, _)| !is_empty(bounds)) {
    // prod: let (columns, rows) = span(bounds);
    // prod: for row in rows {
    // prod: for column in columns.clone() {
    // verus-begin
    let mut k = 0;
    while k < boxes.len()
        invariant
            k <= boxes@.len() == n <= 0x100_0000_0000,
            offsets@.len() == CELLS + 1,
            offsets@[0] == 0,
            forall|c: int| 0 <= c < CELLS ==> #[trigger] offsets@[c + 1] == count(boxes@, scales, k as int, c),
        decreases boxes@.len() - k,
    {
        let bounds = &boxes[k].0;
        if is_empty(bounds) {
            k += 1;
            continue;
        }
        let (columns, rows) = span_of(bounds, scales);
        for row in rows.first..rows.last + 1
            invariant
                k < boxes@.len() == n <= 0x100_0000_0000,
                *bounds == boxes@[k as int].0,
                !empty(*bounds),
                columns == columns_of(*bounds, scales),
                rows == rows_of(*bounds, scales),
                columns.last < COLUMNS,
                rows.last < ROWS,
                offsets@.len() == CELLS + 1,
                offsets@[0] == 0,
                forall|c: int| 0 <= c < CELLS ==> #[trigger] offsets@[c + 1] == count(boxes@, scales, k as int, c)
                    + marked(boxes@, scales, k as int, row as int, 0, c),
        {
            for column in columns.first..columns.last + 1
                invariant
                    k < boxes@.len() == n <= 0x100_0000_0000,
                    *bounds == boxes@[k as int].0,
                    !empty(*bounds),
                    columns == columns_of(*bounds, scales),
                    rows == rows_of(*bounds, scales),
                    columns.last < COLUMNS,
                    rows.last < ROWS,
                    rows.first <= row <= rows.last,
                    offsets@.len() == CELLS + 1,
                    offsets@[0] == 0,
                    forall|c: int| 0 <= c < CELLS ==> #[trigger] offsets@[c + 1] == count(boxes@, scales, k as int, c)
                        + marked(boxes@, scales, k as int, row as int, column as int, c),
            {
                let ghost c = row * 48 + column;
                proof {
                    assert(c / 48 == row && c % 48 == column);
                    count_is_bounded(boxes@, scales, k as int, c as int);
                    assert(offsets@[c + 1] == count(boxes@, scales, k as int, c as int)
                        + marked(boxes@, scales, k as int, row as int, column as int, c as int));
                    assert(offsets@[c + 1] < usize::MAX);
                }
    // verus-end
                    offsets[row * COLUMNS + column + 1] += 1;
                }
            }
            k += 1; // verus
        }
        // prod: for slot in 1..offsets.len() {
        // verus-begin
        let length = offsets.len();
        proof {
            assert forall|c: int| 1 <= c < length implies #[trigger] offsets@[c] == count(boxes@, scales, n, c - 1) by {
                assert(offsets@[(c - 1) + 1] == count(boxes@, scales, n, c - 1));
            }
        }
        for slot in 1..length
            invariant
                length == CELLS + 1,
                0 <= n <= 0x100_0000_0000,
                offsets@.len() == CELLS + 1,
                forall|c: int| 0 <= c < slot ==> #[trigger] offsets@[c] == below(boxes@, scales, n, c),
                forall|c: int| slot <= c < length ==> #[trigger] offsets@[c] == count(boxes@, scales, n, c - 1),
        {
            proof {
                below_is_bounded(boxes@, scales, n, slot as int);
                count_is_bounded(boxes@, scales, n, slot - 1);
                assert(offsets@[slot - 1] == below(boxes@, scales, n, slot - 1));
                assert(below(boxes@, scales, n, slot as int) == offsets@[slot - 1] + offsets@[slot as int]);
                assert(n * slot <= 0x100_0000_0000 * 1152) by (nonlinear_arith)
                    requires
                        0 <= n <= 0x100_0000_0000,
                        0 <= slot <= 1152,
                ;
            }
        // verus-end
            offsets[slot] += offsets[slot - 1];
        }
        let mut fill = offsets.clone();
        let mut entries = vec![0_usize; offsets[offsets.len() - 1]];
        // prod: for (index, (bounds, _)) in boxes.iter().enumerate() {
        // verus-begin
        proof {
            below_is_bounded(boxes@, scales, n, CELLS as int);
            assert(n == 0 ==> n * CELLS == 0) by (nonlinear_arith);
            assert(entries@.len() > 0 ==> n > 0);
        }
        let mut index = 0;
        while index < boxes.len()
            invariant
                index <= boxes@.len() == n,
                offsets@.len() == CELLS + 1,
                forall|c: int| 0 <= c <= CELLS ==> #[trigger] offsets@[c] == below(boxes@, scales, n, c),
                entries@.len() == offsets@[CELLS as int],
                forall|e: int| 0 <= e < entries@.len() ==> (#[trigger] entries@[e]) < n,
                fill@.len() == CELLS + 1,
                forall|c: int| 0 <= c < CELLS ==> #[trigger] fill@[c] == offsets@[c] + count(boxes@, scales, index as int, c),
            decreases boxes@.len() - index,
        {
            let bounds = &boxes[index].0;
        // verus-end
            if is_empty(bounds) {
                index += 1; // verus
                continue;
            }
            // prod: let (columns, rows) = span(bounds);
            // prod: for row in rows {
            // prod: for column in columns.clone() {
            // verus-begin
            let (columns, rows) = span_of(bounds, scales);
            for row in rows.first..rows.last + 1
                invariant
                    index < boxes@.len() == n,
                    *bounds == boxes@[index as int].0,
                    !empty(*bounds),
                    columns == columns_of(*bounds, scales),
                    rows == rows_of(*bounds, scales),
                    columns.last < COLUMNS,
                    rows.last < ROWS,
                    offsets@.len() == CELLS + 1,
                    forall|c: int| 0 <= c <= CELLS ==> #[trigger] offsets@[c] == below(boxes@, scales, n, c),
                    entries@.len() == offsets@[CELLS as int],
                    forall|e: int| 0 <= e < entries@.len() ==> (#[trigger] entries@[e]) < n,
                    fill@.len() == CELLS + 1,
                    forall|c: int| 0 <= c < CELLS ==> #[trigger] fill@[c] == offsets@[c]
                        + count(boxes@, scales, index as int, c) + marked(boxes@, scales, index as int, row as int, 0, c),
            {
                for column in columns.first..columns.last + 1
                    invariant
                        index < boxes@.len() == n,
                        *bounds == boxes@[index as int].0,
                        !empty(*bounds),
                        columns == columns_of(*bounds, scales),
                        rows == rows_of(*bounds, scales),
                        columns.last < COLUMNS,
                        rows.last < ROWS,
                        rows.first <= row <= rows.last,
                        offsets@.len() == CELLS + 1,
                        forall|c: int| 0 <= c <= CELLS ==> #[trigger] offsets@[c] == below(boxes@, scales, n, c),
                        entries@.len() == offsets@[CELLS as int],
                        forall|e: int| 0 <= e < entries@.len() ==> (#[trigger] entries@[e]) < n,
                        fill@.len() == CELLS + 1,
                        forall|c: int| 0 <= c < CELLS ==> #[trigger] fill@[c] == offsets@[c]
                            + count(boxes@, scales, index as int, c)
                            + marked(boxes@, scales, index as int, row as int, column as int, c),
                {
                    let ghost c = row * 48 + column;
                    proof {
                        assert(c / 48 == row && c % 48 == column);
                        assert(covers(boxes@, scales, index as int, c as int));
                        count_grows(boxes@, scales, index as int, n, c as int);
                        below_grows(boxes@, scales, n, c + 1, CELLS as int);
                        assert(offsets@[c as int] == below(boxes@, scales, n, c as int));
                        assert(below(boxes@, scales, n, c + 1) == below(boxes@, scales, n, c as int)
                            + count(boxes@, scales, n, c as int));
                        assert(offsets@[CELLS as int] == below(boxes@, scales, n, CELLS as int));
                        assert(fill@[c as int] < entries@.len());
                    }
            // verus-end
                    let slot = &mut fill[row * COLUMNS + column];
                    entries[*slot] = index;
                    *slot += 1;
                }
            }
            index += 1; // verus
        }
    // verus-mirror:end box_index_lists
    // verus-begin
    proof {
        assert forall|c: int, d: int| 0 <= c <= d <= CELLS implies #[trigger] offsets@[c] <= #[trigger] offsets@[d] by {
            below_grows(boxes@, scales, n, c, d);
        }
    }
    // verus-end
    (offsets, entries)
}

impl BoxIndex {
    // verus-mirror:start box_index_candidates
    // prod: pub(super) fn candidates(&self, x: f64, y: f64) -> Option<&[usize]> {
    // verus-begin
    fn candidates(&self, x: f64, y: f64) -> (list: Option<&[usize]>)
        requires
            listed(self.offsets@, self.entries@),
        ensures
            list matches Some(list) ==> forall|i: int| 0 <= i < list@.len() ==>
                self.entries@.contains(#[trigger] list@[i]),
    {
    // verus-end
        if x.is_nan() || y.is_nan() {
            return None;
        }
        // prod: if (self.any_lon_lat && normalize_longitude(x) != x)
        // prod: || (self.any_lat_lon && normalize_longitude(y) != y)
        // prod: {
        if (self.any_lon_lat && turned(x)) || (self.any_lat_lon && turned(y)) { // verus
            return None;
        }
        // prod: let column = cell(x, self.min_x, self.x_scale, COLUMNS_F);
        // prod: let row = cell(y, self.min_y, self.y_scale, ROWS_F);
        let column = cell(x, self.min_x, self.x_scale, COLUMNS); // verus
        let row = cell(y, self.min_y, self.y_scale, ROWS); // verus
        let slot = row * COLUMNS + column;
        // prod: Some(&self.entries[self.offsets[slot]..self.offsets[slot + 1]])
        Some(vstd::slice::slice_subrange(self.entries.as_slice(), self.offsets[slot], self.offsets[slot + 1])) // verus
    }
    // verus-mirror:end box_index_candidates
}

} // verus!

fn main() {}
