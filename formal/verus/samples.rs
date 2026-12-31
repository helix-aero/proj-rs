use vstd::prelude::*;

verus! {

global size_of usize == 8;

#[derive(Clone, Copy)]
enum Storage {
    Chunky,
    Separate,
}

pub assume_specification[ <u32>::div_ceil ](value: u32, by: u32) -> (result: u32)
    requires
        by > 0,
    ensures
        result == (value + by - 1) / (by as int),
;

#[verifier::external_body]
#[verifier::reject_recursive_types(R)]
struct Decoder<R> {
    reader: std::marker::PhantomData<R>,
}

#[verifier::external_body]
struct DecodingResult;

impl<R> Decoder<R> {
    #[verifier::external_body]
    fn chunk_dimensions(&self) -> (u32, u32) {
        unimplemented!()
    }

    #[verifier::external_body]
    fn chunk_data_dimensions(&self, index: u32) -> (u32, u32) {
        unimplemented!()
    }

    #[verifier::external_body]
    fn read_chunk(&mut self, index: u32) -> Result<DecodingResult, ()> {
        unimplemented!()
    }
}

#[verifier::external_body]
fn to_f32(decoded: DecodingResult) -> Result<Vec<f32>, ()> {
    unimplemented!()
}

broadcast proof fn f32_copies(a: f32, b: f32)
    ensures
        #[trigger] cloned(a, b) ==> a == b,
{
}

ghost struct Window {
    separate: bool,
    width: usize,
    spp: usize,
    plane: usize,
    x0: usize,
    y0: usize,
    data_w: usize,
    copy_w: usize,
}

impl Window {
    spec fn chunk_spp(self) -> int {
        if self.separate { 1 } else { self.spp as int }
    }

    spec fn image(self, x: int, y: int, sample: int) -> int {
        (y * self.width + x) * self.spp + sample
    }

    spec fn chunk(self, column: int, row: int, sample: int) -> int {
        (row * self.data_w + column) * self.chunk_spp() + sample
    }

    spec fn covers(self, x: int, y: int, sample: int, rows: int) -> bool {
        &&& self.x0 <= x < self.x0 + self.copy_w
        &&& self.y0 <= y < self.y0 + rows
        &&& (self.separate ==> sample == self.plane)
    }
}

spec fn placed(window: Window, before: Seq<f32>, after: Seq<f32>, chunk: Seq<f32>, rows: int) -> bool {
    &&& after.len() == before.len()
    &&& forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.image(x, y, sample) < after.len() ==>
        after[window.image(x, y, sample)] == value(window, before, chunk, x, y, sample, rows)
    &&& forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.covers(x, y, sample, rows) ==> window.image(x, y, sample) < after.len()
}

spec fn value(window: Window, before: Seq<f32>, chunk: Seq<f32>, x: int, y: int, sample: int, rows: int) -> f32 {
    if window.covers(x, y, sample, rows) {
        chunk[window.chunk(x - window.x0, y - window.y0, if window.separate { 0 } else { sample })]
    } else {
        before[window.image(x, y, sample)]
    }
}

proof fn product_fits(a: int, b: int)
    requires
        0 <= a <= u32::MAX,
        0 <= b <= u32::MAX,
    ensures
        0 <= a * b <= u32::MAX * u32::MAX,
{
    assert(0 <= a * b <= u32::MAX * u32::MAX) by (nonlinear_arith)
        requires
            0 <= a <= u32::MAX,
            0 <= b <= u32::MAX,
    ;
}

proof fn same_row(x: int, y: int, x0: int, row: int, columns: int, width: int)
    requires
        0 <= x < width,
        0 <= x0,
        x0 + columns <= width,
    ensures
        row * width + x0 <= y * width + x < row * width + x0 + columns <==> y == row && x0 <= x < x0 + columns,
{
    if y < row {
        assert(y * width + width <= row * width) by (nonlinear_arith) requires y + 1 <= row, 0 < width;
    } else if y > row {
        assert(row * width + width <= y * width) by (nonlinear_arith) requires row + 1 <= y, 0 < width;
    }
}

proof fn same_pixel(pixel: int, sample: int, first: int, columns: int, spp: int)
    requires
        0 <= sample < spp,
        0 <= columns,
    ensures
        first * spp <= pixel * spp + sample < first * spp + columns * spp <==> first <= pixel < first + columns,
        pixel * spp + sample - first * spp == (pixel - first) * spp + sample,
{
    assert((pixel - first) * spp == pixel * spp - first * spp) by (nonlinear_arith);
    let gap = pixel - first;
    if gap < 0 {
        assert(gap * spp <= -spp) by (nonlinear_arith) requires gap <= -1, 0 < spp;
    } else {
        assert(0 <= gap * spp) by (nonlinear_arith) requires 0 <= gap, 0 < spp;
        if gap < columns {
            assert(gap * spp + spp <= columns * spp) by (nonlinear_arith) requires gap + 1 <= columns, 0 < spp;
        } else {
            assert(columns * spp <= gap * spp) by (nonlinear_arith) requires columns <= gap, 0 < spp;
        }
    }
}

spec fn row_step(window: Window, held: Seq<f32>, after: Seq<f32>, chunk: Seq<f32>, row: int) -> bool {
    &&& after.len() == held.len()
    &&& forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.image(x, y, sample) < after.len() ==> after[window.image(x, y, sample)] == (
        if window.covers(x, y, sample, row + 1) && y == window.y0 + row {
            chunk[window.chunk(x - window.x0, row, if window.separate { 0 } else { sample })]
        } else {
            held[window.image(x, y, sample)]
        })
    &&& forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && y == window.y0 + row && #[trigger] window.covers(x, y, sample, row + 1) ==>
        window.image(x, y, sample) < after.len()
}

proof fn one_row_more(
    window: Window,
    before: Seq<f32>,
    held: Seq<f32>,
    after: Seq<f32>,
    chunk: Seq<f32>,
    row: int,
)
    requires
        0 <= row,
        placed(window, before, held, chunk, row),
        row_step(window, held, after, chunk, row),
    ensures
        placed(window, before, after, chunk, row + 1),
{
    assert forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.covers(x, y, sample, row + 1) implies window.image(x, y, sample) < after.len() by {
        if y != window.y0 + row {
            assert(window.covers(x, y, sample, row));
        }
    }
}

proof fn a_chunky_row(
    window: Window,
    held: Seq<f32>,
    after: Seq<f32>,
    chunk: Seq<f32>,
    src: int,
    dst: int,
    row: int,
)
    requires
        !window.separate,
        window.x0 + window.copy_w <= window.width,
        0 < window.spp,
        0 <= row,
        src == window.chunk(0, row, 0),
        dst == window.image(window.x0 as int, window.y0 + row, 0),
        0 <= src,
        0 <= dst,
        dst + window.copy_w * window.spp <= held.len(),
        after.len() == held.len(),
        forall|i: int| 0 <= i < held.len() ==> #[trigger] after[i] == (if dst <= i < dst + window.copy_w * window.spp {
            chunk[src + (i - dst)]
        } else {
            held[i]
        }),
    ensures
        row_step(window, held, after, chunk, row),
{
    let spp = window.spp as int;
    let width = window.width as int;
    let first = (window.y0 + row) * width + window.x0;
    assert forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.image(x, y, sample) < after.len() implies after[window.image(x, y, sample)] == (
        if window.covers(x, y, sample, row + 1) && y == window.y0 + row {
            chunk[window.chunk(x - window.x0, row, sample)]
        } else {
            held[window.image(x, y, sample)]
        }) by {
        same_row(x, y, window.x0 as int, window.y0 + row, window.copy_w as int, width);
        same_pixel(y * width + x, sample, first, window.copy_w as int, spp);
        same_pixel(row * window.data_w + (x - window.x0), sample, row * window.data_w, window.copy_w as int, spp);
        an_index_is_positive(x, y, sample, width, spp);
    }
    assert forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && y == window.y0 + row && #[trigger] window.covers(x, y, sample, row + 1) implies
        window.image(x, y, sample) < after.len() by {
        same_row(x, y, window.x0 as int, window.y0 + row, window.copy_w as int, width);
        same_pixel(y * width + x, sample, first, window.copy_w as int, spp);
    }
}

proof fn an_index_is_positive(x: int, y: int, sample: int, width: int, spp: int)
    requires
        0 <= x < width,
        0 <= y,
        0 <= sample < spp,
    ensures
        0 <= (y * width + x) * spp + sample,
{
    assert(0 <= y * width) by (nonlinear_arith) requires 0 <= y, 0 < width;
    assert(0 <= (y * width + x) * spp) by (nonlinear_arith) requires 0 <= y * width + x, 0 < spp;
}

proof fn a_separate_row(
    window: Window,
    held: Seq<f32>,
    after: Seq<f32>,
    chunk: Seq<f32>,
    written: Seq<f32>,
    row_values: Seq<f32>,
    first: int,
    row: int,
)
    requires
        window.separate,
        window.plane < window.spp,
        0 < window.copy_w,
        window.x0 + window.copy_w <= window.width,
        0 <= row,
        first == window.image(window.x0 as int, window.y0 + row, window.plane as int),
        0 <= first,
        0 <= window.chunk(0, row, 0),
        window.chunk(0, row, 0) + window.copy_w <= chunk.len(),
        row_values == chunk.subrange(window.chunk(0, row, 0), window.chunk(0, row, 0) + window.copy_w),
        written.len() == (window.copy_w - 1) * window.spp + 1,
        first + written.len() <= held.len(),
        after == held.subrange(0, first) + written + held.subrange(first + written.len(), held.len() as int),
        forall|c: int| 0 <= c < window.copy_w ==> #[trigger] written[c * window.spp] == row_values[c],
        forall|i: int| 0 <= i < written.len() && i % (window.spp as int) != 0 ==>
            #[trigger] written[i] == held[first + i],
    ensures
        row_step(window, held, after, chunk, row),
{
    let spp = window.spp as int;
    let width = window.width as int;
    let plane = window.plane as int;
    let origin = (window.y0 + row) * width + window.x0;
    assert forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && #[trigger] window.image(x, y, sample) < after.len() implies after[window.image(x, y, sample)] == (
        if window.covers(x, y, sample, row + 1) && y == window.y0 + row {
            chunk[window.chunk(x - window.x0, row, 0)]
        } else {
            held[window.image(x, y, sample)]
        }) by {
        let i = window.image(x, y, sample);
        let gap = y * width + x - origin;
        same_row(x, y, window.x0 as int, window.y0 + row, window.copy_w as int, width);
        same_pixel(y * width + x, sample, origin, window.copy_w as int, spp);
        an_index_is_positive(x, y, sample, width, spp);
        assert(i - first == gap * spp + (sample - plane));
        if sample == plane {
            if 0 <= gap < window.copy_w {
                assert(written[gap * spp] == row_values[gap]);
                assert(gap * spp <= (window.copy_w - 1) * spp) by (nonlinear_arith)
                    requires gap <= window.copy_w - 1, 0 < spp;
                assert(0 <= gap * spp) by (nonlinear_arith) requires 0 <= gap, 0 < spp;
            } else if gap < 0 {
                assert(gap * spp < 0) by (nonlinear_arith) requires gap < 0, 0 < spp;
            } else {
                assert((window.copy_w - 1) * spp < gap * spp) by (nonlinear_arith)
                    requires window.copy_w - 1 < gap, 0 < spp;
            }
        } else if first <= i < first + written.len() {
            let off = i - first;
            if off % spp == 0 {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off, spp);
                let k = off / spp;
                let d = k - gap;
                assert(d * spp == sample - plane) by (nonlinear_arith)
                    requires d == k - gap, k * spp == gap * spp + (sample - plane);
                assert(d == 0) by (nonlinear_arith) requires -spp < d * spp < spp, 0 < spp;
            }
        }
    }
    assert forall|x: int, y: int, sample: int| 0 <= x < window.width && 0 <= y && 0 <= sample < window.spp
        && y == window.y0 + row && #[trigger] window.covers(x, y, sample, row + 1) implies
        window.image(x, y, sample) < after.len() by {
        let gap = x - window.x0;
        same_pixel(y * width + x, sample, origin, window.copy_w as int, spp);
        assert(gap * spp <= (window.copy_w - 1) * spp) by (nonlinear_arith)
            requires gap <= window.copy_w - 1, 0 < spp;
    }
}

// verus-mirror:start place_chunk
// prod: pub(super) fn place(
fn place( // verus
    dest: &mut [f32],
    width: usize,
    spp: usize,
    storage: Storage,
    plane: usize,
    x0: usize,
    y0: usize,
    data_w: usize,
    copy_w: usize,
    copy_h: usize,
    chunk: &[f32],
// prod: ) -> Result<(), ()> {
// verus-begin
) -> (result: Result<(), ()>)
    requires
        data_w <= u32::MAX,
        width <= u32::MAX,
        x0 <= u32::MAX,
        y0 + copy_h <= u32::MAX,
        copy_w > 0 ==> x0 + copy_w <= width,
    ensures
        final(dest)@.len() == old(dest)@.len(),
        result is Ok ==> placed(
            Window { separate: storage is Separate, width, spp, plane, x0, y0, data_w, copy_w },
            old(dest)@,
            final(dest)@,
            chunk@,
            copy_h as int,
        ),
{
    let ghost window = Window { separate: storage is Separate, width, spp, plane, x0, y0, data_w, copy_w };
    let ghost before = dest@;
    broadcast use f32_copies;
// verus-end
    let separate = matches!(storage, Storage::Separate);
    let chunk_spp = if separate { 1 } else { spp };
    if separate && plane >= spp {
        return Err(());
    }
    if copy_w == 0 || spp == 0 {
        return Ok(());
    }
    // One row of the chunk at a time: its `copy_w` pixels are consecutive in the chunk, and each
    // is `spp` samples apart in `dest`. A row that runs past either end is an error, as the
    // sample of it that is out of range would be.
    for row in 0..copy_h
        // verus-begin
        invariant
            data_w <= u32::MAX,
            width <= u32::MAX,
            y0 + copy_h <= u32::MAX,
            0 < copy_w,
            0 < spp,
            x0 + copy_w <= width,
            separate == window.separate,
            separate ==> plane < spp,
            chunk_spp == window.chunk_spp(),
            window == (Window { separate, width, spp, plane, x0, y0, data_w, copy_w }),
            before == old(dest)@,
            dest@.len() == before.len(),
            placed(window, before, dest@, chunk@, row as int),
        // verus-end
    {
        // verus-begin
        let ghost held = dest@;
        proof {
            product_fits(row as int, data_w as int);
            product_fits(y0 + row, width as int);
        }
        // verus-end
        let src = (row * data_w).checked_mul(chunk_spp).ok_or(())?;
        let dst = ((y0 + row) * width + x0).checked_mul(spp).ok_or(())?;
        if separate {
            let from = src
                .checked_add(copy_w)
                // prod: .and_then(|end| chunk.get(src..end))
                // verus-begin
                .and_then(|end: usize| -> (part: Option<&[f32]>)
                    ensures part matches Some(held) ==> src <= end <= chunk@.len() && held@ == chunk@.subrange(src as int, end as int),
                    { chunk.get(src..end) })
                // verus-end
                .ok_or(())?;
            let first = dst.checked_add(plane).ok_or(())?;
            let last = (copy_w - 1)
                .checked_mul(spp)
                // prod: .and_then(|offset| first.checked_add(offset))
                // verus-begin
                .and_then(|offset: usize| -> (place: Option<usize>)
                    ensures place matches Some(at) ==> at == first + offset,
                    { first.checked_add(offset) })
                // verus-end
                .ok_or(())?;
            let to = dest.get_mut(first..=last).ok_or(())?;
            // prod: for (slot, sample) in to.iter_mut().step_by(spp).zip(from) {
            // prod: *slot = *sample;
            // prod: }
            // verus-begin
            let ghost untouched = to@;
            assert(to@.len() == (copy_w - 1) * spp + 1);
            for column in 0..copy_w
                invariant
                    0 < spp,
                    from@.len() == copy_w,
                    to@.len() == (copy_w - 1) * spp + 1,
                    untouched.len() == to@.len(),
                    forall|c: int| 0 <= c < column ==> #[trigger] to@[c * spp] == from@[c],
                    forall|i: int| 0 <= i < to@.len() && (i % (spp as int) != 0 || i >= column * spp) ==>
                        #[trigger] to@[i] == untouched[i],
            {
                proof {
                    assert(0 <= column * spp <= (copy_w - 1) * spp) by (nonlinear_arith)
                        requires 0 <= column <= copy_w - 1, 0 < spp;
                    assert(to.len() == to@.len());
                    assert((column + 1) * spp == column * spp + spp) by (nonlinear_arith);
                    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(column as int, spp as int);
                    assert forall|c: int| 0 <= c < column implies #[trigger] (c * spp) < column * spp by {
                        assert(c * spp < column * spp) by (nonlinear_arith) requires c < column, 0 < spp;
                    }
                }
                to[column * spp] = from[column];
            }
            proof {
                assert(dest@ == held.subrange(0, first as int) + to@ + held.subrange(last + 1, held.len() as int));
                a_separate_row(window, held, dest@, chunk@, to@, from@, first as int, row as int);
                one_row_more(window, before, held, dest@, chunk@, row as int);
            }
            // verus-end
        } else {
            let len = copy_w.checked_mul(spp).ok_or(())?;
            let from = src
                .checked_add(len)
                // prod: .and_then(|end| chunk.get(src..end))
                // verus-begin
                .and_then(|end: usize| -> (part: Option<&[f32]>)
                    ensures part matches Some(held) ==> src <= end <= chunk@.len() && held@ == chunk@.subrange(src as int, end as int),
                    { chunk.get(src..end) })
                // verus-end
                .ok_or(())?;
            // prod: let to = dst
            // prod: .checked_add(len)
            // prod: .and_then(|end| dest.get_mut(dst..end))
            // prod: .ok_or(())?;
            // verus-begin
            let end = dst.checked_add(len).ok_or(())?;
            let to = dest.get_mut(dst..end).ok_or(())?;
            // verus-end
            to.copy_from_slice(from);
            // verus-begin
            proof {
                a_chunky_row(window, held, dest@, chunk@, src as int, dst as int, row as int);
                one_row_more(window, before, held, dest@, chunk@, row as int);
            }
            // verus-end
        }
    }
    Ok(())
}
// verus-mirror:end place_chunk

// verus-mirror:start decode_samples
// prod: pub(super) fn decode_samples<R: Read + Seek>(
fn decode_samples<R>( // verus
    decoder: &mut Decoder<R>,
    width: u32,
    height: u32,
    spp: usize,
    storage: Storage,
// prod: ) -> Result<Vec<f32>, ()> {
// verus-begin
) -> (result: Result<Vec<f32>, ()>)
    ensures
        result matches Ok(values) ==> values@.len() == width * height * spp,
{
// verus-end
    let (tile_w, tile_h) = decoder.chunk_dimensions();
    if tile_w == 0 || tile_h == 0 {
        return Err(());
    }
    let across = width.div_ceil(tile_w);
    let down = height.div_ceil(tile_h);
    let per_plane = across.checked_mul(down).ok_or(())?;
    let planes = if matches!(storage, Storage::Separate) {
        u32::try_from(spp).map_err(|_| ())?
    } else {
        1
    };
    assert(per_plane == 0 ==> per_plane * planes == 0) by (nonlinear_arith); // verus
    assert(across == 0 ==> per_plane == 0) by (nonlinear_arith) requires per_plane == across * down; // verus
    let total = per_plane.checked_mul(planes).ok_or(())?;
    let width_us = usize::try_from(width).map_err(|_| ())?;
    let height_us = usize::try_from(height).map_err(|_| ())?;
    let len = width_us
        .checked_mul(height_us)
        // prod: .and_then(|pixels| pixels.checked_mul(spp))
        // verus-begin
        .and_then(|pixels: usize| -> (all: Option<usize>)
            ensures all matches Some(count) ==> count == pixels * spp,
            { pixels.checked_mul(spp) })
        // verus-end
        .ok_or(())?;
    if len > 64 * 1024 * 1024 {
        return Err(());
    }
    let mut dest = vec![0.0_f32; len];
    for index in 0..total
        // verus-begin
        invariant
            total == per_plane * planes,
            0 < tile_w,
            0 < tile_h,
            across > 0 || total == 0,
            0 < per_plane || total == 0,
            width_us == width,
            height_us == height,
            dest@.len() == width * height * spp,
        // verus-end
    {
        let chunk = decoder.read_chunk(index).map_err(|_| ())?;
        let values = to_f32(chunk)?;
        let (data_w, data_h) = decoder.chunk_data_dimensions(index);
        let local = index % per_plane;
        let plane = usize::try_from(index / per_plane).map_err(|_| ())?;
        let col = local % across;
        let row = local / across;
        let x0 = usize::try_from(col.saturating_mul(tile_w)).map_err(|_| ())?;
        let y0 = usize::try_from(row.saturating_mul(tile_h)).map_err(|_| ())?;
        let valid_w = width_us
            .saturating_sub(x0)
            .min(usize::try_from(tile_w).unwrap_or(0));
        let valid_h = height_us
            .saturating_sub(y0)
            .min(usize::try_from(tile_h).unwrap_or(0));
        let data_w_us = usize::try_from(data_w).map_err(|_| ())?;
        let data_h_us = usize::try_from(data_h).map_err(|_| ())?;
        let copy_w = valid_w.min(data_w_us);
        let copy_h = valid_h.min(data_h_us);
        place(
            &mut dest, width_us, spp, storage, plane, x0, y0, data_w_us, copy_w, copy_h, &values,
        )?;
    }
    Ok(dest)
}
// verus-mirror:end decode_samples

} // verus!

fn main() {}
