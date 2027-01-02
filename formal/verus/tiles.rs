use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification[ <usize>::div_ceil ](value: usize, by: usize) -> (result: usize)
    requires
        by > 0,
    ensures
        result == (value + by - 1) / (by as int),
;

pub assume_specification[ <usize>::is_power_of_two ](value: usize) -> (result: bool)
    ensures
        result ==> exists|k: nat| k < 64 && value == #[trigger] pow2(k),
;

proof fn zeros_of_power(value: usize, k: nat)
    requires
        k < 64,
        value == pow2(k),
    ensures
        value.trailing_zeros() == k,
{
    vstd::bits::lemma_usize_pow2_no_overflow(k);
    vstd::bits::lemma_usize_shl_is_mul(1, k as usize);
    vstd::std_specs::bits::axiom_usize_trailing_zeros(value);
    lemma_pow2_pos(k);
    let zeros = value.trailing_zeros() as usize;
    let place = k as usize;
    assert(value == 1usize << place);
    assert(value == 1usize << place && place < 64 && zeros < 64 && (value >> zeros) & 1usize == 1usize ==> zeros == place)
        by (bit_vector);
}

proof fn shifted(value: usize, shift: u32, by: usize)
    requires
        shift < 32,
        by == pow2(shift as nat),
    ensures
        value >> shift == value as int / by as int,
        value & (by - 1) as usize == value as int % by as int,
{
    vstd::bits::lemma_usize_pow2_no_overflow(shift as nat);
    vstd::bits::lemma_usize_shr_is_div(value, shift as usize);
    vstd::bits::lemma_usize_low_bits_mask_is_mod(value, shift as nat);
    vstd::bits::lemma_low_bits_mask_values();
    assert(value >> shift == value >> (shift as usize)) by (bit_vector);
    lemma_pow2_pos(shift as nat);
    assert(vstd::bits::low_bits_mask(shift as nat) == by - 1);
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Layout {
    Tiles,
    Strips,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Storage {
    Chunky,
    Separate,
}

struct Geometry {
    width: usize,
    height: usize,
    tile_w: usize,
    tile_h: usize,
    shifts: Option<(u32, u32)>,
    across: usize,
    per_plane: usize,
    layout: Layout,
    spp: usize,
    chunk_spp: usize,
    storage: Storage,
}

spec fn ceil(a: int, b: int) -> int {
    (a + b - 1) / b
}

proof fn ceil_bounds(a: int, b: int)
    requires
        a > 0,
        b > 0,
    ensures
        ceil(a, b) >= 1,
        (ceil(a, b) - 1) * b < a <= ceil(a, b) * b,
        ceil(a, a) == 1,
{
    lemma_fundamental_div_mod(a + b - 1, b);
    let c = ceil(a, b);
    assert((c - 1) * b == b * c - b) by (nonlinear_arith);
    assert(c * b == b * c) by (nonlinear_arith);
    assert(c >= 1) by (nonlinear_arith) requires b * c > 0, b > 0;
    lemma_fundamental_div_mod(2 * a - 1, a);
    let d = (2 * a - 1) / a;
    assert(d == 1) by (nonlinear_arith) requires 2 * a - 1 == a * d + (2 * a - 1) % a, 0 <= (2 * a - 1) % a < a, a > 0;
}

proof fn div_lt(a: int, b: int, c: int)
    requires
        0 <= a < b * c,
        b > 0,
    ensures
        0 <= a / b < c,
        a == b * (a / b) + a % b,
        0 <= a % b < b,
        a / b * b <= a,
{
    lemma_fundamental_div_mod(a, b);
    lemma_div_pos_is_pos(a, b);
    assert(a / b < c) by (nonlinear_arith) requires a == b * (a / b) + a % b, a < b * c, 0 <= a % b, b > 0;
    assert(a / b * b == b * (a / b)) by (nonlinear_arith);
}

proof fn split_once(a: int, b: int, c: int, d: int, m: int)
    requires
        a * m + b == c * m + d,
        0 <= b < m,
        0 <= d < m,
    ensures
        a == c,
        b == d,
{
    assert(a == c) by (nonlinear_arith) requires a * m + b == c * m + d, 0 <= b < m, 0 <= d < m;
}

proof fn row_major(row: int, col: int, rows: int, cols: int)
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

impl Geometry {
    proof fn sized(self)
        requires
            self.wf(),
        ensures
            self.across > 0,
            self.down() > 0,
            self.per_plane > 0,
            self.chunk_spp > 0,
            (self.across - 1) * self.tile_w < self.width <= self.across * self.tile_w,
            (self.down() - 1) * self.tile_h < self.height <= self.down() * self.tile_h,
            self.tile_w * self.tile_h <= usize::MAX,
    {
        ceil_bounds(self.width as int, self.tile_w as int);
        ceil_bounds(self.height as int, self.tile_h as int);
        assert(self.across * self.down() > 0) by (nonlinear_arith) requires self.across > 0, self.down() > 0;
        assert(self.tile_w * self.tile_h <= self.tile_w * self.tile_h * self.chunk_spp) by (nonlinear_arith)
            requires self.chunk_spp >= 1, self.tile_w * self.tile_h >= 0;
    }

    proof fn within(self, x: int, y: int, sample: int)
        requires
            self.wf(),
            0 <= x,
            0 <= y,
            0 <= sample < self.spp,
        ensures
            0 <= x % (self.tile_w as int) < self.tile_w,
            0 <= y % (self.tile_h as int) < self.tile_h,
            x == x / (self.tile_w as int) * self.tile_w + x % (self.tile_w as int),
            y == y / (self.tile_h as int) * self.tile_h + y % (self.tile_h as int),
            0 <= x / (self.tile_w as int),
            0 <= y / (self.tile_h as int),
            0 <= y % (self.tile_h as int) * self.tile_w,
            0 <= self.pixel_of(x, y) < self.tile_w * self.tile_h,
            0 <= self.inside_of(x, y, sample) < self.tile_w * self.tile_h * self.chunk_spp,
            0 <= self.tile_of(x, y),
            0 <= self.pixel_of(x, y) * self.spp || self.storage == Storage::Separate,
            0 <= y / (self.tile_h as int) * self.across,
            0 <= sample * self.per_plane,
    {
        let tw = self.tile_w as int;
        let th = self.tile_h as int;
        self.sized();
        lemma_fundamental_div_mod(x, tw);
        lemma_fundamental_div_mod(y, th);
        lemma_div_pos_is_pos(x, tw);
        lemma_div_pos_is_pos(y, th);
        assert(tw * (x / tw) == x / tw * tw) by (nonlinear_arith);
        assert(th * (y / th) == y / th * th) by (nonlinear_arith);
        row_major(y % th, x % tw, th, tw);
        assert(th * tw == tw * th) by (nonlinear_arith);
        assert(0 <= y / th * self.across) by (nonlinear_arith) requires 0 <= y / th, 0 < self.across;
        assert(0 <= sample * self.per_plane) by (nonlinear_arith) requires 0 <= sample, 0 < self.per_plane;
        if self.storage == Storage::Chunky {
            row_major(self.pixel_of(x, y), sample, tw * th, self.spp as int);
        }
    }

    proof fn in_plane(self, tile: int)
        requires
            self.wf(),
            0 <= tile < self.per_plane,
        ensures
            0 <= tile % (self.across as int) < self.across,
            0 <= tile / (self.across as int) < self.down(),
            0 <= tile % (self.across as int) * self.tile_w < self.width,
            0 <= tile / (self.across as int) * self.tile_h < self.height,
    {
        self.sized();
        let across = self.across as int;
        div_lt(tile, across, self.down());
        let col = tile % across;
        let row = tile / across;
        let tw = self.tile_w as int;
        let th = self.tile_h as int;
        assert(0 <= col * tw <= (across - 1) * tw) by (nonlinear_arith) requires 0 <= col <= across - 1, tw > 0;
        assert(0 <= row * th <= (self.down() - 1) * th) by (nonlinear_arith)
            requires 0 <= row <= self.down() - 1, th > 0;
    }

    proof fn a_sample_of_the_image_is_in_its_chunk(self, x: int, y: int, sample: int)
        requires
            self.wf(),
            0 <= x < self.width,
            0 <= y < self.height,
            0 <= sample < self.spp,
        ensures
            0 <= self.chunk_of(x, y, sample) < self.per_plane * self.planes(),
            self.chunk_of(x, y, sample) % (self.per_plane as int) == self.tile_of(x, y),
            0 <= self.inside_of(x, y, sample) < self.samples_of(self.tile_of(x, y)),
    {
        let tw = self.tile_w as int;
        let th = self.tile_h as int;
        let across = self.across as int;
        self.sized();
        self.within(x, y, sample);
        assert(tw * across == across * tw) by (nonlinear_arith);
        assert(th * self.down() == self.down() * th) by (nonlinear_arith);
        div_lt(x, tw, across);
        div_lt(y, th, self.down());
        let col = x / tw;
        let row = y / th;
        row_major(row, col, self.down(), across);
        assert(self.down() * across == self.per_plane) by (nonlinear_arith)
            requires self.per_plane == across * self.down();
        let tile = self.tile_of(x, y);
        lemma_small_mod(tile as nat, self.per_plane as nat);
        if self.storage == Storage::Separate {
            row_major(sample, tile, self.spp as int, self.per_plane as int);
            assert(self.spp * self.per_plane == self.per_plane * self.spp) by (nonlinear_arith);
            lemma_fundamental_div_mod_converse(sample * self.per_plane + tile, self.per_plane as int, sample, tile);
        }
        if self.layout == Layout::Strips {
            ceil_bounds(self.width as int, self.width as int);
            assert(col == 0);
            lemma_fundamental_div_mod_converse(tile, across, row, col);
            assert(0 * tw == 0);
            let rows = self.rows_of(tile);
            assert(y % th < rows);
            row_major(y % th, x % tw, rows, tw);
            assert(rows * tw == tw * rows) by (nonlinear_arith);
            assert(self.columns_of(tile) == tw);
            if self.storage == Storage::Chunky {
                row_major(self.pixel_of(x, y), sample, tw * rows, self.spp as int);
            } else {
                assert(tw * rows * 1 == tw * rows);
            }
        }
    }

    proof fn two_samples_never_share_a_place(self, x: int, y: int, sample: int, u: int, v: int, other: int)
        requires
            self.wf(),
            0 <= x < self.width,
            0 <= y < self.height,
            0 <= sample < self.spp,
            0 <= u < self.width,
            0 <= v < self.height,
            0 <= other < self.spp,
            self.chunk_of(x, y, sample) == self.chunk_of(u, v, other),
            self.inside_of(x, y, sample) == self.inside_of(u, v, other),
        ensures
            x == u,
            y == v,
            sample == other,
    {
        let tw = self.tile_w as int;
        let th = self.tile_h as int;
        let across = self.across as int;
        self.sized();
        self.within(x, y, sample);
        self.within(u, v, other);
        self.a_sample_of_the_image_is_in_its_chunk(x, y, sample);
        self.a_sample_of_the_image_is_in_its_chunk(u, v, other);
        assert(tw * across == across * tw) by (nonlinear_arith);
        div_lt(x, tw, across);
        div_lt(u, tw, across);
        if self.storage == Storage::Separate {
            split_once(sample, self.tile_of(x, y), other, self.tile_of(u, v), self.per_plane as int);
        } else {
            split_once(self.pixel_of(x, y), sample, self.pixel_of(u, v), other, self.spp as int);
        }
        split_once(y / th, x / tw, v / th, u / tw, across);
        split_once(y % th, x % tw, v % th, u % tw, tw);
    }

    proof fn a_chunk_fits(self, tile: int)
        requires
            self.wf(),
            0 <= tile < self.per_plane,
        ensures
            tile % (self.across as int) * self.tile_w + self.columns_of(tile) <= self.width,
            tile / (self.across as int) * self.tile_h + self.rows_of(tile) <= self.height,
            self.tile_w * self.chunk_spp <= usize::MAX,
    {
        let area = self.tile_w * self.chunk_spp;
        assert(0 <= area) by (nonlinear_arith) requires area == self.tile_w * self.chunk_spp;
        assert(area * self.tile_h == self.tile_w * self.tile_h * self.chunk_spp) by (nonlinear_arith)
            requires area == self.tile_w * self.chunk_spp;
        assert(area <= area * self.tile_h) by (nonlinear_arith) requires 0 <= area, 1 <= self.tile_h;
    }

    spec fn down(self) -> int {
        ceil(self.height as int, self.tile_h as int)
    }

    spec fn wf(self) -> bool {
        &&& 0 < self.width <= u32::MAX
        &&& 0 < self.height <= u32::MAX
        &&& 0 < self.tile_w <= u32::MAX
        &&& 0 < self.tile_h <= u32::MAX
        &&& 0 < self.spp
        &&& self.across == ceil(self.width as int, self.tile_w as int)
        &&& self.per_plane == self.across * self.down()
        &&& self.chunk_spp == (if self.storage == Storage::Chunky { self.spp } else { 1 })
        &&& self.tile_w * self.tile_h * self.chunk_spp <= usize::MAX
        &&& (self.layout == Layout::Strips ==> self.tile_w == self.width && self.tile_h <= self.height)
        &&& (self.shifts matches Some((a, d)) ==> a < 32 && d < 32 && self.tile_w == pow2(a as nat) && self.tile_h == pow2(
            d as nat,
        ))
    }

    spec fn planes(self) -> int {
        if self.storage == Storage::Chunky { 1 } else { self.spp as int }
    }

    spec fn tile_of(self, x: int, y: int) -> int {
        y / (self.tile_h as int) * self.across + x / (self.tile_w as int)
    }

    spec fn pixel_of(self, x: int, y: int) -> int {
        y % (self.tile_h as int) * self.tile_w + x % (self.tile_w as int)
    }

    spec fn chunk_of(self, x: int, y: int, sample: int) -> int {
        if self.storage == Storage::Chunky { self.tile_of(x, y) } else { sample * self.per_plane + self.tile_of(x, y) }
    }

    spec fn inside_of(self, x: int, y: int, sample: int) -> int {
        if self.storage == Storage::Chunky { self.pixel_of(x, y) * self.spp + sample } else { self.pixel_of(x, y) }
    }

    spec fn columns_of(self, tile: int) -> int {
        let left = self.width - tile % (self.across as int) * self.tile_w;
        if left < self.tile_w { left } else { self.tile_w as int }
    }

    spec fn rows_of(self, tile: int) -> int {
        let left = self.height - tile / (self.across as int) * self.tile_h;
        if left < self.tile_h { left } else { self.tile_h as int }
    }

    spec fn samples_of(self, tile: int) -> int {
        if self.layout == Layout::Tiles {
            self.tile_w * self.tile_h * self.chunk_spp
        } else {
            self.columns_of(tile) * self.rows_of(tile) * self.chunk_spp
        }
    }

    // verus-mirror:start geometry_new
    // prod: pub(super) fn new(
    fn new( // verus
        size: (u32, u32),
        tile: (u32, u32),
        layout: Layout,
        spp: usize,
        storage: Storage,
        // prod: ) -> Result<Self, ()> {
    // verus-begin
    ) -> (result: Result<Self, ()>)
        ensures
            result matches Ok(geo) ==> geo.wf() && geo.width == size.0 && geo.height == size.1 && geo.spp == spp
                && geo.layout == layout && geo.storage == storage && geo.tile_w == tile.0
                && geo.tile_h == (if layout == Layout::Tiles || tile.1 <= size.1 { tile.1 } else { size.1 }),
    {
    // verus-end
        let width = usize::try_from(size.0).map_err(|_| ())?;
        let height = usize::try_from(size.1).map_err(|_| ())?;
        let tile_w = usize::try_from(tile.0).map_err(|_| ())?;
        let tile_h = usize::try_from(tile.1).map_err(|_| ())?;
        let tile_h = match layout {
            Layout::Tiles => tile_h,
            Layout::Strips => tile_h.min(height),
        };
        if width == 0 || height == 0 || tile_w == 0 || tile_h == 0 || spp == 0 {
            return Err(());
        }
        if layout == Layout::Strips && tile_w != width {
            return Err(());
        }
        let across = width.div_ceil(tile_w);
        let per_plane = across.checked_mul(height.div_ceil(tile_h)).ok_or(())?;
        let chunk_spp = match storage {
            Storage::Chunky => spp,
            Storage::Separate => 1,
        };
        tile_w
            .checked_mul(tile_h)
            // prod: .and_then(|pixels| pixels.checked_mul(chunk_spp))
            // verus-begin
            .and_then(|pixels: usize| -> (samples: Option<usize>)
                ensures samples is Some ==> pixels * chunk_spp <= usize::MAX,
                { pixels.checked_mul(chunk_spp) })
            // verus-end
            .ok_or(())?;
        let shifts = (tile_w.is_power_of_two() && tile_h.is_power_of_two())
            // prod: .then(|| (tile_w.trailing_zeros(), tile_h.trailing_zeros()));
            // verus-begin
            .then(|| -> (zeros: (u32, u32))
                ensures zeros.0 == tile_w.trailing_zeros() && zeros.1 == tile_h.trailing_zeros(),
                { (tile_w.trailing_zeros(), tile_h.trailing_zeros()) });
        proof {
            if shifts is Some {
                let a = choose|k: nat| k < 64 && tile_w == #[trigger] pow2(k);
                let d = choose|k: nat| k < 64 && tile_h == #[trigger] pow2(k);
                zeros_of_power(tile_w, a);
                zeros_of_power(tile_h, d);
                lemma2_to64();
                if a > 32 { lemma_pow2_strictly_increases(32, a); }
                if d > 32 { lemma_pow2_strictly_increases(32, d); }
            }
        }
            // verus-end
        Ok(Self {
            width,
            height,
            tile_w,
            tile_h,
            shifts,
            across,
            per_plane,
            layout,
            spp,
            chunk_spp,
            storage,
        })
    }
    // verus-mirror:end geometry_new

    // verus-mirror:start geometry_chunk_count
    // prod: pub(super) fn chunk_count(&self) -> Result<usize, ()> {
    // verus-begin
    fn chunk_count(&self) -> (result: Result<usize, ()>)
        ensures
            result matches Ok(count) ==> count == self.per_plane * self.planes(),
            result is Err ==> self.per_plane * self.planes() > usize::MAX,
    {
    // verus-end
        let planes = match self.storage {
            Storage::Chunky => 1,
            Storage::Separate => self.spp,
        };
        self.per_plane.checked_mul(planes).ok_or(())
    }
    // verus-mirror:end geometry_chunk_count

    // verus-mirror:start geometry_locate
    // prod: pub(super) fn locate(&self, x: usize, y: usize, sample: usize) -> Option<(usize, usize)> {
    // verus-begin
    fn locate(&self, x: usize, y: usize, sample: usize) -> (result: Option<(usize, usize)>)
        requires
            self.wf(),
        ensures
            result matches Some((chunk, inside)) ==> sample < self.spp && chunk == self.chunk_of(x as int, y as int, sample as int)
                && inside == self.inside_of(x as int, y as int, sample as int),
            result is None ==> sample >= self.spp || self.chunk_of(x as int, y as int, sample as int) > usize::MAX,
    {
    // verus-end
        if sample >= self.spp {
            return None;
        }
        // verus-begin
        proof {
            self.sized();
            self.within(x as int, y as int, sample as int);
            if let Some((a, d)) = self.shifts {
                shifted(x, a, self.tile_w);
                shifted(y, d, self.tile_h);
            }
        }
        // verus-end
        let (col, row, in_x, in_y) = match self.shifts {
            Some((across, down)) => (
                x >> across,
                y >> down,
                x & (self.tile_w - 1),
                y & (self.tile_h - 1),
            ),
            None => {
                let col = x / self.tile_w;
                let row = y / self.tile_h;
                (col, row, x - col * self.tile_w, y - row * self.tile_h)
            }
        };
        let tile = row.checked_mul(self.across)?.checked_add(col)?;
        let within = in_y.checked_mul(self.tile_w)?.checked_add(in_x)?;
        match self.storage {
            Storage::Chunky => Some((tile, within.checked_mul(self.spp)?.checked_add(sample)?)),
            Storage::Separate => Some((
                sample.checked_mul(self.per_plane)?.checked_add(tile)?,
                within,
            )),
        }
    }
    // verus-mirror:end geometry_locate

    // verus-mirror:start geometry_plane_tile
    // prod: pub(super) fn plane_tile(&self, chunk: usize) -> usize {
    // verus-begin
    fn plane_tile(&self, chunk: usize) -> (result: usize)
        requires
            self.wf(),
        ensures
            result == chunk as int % self.per_plane as int,
            result < self.per_plane,
    {
    // verus-end
        // verus-begin
        proof {
            self.sized();
            lemma_mod_bound(chunk as int, self.per_plane as int);
        }
        // verus-end
        chunk % self.per_plane
    }
    // verus-mirror:end geometry_plane_tile

    // verus-mirror:start geometry_data_dims
    // prod: pub(super) fn data_dims(&self, tile: usize) -> (usize, usize) {
    // verus-begin
    fn data_dims(&self, tile: usize) -> (result: (usize, usize))
        requires
            self.wf(),
            tile < self.per_plane,
        ensures
            result.0 == self.columns_of(tile as int),
            result.1 == self.rows_of(tile as int),
            0 < result.0 <= self.tile_w,
            0 < result.1 <= self.tile_h,
    {
    // verus-end
        // verus-begin
        proof {
            self.sized();
            self.in_plane(tile as int);
        }
        // verus-end
        let col = tile % self.across;
        let row = tile / self.across;
        let width = self
            .width
            .saturating_sub(col * self.tile_w)
            .min(self.tile_w);
        let height = self
            .height
            .saturating_sub(row * self.tile_h)
            .min(self.tile_h);
        (width, height)
    }
    // verus-mirror:end geometry_data_dims

    // verus-mirror:start geometry_expected_len
    // prod: pub(super) fn expected_len(&self, tile: usize) -> usize {
    // verus-begin
    fn expected_len(&self, tile: usize) -> (result: usize)
        requires
            self.wf(),
            tile < self.per_plane,
        ensures
            result == self.samples_of(tile as int),
    {
    // verus-end
        proof { self.sized(); } // verus
        match self.layout {
            Layout::Tiles => self.tile_w * self.tile_h * self.chunk_spp,
            Layout::Strips => {
                let (width, rows) = self.data_dims(tile);
                // verus-begin
                proof {
                    let all = self.tile_w * self.tile_h;
                    assert(0 <= width * rows <= all) by (nonlinear_arith)
                        requires width <= self.tile_w, rows <= self.tile_h, all == self.tile_w * self.tile_h;
                    assert(width * rows * self.chunk_spp <= all * self.chunk_spp) by (nonlinear_arith)
                        requires width * rows <= all;
                }
                // verus-end
                width * rows * self.chunk_spp
            }
        }
    }
    // verus-mirror:end geometry_expected_len
}

spec fn strip_place(offset: int, count: int, strip_bytes: int, k: int) -> (u64, u64) {
    let left = if k * strip_bytes <= count { count - k * strip_bytes } else { 0 };
    let bytes = if strip_bytes <= left { strip_bytes } else { left };
    (if bytes == 0 { 0 } else { (offset + k * strip_bytes) as u64 }, bytes as u64)
}

// verus-mirror:start strip_places
// prod: fn strip_places(offset: u64, count: u64, strip_bytes: u64, strips: u32) -> Vec<(u64, u64)> {
// verus-begin
fn strip_places(offset: u64, count: u64, strip_bytes: u64, strips: u32) -> (places: Vec<(u64, u64)>)
    requires
        offset + count <= u64::MAX,
    ensures
        places@.len() == strips,
        forall|k: int| 0 <= k < strips ==> #[trigger] places@[k] == strip_place(offset as int, count as int, strip_bytes as int, k),
{
// verus-end
    let mut left = count;
    let mut at = offset;
    let mut places = Vec::new();
    // prod: for _ in 0..strips {
    // verus-begin
    for _ in it: 0..strips
        invariant
            offset + count <= u64::MAX,
            it.seq().len() == strips,
            places@.len() == it.index(),
            at + left == offset + count,
            at >= offset,
            left == (if it.index() * strip_bytes <= count { count - it.index() * strip_bytes } else { 0 }),
            forall|k: int| 0 <= k < it.index() ==> #[trigger] places@[k] == strip_place(offset as int, count as int, strip_bytes as int, k),
    {
        assert((it.index() + 1) * strip_bytes == it.index() * strip_bytes + strip_bytes) by (nonlinear_arith);
    // verus-end
        let bytes = strip_bytes.min(left);
        places.push((if bytes == 0 { 0 } else { at }, bytes));
        at += bytes;
        left -= bytes;
    }
    places
}
// verus-mirror:end strip_places

use std::collections::VecDeque;

struct Resident {
    order: VecDeque<(usize, usize)>,
    bytes: usize,
}

spec fn held(order: Seq<(usize, usize)>) -> int
    decreases order.len(),
{
    if order.len() == 0 { 0 } else { held(order.drop_last()) + order.last().1 }
}

proof fn held_push(order: Seq<(usize, usize)>, more: (usize, usize))
    ensures
        held(order.push(more)) == held(order) + more.1,
{
    assert(order.push(more).drop_last() =~= order);
}

proof fn held_first(order: Seq<(usize, usize)>)
    requires
        order.len() > 0,
    ensures
        held(order) == order[0].1 + held(order.skip(1)),
        held(order.skip(1)) >= 0,
    decreases order.len(),
{
    if order.len() == 1 {
        assert(order.drop_last() =~= order.skip(1));
    } else {
        held_first(order.drop_last());
        assert(order.drop_last().skip(1) =~= order.skip(1).drop_last());
    }
}

impl Resident {
    spec fn wf(self) -> bool {
        self.bytes == held(self.order@)
    }

    // verus-mirror:start resident_admit
    // prod: pub(super) fn admit(&mut self, chunk: usize, bytes: usize, budget: usize) -> Vec<usize> {
    // verus-begin
    fn admit(&mut self, chunk: usize, bytes: usize, budget: usize) -> (dropped: Vec<usize>)
        requires
            old(self).wf(),
            old(self).bytes + bytes <= usize::MAX,
        ensures
            final(self).wf(),
            final(self).order@.len() >= 1,
            final(self).order@.last() == (chunk, bytes),
            final(self).bytes <= budget || final(self).order@.len() == 1,
            dropped@.len() + final(self).order@.len() == old(self).order@.len() + 1,
            forall|k: int| 0 <= k < dropped@.len() ==> #[trigger] dropped@[k] == old(self).order@[k].0,
            forall|k: int| 0 <= k < final(self).order@.len() ==>
                #[trigger] final(self).order@[k] == old(self).order@.push((chunk, bytes))[dropped@.len() + k],
    {
        let ghost all = self.order@.push((chunk, bytes));
        proof { held_push(self.order@, (chunk, bytes)); }
    // verus-end
        self.order.push_back((chunk, bytes));
        self.bytes += bytes;
        let mut dropped = Vec::new();
        while self.bytes > budget && self.order.len() > 1
            // verus-begin
            invariant
                self.wf(),
                self.order@.len() >= 1,
                dropped@.len() + self.order@.len() == all.len(),
                self.order@ == all.skip(dropped@.len() as int),
                forall|k: int| 0 <= k < dropped@.len() ==> #[trigger] dropped@[k] == all[k].0,
            ensures
                self.bytes <= budget || self.order@.len() == 1,
            decreases self.order@.len(),
            // verus-end
        {
            proof { held_first(self.order@); } // verus
            let Some((old, size)) = self.order.pop_front() else {
                break;
            };
            self.bytes -= size;
            dropped.push(old);
        }
        dropped
    }
    // verus-mirror:end resident_admit
}

#[derive(Clone, Copy)]
struct Predictor {
    kind: u8,
}

#[derive(Clone, Copy)]
enum ByteOrder {
    Little,
    Big,
}

#[derive(Clone, Copy)]
enum Coded {
    Lzw(Predictor),
    PackBits,
}

struct Chunk {
    len: usize,
    row_samples: usize,
    chunk_spp: usize,
    bits: u32,
    format: u32,
    order: ByteOrder,
}

struct Whole {
    size: (u32, u32),
    spp: usize,
    storage: Storage,
    bits: u32,
    format: u32,
    order: ByteOrder,
}

#[verifier::external_body]
#[verifier::reject_recursive_types(R)]
struct Decoder<R> {
    reader: std::marker::PhantomData<R>,
}

impl<R> Decoder<R> {
    #[verifier::external_body]
    fn is_tiled(&mut self) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn chunk_dimensions(&self) -> (u32, u32) {
        unimplemented!()
    }

    #[verifier::external_body]
    fn offsets(&mut self, layout: Layout) -> Result<Vec<u64>, ()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn counts(&mut self, layout: Layout) -> Result<Vec<u64>, ()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn chunk_bytes(&mut self, offset: u64, size: usize) -> Result<Vec<u8>, ()> {
        unimplemented!()
    }
}

#[verifier::external_body]
fn decode_coded(bytes: &[u8], coded: Coded, chunk: Chunk) -> Result<Vec<f32>, ()> {
    unimplemented!()
}

#[verifier::external_body]
fn place(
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
) -> (result: Result<(), ()>)
    requires
        data_w <= u32::MAX,
        width <= u32::MAX,
        x0 <= u32::MAX,
        y0 + copy_h <= u32::MAX,
        copy_w > 0 ==> x0 + copy_w <= width,
    ensures
        final(dest)@.len() == old(dest)@.len(),
{
    unimplemented!()
}

// verus-mirror:start decode_coded_samples
// prod: pub(super) fn decode_coded_samples<R: Read + Seek>(
fn decode_coded_samples<R>( // verus
    decoder: &mut Decoder<R>,
    coded: Coded,
    image: &Whole,
// prod: ) -> Result<Vec<f32>, ()> {
// verus-begin
) -> (result: Result<Vec<f32>, ()>)
    ensures
        result matches Ok(values) ==> values@.len() == image.size.0 * image.size.1 * image.spp,
{
// verus-end
    // prod: let layout = if decoder.get_tag_u32(Tag::TileWidth).is_ok() {
    let layout = if decoder.is_tiled() { // verus
        Layout::Tiles
    } else {
        Layout::Strips
    };
    // prod: let (offset_tag, count_tag) = match layout {
    // prod: Layout::Tiles => (Tag::TileOffsets, Tag::TileByteCounts),
    // prod: Layout::Strips => (Tag::StripOffsets, Tag::StripByteCounts),
    // prod: };
    let tile = decoder.chunk_dimensions();
    let geo = Geometry::new(image.size, tile, layout, image.spp, image.storage)?;
    // prod: let offsets = decoder.get_tag_u64_vec(offset_tag).map_err(|_| ())?;
    // prod: let counts = decoder.get_tag_u64_vec(count_tag).map_err(|_| ())?;
    // verus-begin
    let offsets = decoder.offsets(layout)?;
    let counts = decoder.counts(layout)?;
    // verus-end
    if offsets.len() != counts.len() || offsets.len() != geo.chunk_count()? {
        return Err(());
    }
    let width = geo.width;
    let len = width
        .checked_mul(geo.height)
        // prod: .and_then(|pixels| pixels.checked_mul(geo.spp))
        // verus-begin
        .and_then(|pixels: usize| -> (all: Option<usize>)
            ensures all matches Some(count) ==> count == pixels * geo.spp,
            { pixels.checked_mul(geo.spp) })
        // verus-end
        .ok_or(())?;
    if len > 64 * 1024 * 1024 {
        return Err(());
    }
    let mut dest = vec![0.0_f32; len];
    // prod: for (index, (offset, count)) in offsets.into_iter().zip(counts).enumerate() {
    // verus-begin
    proof { geo.sized(); }
    for (index, (offset, count)) in it: offsets.into_iter().zip(counts).enumerate()
        invariant
            geo.wf(),
            geo.storage == image.storage,
            geo.per_plane > 0,
            geo.across > 0,
            width == geo.width,
            geo.layout == layout,
            dest@.len() == geo.width * geo.height * geo.spp,
            forall|j: int| 0 <= j < it.seq().len() ==> (#[trigger] it.seq()[j]).0 == j,
    {
        proof {
            assert(it.seq()[it.index()].0 == it.index());
            lemma_fundamental_div_mod(index as int, geo.per_plane as int);
            geo.sized();
            geo.in_plane(index as int % geo.per_plane as int);
            geo.a_chunk_fits(index as int % geo.per_plane as int);
        }
    // verus-end
        let plane = index / geo.per_plane;
        let tile_index = index % geo.per_plane;
        let (valid_w, valid_h) = geo.data_dims(tile_index);
        let x0 = (tile_index % geo.across) * geo.tile_w;
        let y0 = (tile_index / geo.across) * geo.tile_h;
        let size = usize::try_from(count).map_err(|_| ())?;
        // prod: let bytes = chunk_bytes(decoder.inner(), offset, size)?;
        let bytes = decoder.chunk_bytes(offset, size)?; // verus
        let chunk = Chunk {
            len: geo.expected_len(tile_index),
            row_samples: geo.tile_w * geo.chunk_spp,
            chunk_spp: geo.chunk_spp,
            bits: image.bits,
            format: image.format,
            order: image.order,
        };
        let values = decode_coded(&bytes, coded, chunk)?;
        place(
            &mut dest,
            width,
            geo.spp,
            image.storage,
            plane,
            x0,
            y0,
            geo.tile_w,
            valid_w,
            valid_h,
            &values,
        )?;
    }
    Ok(dest)
}
// verus-mirror:end decode_coded_samples

} // verus!

fn main() {}
