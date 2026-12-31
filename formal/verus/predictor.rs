use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ByteOrder {
    Little,
    Big,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Predictor {
    Plain,
    Horizontal,
    Float,
}

pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (copy: Vec<T>)
    ensures
        copy@.len() == slice@.len(),
;

proof fn fitted(len: int, start: int, step: int)
    requires
        0 < step,
        0 <= start <= len,
        start % step == 0,
        len % step == 0,
    ensures
        start < len ==> start + step <= len,
        (start + step) % step == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(start, step);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, step);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(start, step);
    let a = start / step;
    let b = len / step;
    if start < len {
        assert(a < b) by (nonlinear_arith) requires step * a < step * b, 0 < step;
        assert(step * a + step <= step * b) by (nonlinear_arith) requires a < b, 0 < step;
    }
}

// verus-mirror:start undo_predictor
pub(crate) fn undo_predictor(
    out: &mut [u8],
    row_bytes: usize,
    stride: usize,
    bits: u32,
    predictor: Predictor,
    order: ByteOrder,
) -> Result<(), ()>
    ensures final(out)@.len() == old(out)@.len(), // verus
{
    if predictor == Predictor::Plain {
        return Ok(());
    }
    if row_bytes == 0 || !out.len().is_multiple_of(row_bytes) || stride == 0 {
        return Err(());
    }
    let size = usize::try_from(bits / 8).map_err(|_| ())?;
    match predictor {
        Predictor::Plain => Ok(()),
        Predictor::Horizontal => {
            // prod: for row in out.chunks_exact_mut(row_bytes) {
            // verus-begin
            let mut start = 0;
            proof { fitted(out@.len() as int, 0, row_bytes as int); }
            while start < out.len()
                invariant
                    out@.len() == old(out)@.len(),
                    0 < row_bytes,
                    stride > 0,
                    start <= out@.len(),
                    start as int % row_bytes as int == 0,
                    out@.len() as int % row_bytes as int == 0,
                decreases out@.len() - start,
            {
                proof { fitted(out@.len() as int, start as int, row_bytes as int); }
                let row = &mut out[start..start + row_bytes];
                start += row_bytes;
            // verus-end
                undo_horizontal(row, stride, size, order)?;
            }
            Ok(())
        }
        Predictor::Float => {
            // prod: for row in out.chunks_exact_mut(row_bytes) {
            // verus-begin
            let mut start = 0;
            proof { fitted(out@.len() as int, 0, row_bytes as int); }
            while start < out.len()
                invariant
                    out@.len() == old(out)@.len(),
                    0 < row_bytes,
                    stride > 0,
                    start <= out@.len(),
                    start as int % row_bytes as int == 0,
                    out@.len() as int % row_bytes as int == 0,
                decreases out@.len() - start,
            {
                proof { fitted(out@.len() as int, start as int, row_bytes as int); }
                let row = &mut out[start..start + row_bytes];
                start += row_bytes;
            // verus-end
                undo_float(row, stride, size, order)?;
            }
            Ok(())
        }
    }
}
// verus-mirror:end undo_predictor

// verus-mirror:start undo_rows
fn undo_horizontal(row: &mut [u8], stride: usize, size: usize, order: ByteOrder) -> Result<(), ()>
    ensures final(row)@.len() == old(row)@.len(), // verus
{
    if !matches!(size, 2 | 4) || !row.len().is_multiple_of(size) {
        return Err(());
    }
    // verus-begin
    proof {
        assert(1u32 << 16usize == 65536) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(row@.len() as int, size as int);
        assert(row.len() == row@.len());
    }
    // verus-end
    let mask = if size == 4 {
        u32::MAX
    } else {
        (1u32 << (8 * size)) - 1
    };
    let count = row.len() / size;
    for index in stride..count
        // verus-begin
        invariant
            size == 2 || size == 4,
            row@.len() == old(row)@.len(),
            count as int * size as int <= row@.len() <= usize::MAX,
        // verus-end
    {
        // verus-begin
        assert((index + 1) * size <= count * size) by (nonlinear_arith) requires index < count;
        assert((index + 1) * size == index * size + size) by (nonlinear_arith);
        assert((index - stride) * size <= index * size) by (nonlinear_arith) requires stride <= index;
        assert(0 <= (index - stride) * size) by (nonlinear_arith) requires stride <= index;
        // verus-end
        let before = word(&row[(index - stride) * size..][..size], order);
        let current = word(&row[index * size..][..size], order);
        let sum = current.wrapping_add(before) & mask;
        put(&mut row[index * size..][..size], sum, order);
    }
    Ok(())
}
// verus-mirror:end undo_rows

// verus-mirror:start undo_float
fn undo_float(row: &mut [u8], stride: usize, size: usize, order: ByteOrder) -> Result<(), ()>
    ensures final(row)@.len() == old(row)@.len(), // verus
{
    if size == 0 || !row.len().is_multiple_of(size) {
        return Err(());
    }
    for index in stride..row.len()
        invariant row@.len() == old(row)@.len(), // verus
    {
        row[index] = row[index].wrapping_add(row[index - stride]);
    }
    let words = row.len() / size;
    // verus-begin
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(row@.len() as int, size as int);
        assert(size * words == words * size) by (nonlinear_arith);
        assert(row.len() == row@.len());
    }
    // verus-end
    let planes = row.to_vec();
    for index in 0..words
        // verus-begin
        invariant
            row@.len() == old(row)@.len() == planes@.len(),
            words * size == row@.len() <= usize::MAX,
        // verus-end
    {
        for byte in 0..size
            // verus-begin
            invariant
                row@.len() == old(row)@.len() == planes@.len(),
                words * size == row@.len() <= usize::MAX,
                index < words,
            // verus-end
        {
            let plane = match order {
                ByteOrder::Little => size - 1 - byte,
                ByteOrder::Big => byte,
            };
            // verus-begin
            proof {
                assert((index + 1) * size <= words * size) by (nonlinear_arith) requires index < words;
                assert((index + 1) * size == index * size + size) by (nonlinear_arith);
                assert((plane + 1) * words <= size * words) by (nonlinear_arith) requires plane < size;
                assert((plane + 1) * words == plane * words + words) by (nonlinear_arith);
                assert(size * words == words * size) by (nonlinear_arith);
                assert(0 <= index * size && 0 <= plane * words) by (nonlinear_arith);
                assert(plane * words + index < words * size);
            }
            // verus-end
            row[index * size + byte] = planes[plane * words + index];
        }
    }
    Ok(())
}

fn word(bytes: &[u8], order: ByteOrder) -> u32 {
    match order {
        ByteOrder::Little => bytes
            .iter()
            .rev()
            .fold(0, |acc, &byte| (acc << 8) | u32::from(byte)),
        ByteOrder::Big => bytes
            .iter()
            .fold(0, |acc, &byte| (acc << 8) | u32::from(byte)),
    }
}

fn put(bytes: &mut [u8], value: u32, order: ByteOrder)
    // verus-begin
    requires
        old(bytes)@.len() <= 4,
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
    // verus-end
{
    let len = bytes.len();
    for index in 0..len
        invariant bytes@.len() == old(bytes)@.len() == len <= 4, // verus
    {
        let shift = match order {
            ByteOrder::Little => 8 * index,
            ByteOrder::Big => 8 * (len - 1 - index),
        };
        bytes[index] = u8::try_from((value >> shift) & 0xFF).unwrap_or_default();
    }
}
// verus-mirror:end undo_float

} // verus!

fn main() {}
