use vstd::prelude::*;

verus! {

pub assume_specification[ <u32>::from_be_bytes ](bytes: [u8; 4]) -> u32
;

spec fn total(count: [u16; 16]) -> int {
    count[0] + count[1] + count[2] + count[3] + count[4] + count[5] + count[6] + count[7] + count[8] + count[9]
        + count[10] + count[11] + count[12] + count[13] + count[14] + count[15]
}

proof fn order_in_range()
    ensures
        forall|i: int| 0 <= i < 19 ==> #[trigger] ORDER[i] < 19,
{
}

proof fn tables_in_range()
    ensures
        forall|i: int| 0 <= i < 29 ==> #[trigger] LEN_EXTRA[i] <= 5,
        forall|i: int| 0 <= i < 30 ==> #[trigger] DIST_EXTRA[i] <= 13,
{
}

// verus-mirror:start inflate
const MAX_BITS: usize = 15;
const MAX_OUT: usize = 32 * 1024 * 1024;

struct Huff {
    count: [u16; MAX_BITS + 1],
    symbol: Vec<u16>,
}

fn construct(lengths: &[u16]) -> Option<Huff> {
    let mut count = [0u16; MAX_BITS + 1];
    // prod: for &length in lengths {
    // verus-begin
    for &length in it: lengths
        invariant
            total(count) == it.index(),
            it.seq().len() == lengths@.len(),
            forall|k: int| 0 <= k < lengths@.len() ==> *(#[trigger] it.seq()[k]) == lengths@[k],
            forall|k: int| 0 <= k < it.index() ==> #[trigger] lengths@[k] <= 15,
    {
    // verus-end
        if usize::from(length) > MAX_BITS {
            return None;
        }
        let ghost held = count; // verus
        count[usize::from(length)] = count[usize::from(length)].checked_add(1)?;
        assert(count@ =~= held@.update(length as int, (held[length as int] + 1) as u16)); // verus
    }
    if usize::from(count[0]) == lengths.len() {
        return Some(Huff {
            count,
            symbol: Vec::new(),
        });
    }
    let mut left = 1i32;
    proof { vstd::arithmetic::power2::lemma2_to64(); } // verus
    for len in 1..=MAX_BITS
        // verus-begin
        invariant
            0 <= left <= 65536,
            len <= 16,
            len == 1 ==> left <= 1,
            left <= vstd::arithmetic::power2::pow2((len - 1) as nat),
        // verus-end
    {
        // verus-begin
        proof {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_unfold(len as nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases((len - 1) as nat, 15);
            assert(0 <= left <= 65536 ==> left << 1 == 2 * left) by (bit_vector);
        }
        // verus-end
        left <<= 1;
        left -= i32::from(count[len]);
        if left < 0 {
            return None;
        }
    }
    let mut offs = [0usize; MAX_BITS + 1];
    for len in 1..MAX_BITS
        // verus-begin
        invariant
            forall|k: int| 0 <= k <= len ==> 0 <= #[trigger] offs[k] <= 65535 * k,
        // verus-end
    {
        assert(offs[len as int] <= 65535 * len); // verus
        offs[len + 1] = offs[len] + usize::from(count[len]);
    }
    let mut symbol = vec![0u16; lengths.len() - usize::from(count[0])];
    // prod: for (index, &length) in lengths.iter().enumerate() {
    // verus-begin
    for (index, &length) in it: lengths.iter().enumerate()
        invariant
            it.seq().len() == lengths@.len() <= 16 * 65535,
            forall|k: int| 0 <= k < lengths@.len() ==> #[trigger] it.seq()[k] == (k as usize, &lengths@[k]),
            forall|k: int| 0 <= k < lengths@.len() ==> #[trigger] lengths@[k] <= 15,
            forall|k: int| 0 <= k < 16 ==> #[trigger] offs[k] <= 16 * 65535 + it.index(),
    {
    // verus-end
        if length != 0 {
            let slot = offs[usize::from(length)];
            offs[usize::from(length)] = slot + 1;
            let code = u16::try_from(index).ok()?;
            *symbol.get_mut(slot)? = code;
        }
    }
    Some(Huff { count, symbol })
}

struct Bits<'a> {
    data: &'a [u8],
    pos: usize,
    acc: u32,
    bits: u32,
}

impl<'a> Bits<'a> {
    // verus-begin
    spec fn wf(self) -> bool {
        self.pos <= self.data@.len() && self.bits < 8
    }

    spec fn left(self) -> int {
        8 * (self.data@.len() - self.pos) + self.bits
    }

    spec fn after(self, old: Self) -> bool {
        self.wf() && self.data == old.data && self.pos >= old.pos
    }
    // verus-end

    fn new(data: &'a [u8]) -> (result: Self) // verus
        // prod: fn new(data: &'a [u8]) -> Self {
    // verus-begin
        ensures
            result.wf(),
            result.data == data,
            result.pos == 0,
    {
    // verus-end
        Self {
            data,
            pos: 0,
            acc: 0,
            bits: 0,
        }
    }

    // prod: fn pull(&mut self, n: u32) -> Option<u32> {
    // verus-begin
    fn pull(&mut self, n: u32) -> (result: Option<u32>)
        requires
            old(self).wf(),
            n <= 16,
        ensures
            result is Some ==> final(self).after(*old(self)) && final(self).left() == old(self).left() - n
                && result->0 <= 65535 && result->0 < (1u32 << n),
    {
    // verus-end
        while self.bits < n
            // verus-begin
            invariant
                self.pos <= self.data@.len(),
                self.data == old(self).data,
                self.pos >= old(self).pos,
                self.left() == old(self).left(),
                n <= 16,
                self.bits < n + 8,
                n <= old(self).bits ==> self.bits == old(self).bits,
                old(self).bits < 8,
                self.bits < 8 || self.bits < n + 8,
            decreases n + 8 - self.bits,
            // verus-end
        {
            let byte = *self.data.get(self.pos)?;
            assert(self.pos < self.data.len()); // verus
            self.pos += 1;
            self.acc |= u32::from(byte) << self.bits;
            self.bits += 8;
        }
        assert(n <= 16 ==> 1 <= (1u32 << n) <= 65536) by (bit_vector); // verus
        let mask = if n == 32 { u32::MAX } else { (1_u32 << n) - 1 };
        let out = self.acc & mask;
        assert(forall|a: u32, b: u32| #[trigger] (a & b) <= b) by (bit_vector); // verus
        self.acc >>= n;
        self.bits -= n;
        Some(out)
    }

    // prod: fn decode(&mut self, huff: &Huff) -> Option<u16> {
    // verus-begin
    fn decode(&mut self, huff: &Huff) -> (result: Option<u16>)
        requires
            old(self).wf(),
        ensures
            result is Some ==> final(self).after(*old(self)) && final(self).left() < old(self).left(),
    {
    // verus-end
        let mut code = 0u32;
        let mut first = 0u32;
        let mut index = 0usize;
        proof { vstd::arithmetic::power2::lemma2_to64(); } // verus
        for len in 1..=MAX_BITS
            // verus-begin
            invariant
                self.after(*old(self)),
                self.left() <= old(self).left(),
                len > 1 ==> self.left() < old(self).left(),
                first <= code <= vstd::arithmetic::power2::pow2(len as nat) - 2,
                index <= 65535 * len,
            // verus-end
        {
            // verus-begin
            proof {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::arithmetic::power2::lemma_pow2_unfold((len + 1) as nat);
                if len < 15 {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(len as nat, 15);
                }
            }
            let ghost held = code;
            // verus-end
            code |= self.pull(1)?;
            // verus-begin
            assert(1u32 << 1 == 2) by (bit_vector);
            assert(forall|bit: u32| bit < 2 && held < 0x1000_0000 ==> held <= #[trigger] (held | bit) <= held + 1)
                by (bit_vector);
            // verus-end
            let count = u32::from(huff.count[len]);
            if code < first + count {
                let slot = index + usize::try_from(code - first).ok()?;
                return huff.symbol.get(slot).copied();
            }
            index += usize::try_from(count).ok()?;
            // verus-begin
            assert(first + count <= code < 0x10000);
            assert(forall|v: u32| v < 0x10000 ==> #[trigger] (v << 1) == 2 * v) by (bit_vector);
            // verus-end
            first = (first + count) << 1;
            code <<= 1;
        }
        None
    }
}

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

fn fixed_pair() -> Option<(Huff, Huff)> {
    let mut lit = vec![0u16; 288];
    for (index, slot) in lit.iter_mut().enumerate() {
        *slot = match index {
            0..=143 => 8,
            144..=255 => 9,
            256..=279 => 7,
            _ => 8,
        };
    }
    let dist = vec![5u16; 30];
    Some((construct(&lit)?, construct(&dist)?))
}

// prod: fn dynamic_pair(bits: &mut Bits<'_>) -> Option<(Huff, Huff)> {
// verus-begin
fn dynamic_pair(bits: &mut Bits<'_>) -> (result: Option<(Huff, Huff)>)
    requires
        old(bits).wf(),
    ensures
        result is Some ==> final(bits).after(*old(bits)) && final(bits).left() <= old(bits).left(),
{
// verus-end
    let n_lit = usize::try_from(bits.pull(5)? + 257).ok()?;
    let n_dist = usize::try_from(bits.pull(5)? + 1).ok()?;
    let n_code = usize::try_from(bits.pull(4)? + 4).ok()?;
    if n_lit > 286 || n_dist > 30 || n_code > 19 {
        return None;
    }
    let mut code_len = [0u16; 19];
    for index in 0..n_code
        // verus-begin
        invariant
            bits.after(*old(bits)),
            bits.left() <= old(bits).left(),
            n_code <= 19,
        // verus-end
    {
        proof { order_in_range(); } // verus
        code_len[ORDER[index]] = u16::try_from(bits.pull(3)?).ok()?;
    }
    let coder = construct(&code_len)?;
    let mut lengths = vec![0u16; n_lit + n_dist];
    let mut index = 0usize;
    while index < lengths.len()
        // verus-begin
        invariant
            bits.after(*old(bits)),
            bits.left() <= old(bits).left(),
            lengths@.len() == n_lit + n_dist,
        decreases bits.left(),
        // verus-end
    {
        assert(bits.left() >= 0); // verus
        let symbol = bits.decode(&coder)?;
        match symbol {
            0..=15 => {
                lengths[index] = symbol;
                index += 1;
            }
            16 => {
                if index == 0 {
                    return None;
                }
                let run = usize::try_from(bits.pull(2)? + 3).ok()?;
                let previous = lengths[index - 1];
                for _ in 0..run
                    invariant index <= lengths@.len(), lengths@.len() == n_lit + n_dist, // verus
                {
                    *lengths.get_mut(index)? = previous;
                    assert(index < lengths.len()); // verus
                    index += 1;
                }
            }
            17 => {
                let run = usize::try_from(bits.pull(3)? + 3).ok()?;
                index = index.checked_add(run)?;
            }
            18 => {
                let run = usize::try_from(bits.pull(7)? + 11).ok()?;
                index = index.checked_add(run)?;
            }
            _ => return None,
        }
    }
    if index != lengths.len() {
        return None;
    }
    Some((construct(&lengths[..n_lit])?, construct(&lengths[n_lit..])?))
}

// prod: fn inflate_codes(bits: &mut Bits<'_>, lit: &Huff, dist: &Huff, out: &mut Vec<u8>) -> Option<()> {
// verus-begin
fn inflate_codes(bits: &mut Bits<'_>, lit: &Huff, dist: &Huff, out: &mut Vec<u8>) -> (result: Option<()>)
    requires
        old(bits).wf(),
    ensures
        result is Some ==> final(bits).after(*old(bits)) && final(bits).left() < old(bits).left(),
        result is Some ==> final(out)@.len() <= old(out)@.len() || final(out)@.len() <= MAX_OUT,
        final(out)@.len() <= old(out)@.len() + 1 || final(out)@.len() <= MAX_OUT + 1,
{
// verus-end
    loop
        // verus-begin
        invariant
            bits.after(*old(bits)),
            bits.left() <= old(bits).left(),
            out@.len() <= old(out)@.len() || out@.len() <= MAX_OUT,
        decreases bits.left(),
        // verus-end
    {
        proof { tables_in_range(); } // verus
        let symbol = usize::from(bits.decode(lit)?);
        if symbol < 256 {
            out.push(u8::try_from(symbol).ok()?);
        } else if symbol == 256 {
            return Some(());
        } else {
            let length_index = symbol - 257;
            let base = *LEN_BASE.get(length_index)?;
            let extra = *LEN_EXTRA.get(length_index)?;
            let length = usize::from(base) + usize::try_from(bits.pull(u32::from(extra))?).ok()?;
            let dist_symbol = usize::from(bits.decode(dist)?);
            let base = *DIST_BASE.get(dist_symbol)?;
            let extra = *DIST_EXTRA.get(dist_symbol)?;
            let distance =
                usize::from(base) + usize::try_from(bits.pull(u32::from(extra))?).ok()?;
            if distance == 0 || distance > out.len() {
                return None;
            }
            for _ in 0..length
                // verus-begin
                invariant
                    0 < distance <= out@.len(),
                    out@.len() <= old(out)@.len() || out@.len() <= MAX_OUT,
                // verus-end
            {
                let source = out.len() - distance;
                let byte = *out.get(source)?;
                out.push(byte);
                if out.len() > MAX_OUT {
                    return None;
                }
            }
        }
        if out.len() > MAX_OUT {
            return None;
        }
    }
}

/// The bytes of the blocks and where the stream goes on after them.
// prod: fn inflate_blocks(data: &[u8]) -> Option<(Vec<u8>, usize)> {
// verus-begin
fn inflate_blocks(data: &[u8]) -> (result: Option<(Vec<u8>, usize)>)
    ensures
        result matches Some((out, used)) ==> used <= data@.len() && out@.len() <= MAX_OUT + used,
{
// verus-end
    let mut bits = Bits::new(data);
    let mut out = Vec::new();
    let (fixed_lit, fixed_dist) = fixed_pair()?;
    loop
        // verus-begin
        invariant
            bits.wf(),
            bits.data == data,
            out@.len() <= MAX_OUT + bits.pos,
        decreases bits.left(),
        // verus-end
    {
        let last = bits.pull(1)?;
        let kind = bits.pull(2)?;
        match kind {
            0 => {
                let leftover = bits.bits % 8;
                if leftover != 0 {
                    bits.pull(leftover)?;
                }
                let len = bits.pull(16)?;
                let nlen = bits.pull(16)?;
                if len ^ 0xffff != nlen {
                    return None;
                }
                let start = bits.pos;
                let count = usize::try_from(len).ok()?;
                let end = start.checked_add(count)?;
                out.extend_from_slice(data.get(start..end)?);
                bits.pos = end;
                bits.acc = 0;
                bits.bits = 0;
            }
            1 => inflate_codes(&mut bits, &fixed_lit, &fixed_dist, &mut out)?,
            2 => {
                let (lit, dist) = dynamic_pair(&mut bits)?;
                inflate_codes(&mut bits, &lit, &dist, &mut out)?;
            }
            _ => return None,
        }
        if last == 1 {
            return Some((out, bits.pos));
        }
    }
}

/// Checksum of RFC 1950, section 8.2.
fn adler32(data: &[u8]) -> u32 {
    let mut low = 1u32;
    let mut high = 0u32;
    for &byte in data
        invariant low < 65521, high < 65521, // verus
    {
        low = (low + u32::from(byte)) % 65521;
        high = (high + low) % 65521;
    }
    high * 65536 + low
}

// verus-mirror:end inflate

/// Inflate a zlib stream (RFC 1950), as stored by GeoTIFF compression 8.
// verus-mirror:start zlib_decode
// prod: pub(super) fn zlib_decode(data: &[u8]) -> Option<Vec<u8>> {
// verus-begin
fn zlib_decode(data: &[u8]) -> (result: Option<Vec<u8>>)
    ensures
        result matches Some(out) ==> data@.len() >= 6 && out@.len() <= MAX_OUT + data@.len() - 6,
{
// verus-end
    if data.len() < 6 {
        return None;
    }
    let cmf = u16::from(data[0]);
    let flg = u16::from(data[1]);
    if (cmf * 256 + flg) % 31 != 0 || cmf & 0x0f != 8 || flg & 0x20 != 0 {
        return None;
    }
    let (out, used) = inflate_blocks(&data[2..])?;
    let start = used.checked_add(2)?;
    let stored = data.get(start..start.checked_add(4)?)?;
    let sum = u32::from_be_bytes([stored[0], stored[1], stored[2], stored[3]]);
    (sum == adler32(&out)).then_some(out)
}
// verus-mirror:end zlib_decode

} // verus!

fn main() {}
