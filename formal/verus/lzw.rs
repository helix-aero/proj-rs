use vstd::prelude::*;

verus! {

#[verifier::external_body]
proof fn bytes_fit_in_memory(bytes: &Vec<u8>)
    ensures
        bytes@.len() <= isize::MAX,
{
}

// verus-mirror:start lzw
const CLEAR: u16 = 256;
const END: u16 = 257;
const FIRST: usize = 258;
const TABLE: usize = 4096;
// verus-mirror:end lzw

// verus-mirror:start lzw_codes
struct Codes<'a> {
    bytes: &'a [u8],
    bit: usize,
}

impl Codes<'_> {
    // verus-begin
    spec fn wf(self) -> bool {
        self.bit <= 8 * self.bytes@.len() && 8 * self.bytes@.len() + 16 <= usize::MAX
    }

    spec fn left(self) -> int {
        8 * self.bytes@.len() - self.bit
    }
    // verus-end

    // prod: fn read(&mut self, width: u32) -> Option<u16> {
    // verus-begin
    fn read(&mut self, width: u32) -> (result: Option<u16>)
        requires
            old(self).wf(),
            1 <= width <= 12,
        ensures
            final(self).wf(),
            final(self).bytes == old(self).bytes,
            result matches Some(value) ==> value < TABLE && final(self).bit == old(self).bit + width,
            final(self).bit >= old(self).bit,
            result is None <==> old(self).bit + width > 8 * old(self).bytes@.len(),
    {
    // verus-end
        let end = self.bit + usize::try_from(width).ok()?;
        if end > self.bytes.len() * 8 {
            return None;
        }
        let mut value = 0u16;
        proof { vstd::arithmetic::power2::lemma2_to64(); } // verus
        // prod: for _ in 0..width {
        // verus-begin
        for _ in it: 0..width
            invariant
                self.wf(),
                self.bytes == old(self).bytes,
                self.bit == old(self).bit + it.index(),
                it.seq().len() == width <= 12,
                end == old(self).bit + width <= 8 * self.bytes@.len(),
                value < vstd::arithmetic::power2::pow2(it.index() as nat),
        {
        // verus-end
            let byte = self.bytes[self.bit / 8];
            let bit = (byte >> (7 - self.bit % 8)) & 1;
            // verus-begin
            proof {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::arithmetic::power2::lemma_pow2_unfold((it.index() + 1) as nat);
                if it.index() < 11 {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(it.index() as nat, 11);
                }
                let shifted = byte >> (7 - self.bit % 8);
                assert((shifted & 1) <= 1) by (bit_vector);
                assert(forall|v: u16, b: u16| v < 0x800 && b <= 1 ==> #[trigger] ((v << 1) | b) <= 2 * v + 1)
                    by (bit_vector);
            }
            // verus-end
            value = (value << 1) | u16::from(bit);
            self.bit += 1;
        }
        Some(value)
    }
}
// verus-mirror:end lzw_codes

// verus-mirror:start lzw_table
struct Table {
    prefix: Vec<u16>,
    last: Vec<u8>,
    first: Vec<u8>,
    len: Vec<usize>,
    next: usize,
}

impl Table {
    // verus-begin
    spec fn wf(self) -> bool {
        &&& self.prefix@.len() == TABLE
        &&& self.last@.len() == TABLE
        &&& self.first@.len() == TABLE
        &&& self.len@.len() == TABLE
        &&& FIRST <= self.next <= TABLE
        &&& forall|k: int| 0 <= k < TABLE ==> #[trigger] self.prefix@[k] < TABLE
        &&& forall|k: int| 0 <= k < TABLE ==> 1 <= #[trigger] self.len@[k] <= k + 1
    }
    // verus-end

    // prod: fn new() -> Self {
    // verus-begin
    fn new() -> (result: Self)
        ensures
            result.wf(),
            result.next == FIRST,
    {
    // verus-end
        // Entries from 256 on are written when they are added, before any code reads them.
        let last: Vec<u8> = (0..TABLE)
            .map(|index| u8::try_from(index % 256).unwrap_or_default())
            .collect();
        Self {
            prefix: vec![0; TABLE],
            first: last.clone(),
            last,
            len: vec![1; TABLE],
            next: FIRST,
        }
    }

    fn add(&mut self, prefix: u16, byte: u8)
        // verus-begin
        requires
            old(self).wf(),
            prefix < old(self).next < TABLE,
        ensures
            final(self).wf(),
            final(self).next == old(self).next + 1,
        // verus-end
    {
        let index = self.next;
        let before = usize::from(prefix);
        self.prefix[index] = prefix;
        self.last[index] = byte;
        self.first[index] = self.first[before];
        self.len[index] = self.len[before] + 1;
        self.next += 1;
    }

    fn emit(&self, code: u16, out: &mut Vec<u8>)
        // verus-begin
        requires
            self.wf(),
            code < TABLE,
            old(out)@.len() + TABLE <= usize::MAX,
        ensures
            old(out)@.len() < final(out)@.len() <= old(out)@.len() + TABLE,
            final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        // verus-end
    {
        let len = self.len[usize::from(code)];
        let start = out.len();
        out.resize(start + len, 0);
        let mut current = usize::from(code);
        // prod: for slot in out[start..].iter_mut().rev() {
        // verus-begin
        for slot in out.as_mut_slice()[start..].iter_mut().rev()
            invariant self.wf(), current < TABLE,
        {
        // verus-end
            *slot = self.last[current];
            current = usize::from(self.prefix[current]);
        }
    }
}
// verus-mirror:end lzw_table

// verus-mirror:start lzw_decode
// prod: pub(crate) fn decode(input: &[u8], expected: usize) -> Result<Vec<u8>, ()> {
// verus-begin
pub(crate) fn decode(input: &[u8], expected: usize) -> (result: Result<Vec<u8>, ()>)
    requires
        8 * input@.len() + 16 <= usize::MAX,
    ensures
        result matches Ok(out) ==> out@.len() == expected,
{
// verus-end
    let mut codes = Codes {
        bytes: input,
        bit: 0,
    };
    let mut table = Table::new();
    let mut out = Vec::with_capacity(expected.min(input.len().saturating_mul(TABLE)));
    let mut width = 9;
    let mut previous: Option<u16> = None;
    while let Some(code) = codes.read(width)
        // verus-begin
        invariant
            codes.wf(),
            table.wf(),
            9 <= width <= 12,
            out@.len() <= expected + codes.bit,
            previous matches Some(prev) ==> prev < table.next && prev != CLEAR && prev != END,
        decreases codes.left(),
        // verus-end
    {
        if code == CLEAR {
            table.next = FIRST;
            width = 9;
            previous = None;
            continue;
        }
        if code == END {
            break;
        }
        let Some(prev) = previous else {
            let byte = u8::try_from(code).map_err(|_| ())?;
            out.push(byte);
            previous = Some(code);
            continue;
        };
        let known = usize::from(code) < table.next;
        if !known && (usize::from(code) != table.next || table.next >= TABLE) {
            return Err(());
        }
        let first = table.first[usize::from(if known { code } else { prev })];
        if table.next < TABLE {
            table.add(prev, first);
            if table.next + 1 >= 1 << width && width < 12 {
                width += 1;
            }
        }
        proof { bytes_fit_in_memory(&out); } // verus
        table.emit(code, &mut out);
        if out.len() > expected {
            return Err(());
        }
        previous = Some(code);
    }
    if out.len() == expected {
        Ok(out)
    } else {
        Err(())
    }
}
// verus-mirror:end lzw_decode

} // verus!

fn main() {}
