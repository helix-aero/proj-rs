use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTryFromSliceError(std::array::TryFromSliceError);

pub assume_specification[ <u16>::from_be_bytes ](bytes: [u8; 2]) -> u16
;

pub assume_specification[ <u16>::to_be_bytes ](value: u16) -> [u8; 2]
;

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks_mut ](slice: &mut [T]) -> (parts: (
    &mut [[T; N]],
    &mut [T],
))
    requires
        N > 0,
    ensures
        final(slice)@.len() == old(slice)@.len(),
;

// verus-mirror:start pages_sizes
const HEADER: usize = 32;
/// Page size, the only one the packer writes.
const PAGE: usize = 4096;
// verus-mirror:end pages_sizes

struct Pages {
    bytes: &'static [u8],
    count: usize,
    groups: usize,
}

uninterp spec fn page(pages: Pages, index: int) -> Seq<u8>;

spec fn image(pages: Pages, at: int) -> u8 {
    page(pages, at / 4096)[at % 4096]
}

impl Pages {
    spec fn wf(self) -> bool {
        self.first() + 0x100_0000 <= usize::MAX
    }

    spec fn first(self) -> int {
        HEADER + 4 * (self.count + 2 * self.groups + 2)
    }

    #[verifier::external_body]
    fn decode(&self, index: usize, out: &mut [u8]) -> (result: Option<()>)
        requires
            old(out)@.len() == PAGE,
        ensures
            final(out)@.len() == old(out)@.len(),
            result is Some ==> index < self.count && final(out)@ == page(*self, index as int),
    {
        unimplemented!()
    }

    // verus-mirror:start pages_read
    // prod: pub(crate) fn read(&self, mut offset: usize, mut out: &mut [u8]) -> Option<()> {
    // verus-begin
    pub(crate) fn read(&self, mut offset: usize, mut out: &mut [u8]) -> (result: Option<()>)
        requires
            self.count * PAGE <= usize::MAX,
        ensures
            result is Some ==> final(out)@.len() == old(out)@.len(),
            result is Some ==> forall|i: int|
                0 <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == image(*self, offset + i),
            result is Some && old(out)@.len() > 0 ==> offset + old(out)@.len() <= self.count * PAGE,
    {
        let ghost start = offset;
        let ghost whole = out@.len();
        let ghost end = final(out)@;
        let ghost mut done: Seq<u8> = Seq::empty();
    // verus-end
        while !out.is_empty()
            // verus-begin
            invariant
                self.count * PAGE <= usize::MAX,
                offset == start + done.len(),
                done.len() + out@.len() == whole,
                end == done + final(out)@,
                forall|i: int| 0 <= i < done.len() ==> #[trigger] done[i] == image(*self, start + i),
                done.len() > 0 ==> offset <= self.count * PAGE,
            decreases out@.len(),
            // verus-end
        {
            let (index, inside) = (offset / PAGE, offset % PAGE);
            let take = (PAGE - inside).min(out.len());
            let (head, rest) = out.split_at_mut(take);
            if take == PAGE {
                self.decode(index, head)?;
            } else {
                let mut page = [0; PAGE];
                self.decode(index, &mut page)?;
                head.copy_from_slice(&page[inside..inside + take]);
            }
            offset += take;
            // verus-begin
            proof {
                let before = done;
                done = done + head@;
                assert forall|i: int| 0 <= i < done.len() implies #[trigger] done[i] == image(*self, start + i) by {
                    if i < before.len() {
                        assert(done[i] == before[i]);
                    } else {
                        let k = i - before.len();
                        assert(done[i] == head@[k]);
                        assert((start + i) / 4096 == index);
                    }
                }
            }
            // verus-end
            out = rest;
        }
        Some(())
    }
// verus-mirror:end pages_read

    // verus-mirror:start pages_entry
    // prod: fn entry(&self, index: usize) -> Option<(usize, usize, usize)> {
    // verus-begin
    fn entry(&self, index: usize) -> (result: Option<(usize, usize, usize)>)
        requires
            self.wf(),
            index <= self.count + 2 * self.groups,
        ensures
            result matches Some((group, from, to)) ==> group < 256 && self.first() <= from < self.first() + 0x100_0000
                && self.first() <= to < self.first() + 0x100_0000,
    {
    // verus-end
        // prod: let entry = |index: usize| {
        // verus-begin
        let entry = |index: usize| -> (found: Option<(usize, usize)>)
            requires
                self.wf(),
                index <= self.count + 2 * self.groups + 1,
            ensures
                found matches Some((group, at)) ==> group < 256 && self.first() <= at < self.first() + 0x100_0000,
        {
        // verus-end
            let raw = usize::try_from(read_u32(self.bytes, HEADER + 4 * index)?).ok()?;
            // verus-begin
            assert(raw <= 0xFFFF_FFFFusize ==> raw >> 24 < 256) by (bit_vector);
            assert(raw & 0x00FF_FFFF <= 0x00FF_FFFF) by (bit_vector);
            // verus-end
            Some((raw >> 24, self.data() + (raw & 0x00FF_FFFF)))
        };
        let ((group, from), (_, to)) = (entry(index)?, entry(index + 1)?);
        Some((group, from, to))
    }
// verus-mirror:end pages_entry

    // verus-mirror:start pages_data
    // prod: fn data(&self) -> usize {
    // verus-begin
    fn data(&self) -> (result: usize)
        requires
            self.wf(),
        ensures
            result == self.first(),
    {
    // verus-end
        HEADER + 4 * (self.count + 2 * self.groups + 2)
    }
// verus-mirror:end pages_data
}

// verus-mirror:start unfilter
fn unfilter(index: usize, page: &[u8], out: &mut [u8]) -> Option<()>
    // verus-begin
    requires
        page@.len() == PAGE,
        old(out)@.len() == PAGE,
    ensures
        final(out)@.len() == PAGE,
    // verus-end
{
    let start = if index == 0 { 100 } else { 0 };
    let array = match page[start] {
        2 | 5 => start + 12,
        10 | 13 => start + 8,
        _ => return Some(()),
    };
    let cells = usize::from(u16::from_be_bytes([page[start + 3], page[start + 4]]));
    let sizes = page.get(array..array + 2 * cells)?;
    let (high, low) = sizes.split_at(cells);
    let mut pointer = u16::try_from(PAGE).ok()?;
    let (pointers, _) = out[array..].as_chunks_mut::<2>();
    for (out, (&high, &low)) in pointers.iter_mut().zip(high.iter().zip(low)) {
        pointer = pointer.wrapping_sub(u16::from_be_bytes([high, low]));
        *out = pointer.to_be_bytes();
    }
    Some(())
}
// verus-mirror:end unfilter

// verus-mirror:start pages_read_u32
fn read_u32(bytes: &[u8], at: usize) -> Option<u32>
    requires at + 4 <= usize::MAX, // verus
{
    let raw = bytes.get(at..at + 4)?;
    Some(u32::from_le_bytes(raw.try_into().ok()?))
}
// verus-mirror:end pages_read_u32

} // verus!

fn main() {}
