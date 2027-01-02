//! The pages of the embedded `proj.db`, compressed in `data/proj.pages` by `tools/proj-db/pack`,
//! whose documentation describes the format.
//!
//! The pages of one b-tree share a dictionary and a Huffman code. A [`Group`] holds both ready for
//! use: a page then costs the copy of the decoder and its own bytes, about half of what a
//! self-contained stream costs, and the file is a quarter smaller.
//!
//! On Linux the streams are read with `pread` from the executable file: a page read through the
//! mapping would count in the resident set of the process. Elsewhere, or when the file cannot be
//! checked, they are read in place.

#[cfg(target_os = "linux")]
use std::fs::File;
#[cfg(target_os = "linux")]
use std::io::Read;
#[cfg(target_os = "linux")]
use std::os::unix::fs::{FileExt, MetadataExt};
use std::sync::{Mutex, PoisonError};

use miniz_oxide::inflate::core::inflate_flags::{
    TINFL_FLAG_HAS_MORE_INPUT, TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF,
};
use miniz_oxide::inflate::core::{decompress, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;

const MAGIC: &[u8; 4] = b"PRJ2";
// verus-mirror:start pages_sizes
const HEADER: usize = 32;
/// Page size, the only one the packer writes.
const PAGE: usize = 4096;
// verus-mirror:end pages_sizes
/// The longest dictionary, `DICTIONARY` of the packer.
const DICTIONARY: usize = 8192;
/// The longest stream of a page or a group, `STREAM` of the packer.
const STREAM: usize = 5120;
/// Groups kept ready, about 22 KiB each. The queries of a creation go back and forth between the
/// tables of a join and their indexes.
const READY: usize = 8;

/// `data/proj.pages`, parsed from its header. The streams come from the executable file when
/// `file` is set, else from `bytes`.
pub(crate) struct Pages {
    bytes: &'static [u8],
    #[cfg(target_os = "linux")]
    file: Option<(File, u64)>,
    count: usize,
    groups: usize,
    len: usize,
    triggers: usize,
    /// The groups last used, the most recent at the end. A reader takes one out while it decodes,
    /// so the lock is not held meanwhile.
    ready: Mutex<Vec<Group>>,
}

/// What the pages of one b-tree share.
struct Group {
    id: usize,
    /// The decoder after the block header of the group: it holds the Huffman tables.
    decoder: Box<DecompressorOxide>,
    /// The dictionary, then the page being decoded.
    window: Box<[u8]>,
    dictionary: usize,
}

impl Pages {
    pub(crate) fn parse(bytes: &'static [u8]) -> Option<Self> {
        let pages = Self::in_place(bytes)?;
        #[cfg(target_os = "linux")]
        let pages = Self {
            file: locate(bytes),
            ..pages
        };
        Some(pages)
    }

    fn in_place(bytes: &'static [u8]) -> Option<Self> {
        let number = |at: usize| usize::try_from(read_u32(bytes, at)?).ok();
        let long = |at: usize| {
            let raw = bytes.get(at..at + 8)?;
            usize::try_from(u64::from_le_bytes(raw.try_into().ok()?)).ok()
        };
        let pages = Self {
            bytes,
            #[cfg(target_os = "linux")]
            file: None,
            count: number(8)?,
            groups: number(12)?,
            len: long(16)?,
            triggers: long(24)?,
            ready: Mutex::new(Vec::new()),
        };
        let valid = bytes.get(..4)? == MAGIC
            && number(4)? == PAGE
            && pages.count.checked_mul(PAGE)? == pages.len
            && bytes.len() >= pages.data();
        valid.then_some(pages)
    }

    /// Length of the database.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Fill `out` with the bytes of the database from `offset` on.
    // verus-mirror:start pages_read
    pub(crate) fn read(&self, mut offset: usize, mut out: &mut [u8]) -> Option<()> {
        while !out.is_empty() {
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
            out = rest;
        }
        Some(())
    }
    // verus-mirror:end pages_read

    /// The whole database.
    pub(crate) fn whole(&self) -> Option<Vec<u8>> {
        let mut image = vec![0; self.len];
        self.read(0, &mut image)?;
        Some(image)
    }

    /// The `CREATE TRIGGER` statements left out of the database.
    // verus-mirror:start pages_triggers
    pub(crate) fn triggers(&self) -> Option<String> {
        let (_, from, to) = self.entry(self.count + 2 * self.groups)?;
        let mut text = vec![0; self.triggers];
        inflate_whole(self.bytes.get(from..to)?, &mut text)?;
        String::from_utf8(text).ok()
    }
    // verus-mirror:end pages_triggers

    /// Decompress page `index` into `out`, one page long.
    fn decode(&self, index: usize, out: &mut [u8]) -> Option<()> {
        if index >= self.count {
            return None;
        }
        let (id, from, to) = self.entry(index)?;
        let mut group = match self.take(id) {
            Some(group) => group,
            None => self.group(id)?,
        };
        let mut scratch = [0; STREAM];
        let decoded = group.decode(self.stream(from, to, &mut scratch)?, index, out);
        self.give_back(group);
        decoded
    }

    fn take(&self, id: usize) -> Option<Group> {
        let mut ready = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        let at = ready.iter().rposition(|group| group.id == id)?;
        Some(ready.remove(at))
    }

    fn give_back(&self, group: Group) {
        let mut ready = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        if ready.iter().any(|other| other.id == group.id) {
            return;
        }
        if ready.len() == READY {
            ready.remove(0);
        }
        ready.push(group);
    }

    fn group(&self, id: usize) -> Option<Group> {
        // verus-mirror:start pages_group
        if id >= self.groups {
            return None;
        }
        let mut scratch = [0; STREAM];
        let (_, from, to) = self.entry(self.count + 2 * id + 1)?;
        let mut window = vec![0; DICTIONARY + PAGE];
        let dictionary = inflate(
            &mut DecompressorOxide::new(),
            self.stream(from, to, &mut scratch)?,
            &mut window,
            0,
        )?;
        window.truncate(dictionary + PAGE);

        let (_, from, to) = self.entry(self.count + 2 * id)?;
        let mut decoder = Box::<DecompressorOxide>::default();
        let header = self.stream(from, to, &mut scratch)?;
        // verus-mirror:end pages_group
        let flags = TINFL_FLAG_HAS_MORE_INPUT | TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
        let (status, read, written) =
            decompress(&mut decoder, header, &mut window, dictionary, flags);
        let ready = status == TINFLStatus::NeedsMoreInput && read == header.len() && written == 0;
        ready.then(|| Group {
            id,
            decoder,
            window: window.into_boxed_slice(),
            dictionary,
        })
    }

    /// Entry `index` of the table: a group, and the range of the stream in `bytes`.
    // verus-mirror:start pages_entry
    fn entry(&self, index: usize) -> Option<(usize, usize, usize)> {
        let entry = |index: usize| {
            let raw = usize::try_from(read_u32(self.bytes, HEADER + 4 * index)?).ok()?;
            Some((raw >> 24, self.data() + (raw & 0x00FF_FFFF)))
        };
        let ((group, from), (_, to)) = (entry(index)?, entry(index + 1)?);
        Some((group, from, to))
    }
    // verus-mirror:end pages_entry

    /// The first stream, after the table.
    // verus-mirror:start pages_data
    fn data(&self) -> usize {
        HEADER + 4 * (self.count + 2 * self.groups + 2)
    }
    // verus-mirror:end pages_data

    /// `bytes[from..to]`, read from the executable file when there is one.
    fn stream<'a>(&self, from: usize, to: usize, scratch: &'a mut [u8]) -> Option<&'a [u8]> {
        #[cfg(target_os = "linux")]
        if let Some((file, base)) = &self.file {
            let buffer = scratch.get_mut(..to.checked_sub(from)?)?;
            file.read_exact_at(buffer, base + u64::try_from(from).ok()?)
                .ok()?;
            return Some(buffer);
        }
        let _ = scratch;
        self.bytes.get(from..to)
    }
}

impl Group {
    /// Decompress the page whose body is `body` into `out`.
    fn decode(&mut self, body: &[u8], index: usize, out: &mut [u8]) -> Option<()> {
        let mut decoder = DecompressorOxide::clone(&self.decoder);
        let written = inflate(&mut decoder, body, &mut self.window, self.dictionary)?;
        let page = self.window.get(self.dictionary..)?;
        if written != page.len() || written != out.len() {
            return None;
        }
        out.copy_from_slice(page);
        unfilter(index, page, out)
    }
}

/// The cell pointers of a b-tree page, stored as the sizes they imply: `btree::filter` of the
/// packer is the inverse. `out` is a copy of `page`.
// verus-mirror:start unfilter
fn unfilter(index: usize, page: &[u8], out: &mut [u8]) -> Option<()> {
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

/// Decompress the end of a stream into `out[from..]`; the bytes before are its dictionary.
fn inflate(
    decoder: &mut DecompressorOxide,
    stream: &[u8],
    out: &mut [u8],
    from: usize,
) -> Option<usize> {
    let flags = TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    let (status, _, written) = decompress(decoder, stream, out, from, flags);
    (status == TINFLStatus::Done).then_some(written)
}

fn inflate_whole(stream: &[u8], out: &mut [u8]) -> Option<()> {
    let written = inflate(&mut DecompressorOxide::new(), stream, out, 0)?;
    (written == out.len()).then_some(())
}

// verus-mirror:start pages_read_u32
fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let raw = bytes.get(at..at + 4)?;
    Some(u32::from_le_bytes(raw.try_into().ok()?))
}
// verus-mirror:end pages_read_u32

#[cfg(target_os = "linux")]
/// The file mapped under `bytes`, and the offset of `bytes[0]` in it. The first and last page
/// are read back and compared, so a binary replaced on disk is not trusted.
fn locate(bytes: &'static [u8]) -> Option<(File, u64)> {
    #[expect(
        clippy::as_conversions,
        reason = "the address of a static, compared to /proc/self/maps"
    )]
    let start = bytes.as_ptr() as usize;
    let end = start.checked_add(bytes.len())?;
    let maps = {
        let mut text = String::with_capacity(1 << 16);
        File::open("/proc/self/maps")
            .ok()?
            .read_to_string(&mut text)
            .ok()?;
        text
    };
    let (path, offset, inode) = maps.lines().find_map(|line| {
        let mut fields = line.splitn(6, ' ');
        let (from, to) = fields.next()?.split_once('-')?;
        let from = usize::from_str_radix(from, 16).ok()?;
        let to = usize::from_str_radix(to, 16).ok()?;
        if from > start || end > to {
            return None;
        }
        let _perms = fields.next()?;
        let file_offset = u64::from_str_radix(fields.next()?, 16).ok()?;
        let _dev = fields.next()?;
        let inode: u64 = fields.next()?.parse().ok()?;
        let path = fields.next()?.trim_start();
        Some((
            path.to_owned(),
            file_offset + u64::try_from(start - from).ok()?,
            inode,
        ))
    })?;
    if inode == 0 || !path.starts_with('/') || path.ends_with(" (deleted)") {
        return None;
    }
    let file = File::open(path).ok()?;
    if file.metadata().ok()?.ino() != inode {
        return None;
    }
    // verus-mirror:start pages_whole_file
    let len = u64::try_from(bytes.len()).ok()?;
    let page = bytes.len().min(4096);
    let mut buffer = vec![0u8; page];
    let first = file.read_exact_at(&mut buffer, offset).is_ok() && buffer == bytes[..page];
    let tail = len - u64::try_from(page).ok()?;
    let last = file.read_exact_at(&mut buffer, offset + tail).is_ok()
        && buffer == bytes[bytes.len() - page..];
    (first && last).then_some((file, offset))
    // verus-mirror:end pages_whole_file
}

#[cfg(kani)]
#[path = "../formal/kani/projdb_pages.rs"]
mod kani_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    const DATABASE: &[u8] = include_bytes!("../data/proj.db");
    const TRIGGERS: &str = include_str!("../data/proj-triggers.sql");
    const PACKED: &[u8] = include_bytes!("../data/proj.pages");

    #[test]
    fn unpacks_to_the_database_and_its_triggers() {
        let pages = Pages::parse(PACKED).expect("parse");
        assert_eq!(pages.len(), DATABASE.len());
        assert!(pages.whole().expect("whole") == DATABASE);
        assert_eq!(pages.triggers().expect("triggers"), TRIGGERS);
    }

    #[test]
    fn reads_any_range() {
        let pages = Pages::parse(PACKED).expect("parse");
        for (offset, len) in [(0, 100), (24, 16), (4090, 20), (8192, 4096), (5000, 12_000)] {
            let mut out = vec![0; len];
            pages.read(offset, &mut out).expect("read");
            assert_eq!(
                out,
                DATABASE[offset..offset + len],
                "{len} bytes at {offset}"
            );
        }
        assert!(pages.read(DATABASE.len(), &mut [0]).is_none());
    }

    #[test]
    fn refuses_a_damaged_file() {
        let damaged = |change: fn(&mut Vec<u8>)| -> &'static [u8] {
            let mut bytes = PACKED.to_vec();
            change(&mut bytes);
            bytes.leak()
        };
        assert!(Pages::parse(&PACKED[..20]).is_none());
        assert!(Pages::parse(&PACKED[..1000]).is_none());
        assert!(Pages::parse(damaged(|bytes| bytes[0] = 0)).is_none());
        let cut = Pages::parse(damaged(|bytes| bytes.truncate(1 << 20))).expect("parse");
        assert!(cut.whole().is_none());
        assert!(cut.triggers().is_none());
    }
}
