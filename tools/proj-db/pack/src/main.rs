//! Packs `data/proj.db` and `data/proj-triggers.sql` into `data/proj.pages`, the file that proj-rs
//! embeds and that `src/projdb_pages.rs` reads one page at a time.
//!
//! The pages of a b-tree look alike, so they share a dictionary and a Huffman code: each page
//! stays readable on its own, without paying for its own tables. Every stream is raw deflate.
//! Little endian:
//!
//! - magic `PRJ2`, u32 page size, u32 page count, u32 group count, u64 database length, u64 length
//!   of the triggers;
//! - a table of u32, one per stream and one for the end: the offset of the stream after the table
//!   in the low 24 bits, the group of a page in the high 8;
//! - the streams: the body of every page, then a block header and a dictionary per group, then the
//!   triggers. A page is the header of its group followed by its body, after the dictionary, and
//!   goes through `btree::filter` first.
//!
//! Usage: `pack-pages <proj.db> <proj-triggers.sql> <proj.pages>`.

mod btree;
mod deflate;
mod dictionary;

use deflate::{Code, Counts, Token};
use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const PAGE: usize = 4096;
/// `DICTIONARY` of `src/projdb_pages.rs`.
const DICTIONARY: usize = 8192;
/// The longest stream of a page or a group, `STREAM` of `src/projdb_pages.rs`.
const STREAM: usize = 5120;
/// Bytes of dictionary a page of a group is worth: a small group gets a small one.
const DICTIONARY_PER_PAGE: usize = 512;
/// Parses of a sample, then of every page: each one starts from the code of the one before.
const SAMPLED_ROUNDS: usize = 3;
const FULL_ROUNDS: usize = 2;
const SAMPLE: usize = 24;

struct Packed {
    header: Vec<u8>,
    dictionary: Vec<u8>,
    bodies: Vec<Vec<u8>>,
}

/// The code of `texts` and their tokens, each text starting after `prefix` bytes of dictionary.
fn fit(texts: &[Vec<u8>], prefix: usize) -> (Code, Vec<Vec<Token>>) {
    let mut code = Counts::flat().code();
    let sampled = std::iter::repeat_n((texts.len() / SAMPLE).max(1), SAMPLED_ROUNDS);
    for step in sampled.chain(std::iter::repeat_n(1, FULL_ROUNDS - 1)) {
        let mut counts = Counts::default();
        for text in texts.iter().step_by(step) {
            counts.add(&code.parse(text, prefix));
        }
        if step > 1 {
            counts.smooth();
        }
        code = counts.code();
    }
    let tokens = texts.iter().map(|text| code.parse(text, prefix)).collect();
    (code, tokens)
}

/// One text on its own: header and body in one stream.
fn stream(text: &[u8]) -> Vec<u8> {
    let (code, tokens) = fit(&[text.to_vec()], 0);
    [code.header(), code.body(&tokens[0])].concat()
}

fn pack_group(pages: &[Vec<u8>]) -> Packed {
    let views: Vec<&[u8]> = pages.iter().map(Vec::as_slice).collect();
    let size = DICTIONARY.min(pages.len() * DICTIONARY_PER_PAGE);
    let dictionary = dictionary::build(&views, size);
    let texts: Vec<Vec<u8>> = pages
        .iter()
        .map(|page| [&dictionary[..], page].concat())
        .collect();
    let (code, tokens) = fit(&texts, dictionary.len());
    Packed {
        header: code.header(),
        dictionary: stream(&dictionary),
        bodies: tokens.iter().map(|tokens| code.body(tokens)).collect(),
    }
}

/// The groups packed on every core, in the order of `groups`.
fn pack_groups(groups: &[Vec<Vec<u8>>]) -> Vec<Packed> {
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::new());
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                while let Some((index, group)) = {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    groups.get(index).map(|group| (index, group))
                } {
                    let packed = pack_group(group);
                    done.lock()
                        .expect("no thread panicked")
                        .push((index, packed));
                }
            });
        }
    });
    let mut done = done.into_inner().expect("no thread panicked");
    done.sort_by_key(|(index, _)| *index);
    done.into_iter().map(|(_, packed)| packed).collect()
}

fn pack(database: &[u8], triggers: &[u8]) -> Result<Vec<u8>, Box<dyn Error>> {
    let pages: Vec<&[u8]> = database.chunks(PAGE).collect();
    if pages.len() * PAGE != database.len() || database[16..18] != (PAGE as u16).to_be_bytes() {
        return Err("the database does not have pages of 4096 bytes".into());
    }
    let members = btree::groups(&pages);
    let texts: Vec<Vec<Vec<u8>>> = members
        .iter()
        .map(|group| group.iter().map(|&i| btree::filter(i, pages[i])).collect())
        .collect();
    let mut streams = vec![(0, Vec::new()); pages.len()];
    let mut shared = Vec::new();
    for (group, packed) in pack_groups(&texts).into_iter().enumerate() {
        for (&page, body) in members[group].iter().zip(packed.bodies) {
            streams[page] = (group, body);
        }
        shared.extend([(0, packed.header), (0, packed.dictionary)]);
    }
    streams.append(&mut shared);
    if streams.iter().any(|(_, stream)| stream.len() > STREAM) {
        return Err("a page does not compress to the longest stream".into());
    }
    streams.push((0, stream(triggers)));

    let mut out = b"PRJ2".to_vec();
    for number in [PAGE, pages.len(), members.len()] {
        out.extend(u32::try_from(number)?.to_le_bytes());
    }
    for number in [database.len(), triggers.len()] {
        out.extend(u64::try_from(number)?.to_le_bytes());
    }
    let mut offset = 0;
    for (group, stream) in streams.iter().chain([&(0, Vec::new())]) {
        if offset >> 24 != 0 {
            return Err("the streams do not fit in 24-bit offsets".into());
        }
        let entry = u32::from(u8::try_from(*group)?) << 24 | u32::try_from(offset)?;
        out.extend(entry.to_le_bytes());
        offset += stream.len();
    }
    out.extend(streams.iter().flat_map(|(_, stream)| stream));
    Ok(out)
}

fn main() -> Result<(), Box<dyn Error>> {
    let paths: Vec<String> = std::env::args().skip(1).collect();
    let [database, triggers, target] = &paths[..] else {
        return Err("usage: pack-pages <proj.db> <proj-triggers.sql> <proj.pages>".into());
    };
    let (database, triggers) = (std::fs::read(database)?, std::fs::read(triggers)?);
    let packed = pack(&database, &triggers)?;
    std::fs::write(target, &packed)?;
    println!(
        "{} bytes of pages and {} of triggers -> {} bytes",
        database.len(),
        triggers.len(),
        packed.len()
    );
    Ok(())
}
