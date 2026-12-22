//! What the packer knows of the SQLite file format: which pages belong to one b-tree, and where a
//! page keeps its cell pointers.

use std::collections::BTreeMap;
use std::ops::Range;

/// A b-tree with fewer pages than this shares a group with the other small ones.
const SMALL: usize = 32;

fn be16(page: &[u8], at: usize) -> usize {
    usize::from(u16::from_be_bytes([page[at], page[at + 1]]))
}

fn child(page: &[u8], at: usize) -> usize {
    let number = u32::from_be_bytes([page[at], page[at + 1], page[at + 2], page[at + 3]]);
    number as usize - 1
}

/// The b-tree header follows the 100 bytes of the database header in the first page.
fn header(index: usize) -> usize {
    if index == 0 {
        100
    } else {
        0
    }
}

/// The cell pointer array of a b-tree page, `None` for another page.
fn cell_pointers(index: usize, page: &[u8]) -> Option<Range<usize>> {
    let start = header(index);
    let array = match page[start] {
        2 | 5 => start + 12,
        10 | 13 => start + 8,
        _ => return None,
    };
    let end = array + 2 * be16(page, start + 3);
    (end <= page.len()).then_some(array..end)
}

/// The page with its cell pointers replaced by the sizes they imply, high bytes then low bytes:
/// cells fill a page from its end, so a pointer is the one before it less the size of its cell.
/// `unfilter` of `src/projdb_pages.rs` is the inverse.
pub fn filter(index: usize, page: &[u8]) -> Vec<u8> {
    let mut out = page.to_vec();
    let Some(array) = cell_pointers(index, page) else {
        return out;
    };
    let cells = array.len() / 2;
    let mut before = page.len();
    for cell in 0..cells {
        let pointer = be16(page, array.start + 2 * cell);
        let [high, low] = (before.wrapping_sub(pointer) as u16).to_be_bytes();
        out[array.start + cell] = high;
        out[array.start + cells + cell] = low;
        before = pointer;
    }
    out
}

/// The pages of each b-tree, the small ones together.
pub fn groups(pages: &[&[u8]]) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..pages.len()).collect();
    for (index, page) in pages.iter().enumerate() {
        let start = header(index);
        if !matches!(page[start], 2 | 5) {
            continue;
        }
        parent[child(page, start + 8)] = index;
        for pointer in cell_pointers(index, page).unwrap_or(0..0).step_by(2) {
            parent[child(page, be16(page, pointer))] = index;
        }
    }
    let mut trees = BTreeMap::<usize, Vec<usize>>::new();
    for index in 0..pages.len() {
        let mut root = index;
        while parent[root] != root {
            root = parent[root];
        }
        trees.entry(root).or_default().push(index);
    }
    let (mut groups, small): (Vec<_>, Vec<_>) =
        trees.into_values().partition(|tree| tree.len() >= SMALL);
    groups.push(small.concat());
    groups
}
