//! The dictionary of a group: the segments of its pages that hold the byte strings most pages
//! share, the most useful last (short distances are cheaper).

use std::collections::HashSet;

const WORD: usize = 6;
const SEGMENT: usize = 96;
const SLOTS: usize = 1 << 20;

fn slot(word: &[u8]) -> usize {
    let mut key = [0u8; 8];
    key[..WORD].copy_from_slice(word);
    (u64::from_le_bytes(key).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 44) as usize
}

/// At most `size` bytes; none when the pages share nothing.
pub fn build(pages: &[&[u8]], size: usize) -> Vec<u8> {
    let slots: Vec<Vec<usize>> = pages
        .iter()
        .map(|page| page.windows(WORD).map(slot).collect())
        .collect();
    let mut shared = vec![0u32; SLOTS];
    for page in &slots {
        for &word in &page.iter().copied().collect::<HashSet<_>>() {
            shared[word] += 1;
        }
    }
    // A string of one page helps no other.
    shared
        .iter_mut()
        .for_each(|count| *count = count.saturating_sub(1));
    let mut chosen: Vec<&[u8]> = Vec::new();
    while (chosen.len() + 1) * SEGMENT <= size {
        let mut best = (0u32, 0, 0);
        for (index, page) in slots.iter().enumerate() {
            let words = SEGMENT + 1 - WORD;
            let mut score: u32 = page[..words].iter().map(|&word| shared[word]).sum();
            for at in 0..=page.len() - words {
                if at > 0 {
                    score = score + shared[page[at + words - 1]] - shared[page[at - 1]];
                }
                if score > best.0 {
                    best = (score, index, at);
                }
            }
        }
        let (score, index, at) = best;
        if score == 0 {
            break;
        }
        chosen.push(&pages[index][at..at + SEGMENT]);
        for &word in &slots[index][at..at + SEGMENT + 1 - WORD] {
            shared[word] = 0;
        }
    }
    chosen.reverse();
    chosen.concat()
}
