//! A deflate encoder for many small pages that share one dictionary and one Huffman code.
//!
//! The dynamic block header (RFC 1951, 3.2.7) of a group is written once and padded to a whole
//! number of bytes, so a page stream is that header followed by the body of the page: plain
//! deflate for the decoder, which can keep the tables the header builds. The matches are chosen by the cost of the shared code (shortest path).

const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 258;
const LITERALS: usize = 286;
const DISTANCES: usize = 30;
const END: usize = 256;
/// One bit less than deflate allows: length 15 is the last of `CODE_ORDER`, and `Code::header` needs
/// to be able to list one length more than it uses.
const LONGEST: usize = 14;
const HASH: usize = 1 << 14;
/// Earlier positions tried for a match, nearest first.
const CANDIDATES: usize = 512;
/// The farthest match deflate can write.
const WINDOW: usize = 32_768;
const NONE: u32 = u32::MAX;
const LENGTH_BASE: [usize; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LENGTH_EXTRA: [u32; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const CODE_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

fn length_symbol(length: usize) -> usize {
    LENGTH_BASE.partition_point(|&base| base <= length) - 1
}

/// Symbol, extra bits and base of a distance.
fn distance_symbol(distance: usize) -> (usize, u32, usize) {
    if distance <= 4 {
        return (distance - 1, 0, distance);
    }
    let bits = (distance - 1).ilog2();
    let half = ((distance - 1) >> (bits - 1)) & 1;
    let base = ((2 + half) << (bits - 1)) + 1;
    (2 * bits as usize + half, bits - 1, base)
}

#[derive(Default)]
struct Bits {
    bytes: Vec<u8>,
    held: u64,
    count: u32,
}

impl Bits {
    fn put(&mut self, value: usize, count: u32) {
        self.held |= (value as u64) << self.count;
        self.count += count;
        while self.count >= 8 {
            self.bytes.push(self.held as u8);
            self.held >>= 8;
            self.count -= 8;
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if self.count > 0 {
            self.bytes.push(self.held as u8);
        }
        self.bytes
    }
}

/// Lengths of at most `limit` bits for the symbols in use (package-merge).
fn code_lengths(counts: &[u64], limit: usize) -> Vec<u8> {
    let mut used: Vec<(u64, Vec<usize>)> = (0..counts.len())
        .filter(|&symbol| counts[symbol] > 0)
        .map(|symbol| (counts[symbol], vec![symbol]))
        .collect();
    let mut lengths = vec![0u8; counts.len()];
    if used.len() < 2 {
        // A complete code has two symbols: a decoder may refuse a single one.
        let only = used.first().map_or(0, |(_, symbols)| symbols[0]);
        lengths[only] = 1;
        lengths[usize::from(only == 0)] = 1;
        return lengths;
    }
    used.sort();
    let mut level = used.clone();
    for _ in 1..limit {
        let mut merged = used.clone();
        for pair in level.as_chunks::<2>().0 {
            let symbols = [&pair[0].1[..], &pair[1].1[..]].concat();
            merged.push((pair[0].0 + pair[1].0, symbols));
        }
        merged.sort();
        level = merged;
    }
    for (_, symbols) in &level[..2 * used.len() - 2] {
        for &symbol in symbols {
            lengths[symbol] += 1;
        }
    }
    lengths
}

/// Canonical codes, with their bits in the order deflate writes them.
fn codes(lengths: &[u8]) -> Vec<(usize, u32)> {
    let mut next = [0u32; 17];
    for bits in 1..16 {
        let shorter = lengths
            .iter()
            .filter(|&&l| usize::from(l) == bits - 1 && l > 0);
        next[bits] = (next[bits - 1] + shorter.count() as u32) << 1;
    }
    lengths
        .iter()
        .map(|&length| {
            if length == 0 {
                return (0, 0);
            }
            let code = next[usize::from(length)];
            next[usize::from(length)] += 1;
            let reversed = code.reverse_bits() >> (32 - u32::from(length));
            (reversed as usize, u32::from(length))
        })
        .collect()
}

/// The Huffman code of a group.
pub struct Code {
    literal: Vec<u8>,
    distance: Vec<u8>,
}

/// How often each symbol of a group is used.
pub struct Counts {
    literal: Vec<u64>,
    distance: Vec<u64>,
}

impl Default for Counts {
    fn default() -> Self {
        Self {
            literal: vec![0; LITERALS],
            distance: vec![0; DISTANCES],
        }
    }
}

impl Counts {
    /// Every symbol once, so that the first parse can use them all.
    pub fn flat() -> Self {
        Self {
            literal: vec![1; LITERALS],
            distance: vec![1; DISTANCES],
        }
    }

    pub fn add(&mut self, tokens: &[Token]) {
        for token in tokens {
            match *token {
                Token::Literal(byte) => self.literal[usize::from(byte)] += 1,
                Token::Match { length, distance } => {
                    self.literal[257 + length_symbol(length)] += 1;
                    self.distance[distance_symbol(distance).0] += 1;
                }
            }
        }
        self.literal[END] += 1;
    }

    /// Gives a count to the symbols that a sample of the pages does not use.
    pub fn smooth(&mut self) {
        for count in self.literal.iter_mut().chain(&mut self.distance) {
            *count = *count * 8 + 1;
        }
    }

    pub fn code(&self) -> Code {
        Code {
            literal: code_lengths(&self.literal, LONGEST),
            distance: code_lengths(&self.distance, LONGEST),
        }
    }
}

#[derive(Clone, Copy)]
pub enum Token {
    Literal(u8),
    Match { length: usize, distance: usize },
}

impl Code {
    fn price(length: u8) -> u32 {
        if length == 0 {
            NONE / 4
        } else {
            u32::from(length)
        }
    }

    /// The tokens of `data[start..]` with the fewest bits, `data[..start]` being the dictionary.
    pub fn parse(&self, data: &[u8], start: usize) -> Vec<Token> {
        let end = data.len();
        let hash = |at: usize| {
            let key = u32::from_le_bytes([data[at], data[at + 1], data[at + 2], 0]);
            (key.wrapping_mul(0x9E37_79B1) >> 18) as usize
        };
        let (mut head, mut previous) = (vec![usize::MAX; HASH], vec![usize::MAX; end]);
        let mut cost = vec![NONE; end + 1 - start];
        let mut from = vec![(0usize, 0usize); end + 1 - start];
        let length_price: Vec<u32> = (0..=MAX_MATCH)
            .map(|length| {
                if length < MIN_MATCH {
                    return NONE / 4;
                }
                let symbol = length_symbol(length);
                Self::price(self.literal[257 + symbol]) + LENGTH_EXTRA[symbol]
            })
            .collect();
        cost[0] = 0;
        for at in 0..end {
            let candidates = if at + MIN_MATCH <= end {
                let slot = &mut head[hash(at)];
                previous[at] = *slot;
                *slot = at;
                previous[at]
            } else {
                usize::MAX
            };
            if at < start {
                continue;
            }
            let here = at - start;
            let so_far = cost[here];
            let literal = so_far + Self::price(self.literal[usize::from(data[at])]);
            if literal < cost[here + 1] {
                cost[here + 1] = literal;
                from[here + 1] = (1, 0);
            }
            let longest = MAX_MATCH.min(end - at);
            let mut best = [(NONE / 2, 0usize); MAX_MATCH + 1];
            let mut top = 0;
            let mut candidate = candidates;
            let mut tried = 0;
            while candidate != usize::MAX && at - candidate <= WINDOW && tried < CANDIDATES {
                tried += 1;
                // A farther match is worth it when it is longer.
                if top == longest {
                    break;
                }
                if data[candidate + top] != data[at + top] {
                    candidate = previous[candidate];
                    continue;
                }
                let same = data[candidate..]
                    .iter()
                    .zip(&data[at..at + longest])
                    .take_while(|(a, b)| a == b)
                    .count();
                if same >= MIN_MATCH {
                    let (symbol, extra, _) = distance_symbol(at - candidate);
                    let price = Self::price(self.distance[symbol]) + extra;
                    if price < best[same].0 {
                        best[same] = (price, at - candidate);
                    }
                    top = top.max(same);
                }
                candidate = previous[candidate];
            }
            let mut cheapest = (NONE / 2, 0);
            for length in (MIN_MATCH..=top).rev() {
                cheapest = cheapest.min(best[length]);
                let total = so_far + cheapest.0 + length_price[length];
                if total < cost[here + length] {
                    cost[here + length] = total;
                    from[here + length] = (length, cheapest.1);
                }
            }
        }
        let mut tokens = Vec::new();
        let mut at = end;
        while at > start {
            let (length, distance) = from[at - start];
            at -= length;
            tokens.push(if distance == 0 {
                Token::Literal(data[at])
            } else {
                Token::Match { length, distance }
            });
        }
        tokens.reverse();
        tokens
    }

    /// The body of a page, which starts on a byte boundary after [`Self::header`].
    pub fn body(&self, tokens: &[Token]) -> Vec<u8> {
        let (literal, distance) = (codes(&self.literal), codes(&self.distance));
        let mut bits = Bits::default();
        for token in tokens {
            match *token {
                Token::Literal(byte) => {
                    let (code, count) = literal[usize::from(byte)];
                    bits.put(code, count);
                }
                Token::Match {
                    length,
                    distance: far,
                } => {
                    let symbol = length_symbol(length);
                    let (code, count) = literal[257 + symbol];
                    bits.put(code, count);
                    bits.put(length - LENGTH_BASE[symbol], LENGTH_EXTRA[symbol]);
                    let (symbol, extra, base) = distance_symbol(far);
                    let (code, count) = distance[symbol];
                    bits.put(code, count);
                    bits.put(far - base, extra);
                }
            }
        }
        let (code, count) = literal[END];
        bits.put(code, count);
        bits.finish()
    }

    /// The header of the last, dynamic block of a stream, a whole number of bytes long: extra
    /// zero lengths of the length code (3 bits) and empty fixed blocks (10 bits) pad it.
    pub fn header(&self) -> Vec<u8> {
        let trim = |lengths: &[u8], least: usize| {
            lengths
                .iter()
                .rposition(|&l| l > 0)
                .map_or(least, |last| least.max(last + 1))
        };
        let (literals, distances) = (trim(&self.literal, 257), trim(&self.distance, 1));
        let all = [&self.literal[..literals], &self.distance[..distances]].concat();
        let runs = run_lengths(&all);
        let mut counts = vec![0u64; 19];
        for &(symbol, _, _) in &runs {
            counts[symbol] += 1;
        }
        let lengths = code_lengths(&counts, 7);
        let table = codes(&lengths);
        let least = CODE_ORDER
            .iter()
            .rposition(|&s| lengths[s] > 0)
            .map_or(4, |last| (last + 1).max(4));
        for padding in 0..8 {
            for listed in least..=19 {
                let mut bits = Bits::default();
                for _ in 0..padding {
                    bits.put(0b010, 3);
                    bits.put(0, 7);
                }
                bits.put(0b101, 3);
                bits.put(literals - 257, 5);
                bits.put(distances - 1, 5);
                bits.put(listed - 4, 4);
                for &symbol in &CODE_ORDER[..listed] {
                    bits.put(usize::from(lengths[symbol]), 3);
                }
                for &(symbol, extra, count) in &runs {
                    bits.put(table[symbol].0, table[symbol].1);
                    bits.put(extra, count);
                }
                if bits.count == 0 {
                    return bits.finish();
                }
            }
        }
        unreachable!("18 lengths at most are in use, so both parities can be padded")
    }
}

/// Code lengths as the symbols of the length code: `(symbol, extra bits, their count)`.
fn run_lengths(lengths: &[u8]) -> Vec<(usize, usize, u32)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < lengths.len() {
        let value = lengths[at];
        let run = lengths[at..].iter().take_while(|&&l| l == value).count();
        let mut left = run;
        if value == 0 {
            while left >= 11 {
                let take = left.min(138);
                out.push((18, take - 11, 7));
                left -= take;
            }
            if left >= 3 {
                out.push((17, left - 3, 3));
                left = 0;
            }
        } else {
            out.push((usize::from(value), 0, 0));
            left -= 1;
            while left >= 3 {
                let take = left.min(6);
                out.push((16, take - 3, 2));
                left -= take;
            }
        }
        out.extend(std::iter::repeat_n((usize::from(value), 0, 0), left));
        at += run;
    }
    out
}
