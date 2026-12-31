use super::*;

fn any_bits(data: &[u8]) -> Bits<'_> {
    Bits::new(data)
}

fn short(bytes: &[u8]) -> &[u8] {
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    &bytes[..len]
}

#[kani::proof]
#[kani::unwind(6)]
fn bits_are_pulled_in_order_and_never_past_the_end() {
    let data: [u8; 4] = kani::any();
    let data = short(&data);
    let mut bits = any_bits(data);
    let (first, second): (u32, u32) = (kani::any(), kani::any());
    kani::assume(first <= 16 && second <= 16);
    let mut whole = 0_u64;
    for (index, byte) in data.iter().enumerate() {
        whole |= u64::from(*byte) << (8 * index);
    }
    let room = 8 * data.len() as u32;
    let low = bits.pull(first);
    if first <= room {
        assert!(low.map(u64::from) == Some(whole & ((1 << first) - 1)));
        assert!(bits.bits < 8 && bits.pos <= data.len());
        let high = bits.pull(second);
        if first + second <= room {
            assert!(high.map(u64::from) == Some((whole >> first) & ((1 << second) - 1)));
        } else {
            assert!(high.is_none());
        }
        kani::cover!(first + second == 32 && high.is_some());
    } else {
        assert!(low.is_none());
    }
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(17)]
fn a_huffman_code_is_refused_or_holds_each_symbol_used() {
    let lengths: [u16; 4] = kani::any();
    let huff = construct(&lengths);
    if let Some(huff) = &huff {
        let used = lengths.iter().filter(|length| **length != 0).count();
        assert!(huff.symbol.len() == used);
        assert!(huff
            .symbol
            .iter()
            .all(|symbol| lengths[usize::from(*symbol)] != 0));
    }
    kani::cover!(huff.is_some_and(|huff| huff.symbol.len() == 4));
}

#[kani::proof]
#[kani::unwind(8)]
fn the_checksum_never_overflows_and_starts_at_one() {
    let data: [u8; 6] = kani::any();
    let data = short(&data);
    let sum = adler32(data);
    assert!(sum >> 16 < 65521 && sum & 0xFFFF < 65521);
    assert!(!data.is_empty() || sum == 1);
}
