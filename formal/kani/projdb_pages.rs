use super::*;

const FILE: usize = 64;

fn any_file() -> &'static [u8] {
    let bytes: &'static [u8; FILE] = Box::leak(Box::new(kani::any()));
    let len: usize = kani::any();
    kani::assume(len <= FILE);
    &bytes[..len]
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(6)]
fn a_header_is_refused_or_leaves_room_for_its_table() {
    let bytes = any_file();
    let Some(pages) = Pages::in_place(bytes) else {
        return;
    };
    assert!(bytes.starts_with(MAGIC));
    assert!(pages.len() == pages.count * PAGE);
    assert!(HEADER + 4 * (pages.count + 2 * pages.groups + 2) <= bytes.len());
    kani::cover!(pages.count == 2 && pages.groups == 1);
    let index: usize = kani::any();
    if index <= pages.count + 2 * pages.groups {
        let entry = pages.entry(index);
        assert!(entry.is_some());
        let Some((group, from, to)) = entry else {
            return;
        };
        assert!(group < 256 && from >= pages.data() && to >= pages.data());
        let mut scratch = [0; 1];
        if let Some(stream) = pages.stream(from, to, &mut scratch) {
            assert!(from + stream.len() == to && to <= bytes.len());
        }
    }
}

fn pointers_rebuilt<const N: usize>(index: usize, start: usize) {
    let page: [u8; N] = kani::any();
    let mut out = page;
    let answer = unfilter(index, &page, &mut out);
    let kind = page[start];
    let array = start + if kind == 2 || kind == 5 { 12 } else { 8 };
    let cells = usize::from(u16::from_be_bytes([page[start + 3], page[start + 4]]));
    if matches!(kind, 2 | 5 | 10 | 13) {
        assert!(answer.is_some() == (array + 2 * cells <= N));
        if answer.is_some() && cells == 2 {
            let first = u16::from_be_bytes([page[array], page[array + 2]]);
            assert!(out[array..array + 2] == 4096_u16.wrapping_sub(first).to_be_bytes());
        }
    } else {
        assert!(answer.is_some());
    }
    let place: usize = kani::any();
    kani::assume(place < array);
    assert!(out[place] == page[place]);
    kani::cover!(answer.is_some() && cells == 3 && kind == 5);
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(8)]
fn the_cell_pointers_of_a_page_are_rebuilt_inside_the_page() {
    let index: usize = kani::any();
    kani::assume(index > 0);
    pointers_rebuilt::<20>(index, 0);
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(8)]
fn the_cell_pointers_of_the_first_page_start_after_the_file_header() {
    pointers_rebuilt::<120>(0, 100);
}

#[kani::proof]
#[kani::unwind(6)]
fn a_word_is_read_inside_the_bytes_or_not_at_all() {
    let bytes: [u8; 6] = kani::any();
    let at: usize = kani::any();
    kani::assume(at <= 1 << 40);
    let number = read_u32(&bytes, at);
    assert!(number.is_some() == (at <= 2));
    if at == 2 {
        assert!(number == Some(u32::from_le_bytes([bytes[2], bytes[3], bytes[4], bytes[5]])));
    }
}
