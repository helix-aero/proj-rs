use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn a_geod_line_reads_every_byte_and_ends() {
    let input: [u8; 4] = kani::any();
    let mut pos: usize = kani::any();
    let before = pos;
    let line = next_line(&input, &mut pos);
    match &line {
        None => assert!(before >= 4 && pos == before),
        Some(line) => {
            assert!(before < pos && pos <= 4);
            assert!(line.last() == Some(&b'\n'));
            for (index, &byte) in line.iter().enumerate() {
                assert!(byte == input.get(before + index).copied().unwrap_or(b'\n'));
                assert!(byte != b'\n' || index + 1 == line.len());
            }
        }
    }
    kani::cover!(line.as_ref().is_some_and(|line| line.len() == 5));
}

#[kani::proof]
fn an_azimuth_is_brought_within_a_half_turn() {
    let azimuth: f64 = kani::any();
    kani::assume(azimuth.abs() <= 100.0);
    let near = adjlon(azimuth);
    assert!(near.abs() < PI + 1e-12);
    kani::cover!(azimuth > 99.0);
}

#[kani::proof]
#[kani::unwind(7)]
fn the_whole_number_of_a_geod_option_is_cut_inside_it() {
    let bytes: [u8; 4] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let value = integer(Some(text));
    assert!((-999..=9999).contains(&value));
    kani::cover!(value == 9999);
}
