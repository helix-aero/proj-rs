use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn next_line_reads_every_byte_and_ends() {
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
#[kani::unwind(9)]
fn a_binary_record_is_written_whole() {
    let bytes: [u8; 8] = kani::any();
    assert!(to_array(&bytes) == bytes);
}

#[kani::proof]
#[kani::unwind(7)]
fn the_whole_number_of_an_option_is_cut_inside_it() {
    let bytes: [u8; 4] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let value = atoi(text);
    assert!((-999..=9999).contains(&value));
    kani::cover!(value == -999);
}

fn any_number(_: &[u8]) -> (f64, usize) {
    (kani::any(), kani::any())
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(c_strtod, any_number)]
fn a_scale_is_a_finite_number_other_than_zero_every_f64() {
    let bytes: [u8; 4] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    if let Ok(scale) = scale_argument(text) {
        assert!(scale.is_finite() && scale != 0.0);
        kani::cover!(bytes[1] == b':');
    }
}
