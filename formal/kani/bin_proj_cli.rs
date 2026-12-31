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
