use super::*;

#[kani::proof]
#[kani::solver(cadical)]
#[kani::unwind(3)]
fn an_ntv1_header_without_its_records_is_refused_whatever_it_says() {
    let mut bytes: [u8; HEADER] = kani::any();
    bytes[8..12].copy_from_slice(&12_i32.to_be_bytes());
    kani::assume(read_f64(&bytes[88..96]).is_finite() && read_f64(&bytes[104..112]).is_finite());
    assert!(load(&bytes).is_err());
}

#[kani::proof]
#[kani::unwind(17)]
fn an_ntv1_mark_is_looked_for_inside_the_file() {
    let bytes: [u8; 168] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let known = is_ntv1(&bytes[..len]);
    assert!(!known || len >= 160);
    kani::cover!(known);
}
