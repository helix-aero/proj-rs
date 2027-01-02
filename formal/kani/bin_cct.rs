use super::*;

#[kani::proof]
#[kani::unwind(4)]
fn a_column_is_the_end_of_its_line() {
    let bytes: [u8; 2] = kani::any();
    let Ok(line) = std::str::from_utf8(&bytes) else {
        return;
    };
    let number: usize = kani::any();
    kani::assume(number <= 2);
    let rest = column(line, number);
    assert!(rest.len() <= line.len());
    kani::cover!(number == 1 && rest.len() == 1);
}

#[kani::proof]
#[kani::unwind(4)]
fn a_column_past_the_line_is_empty_at_once() {
    assert!(column("1 2", usize::MAX).is_empty());
}
