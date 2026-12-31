use super::*;

#[kani::proof]
fn a_cell_index_is_the_truncation_or_the_end_of_the_range() {
    let value: f64 = kani::any();
    let index = trunc_i32(value);
    if value.abs() < 2_147_483_648.0 {
        assert!((value - f64::from(index)).abs() < 1.0);
    } else if value > 0.0 {
        assert!(index == i32::MAX);
    } else if value < 0.0 {
        assert!(index == i32::MIN);
    } else {
        assert!(index == 0);
    }
}
