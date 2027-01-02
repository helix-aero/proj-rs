use super::*;

#[kani::proof]
fn a_cell_of_a_finite_value_is_in_the_grid() {
    let (value, origin, scale): (f64, f64, f64) = kani::any();
    kani::assume(value.is_finite() && origin.abs() <= EXTENT_LIMIT);
    kani::assume(scale.is_finite() && scale >= 0.0);
    let column = cell(value, origin, scale, COLUMNS_F);
    let row = cell(value, origin, scale, ROWS_F);
    assert!(column < COLUMNS && row < ROWS);
    kani::cover!(column == COLUMNS - 1);
}

#[kani::proof]
fn a_cell_never_goes_back_when_the_value_grows() {
    let (low, high): (f64, f64) = kani::any();
    kani::assume(low <= high);
    let scale = scale(-180.0, 180.0, COLUMNS_F);
    let first = cell(low, -180.0, scale, COLUMNS_F);
    let last = cell(high, -180.0, scale, COLUMNS_F);
    assert!(first <= last);
    kani::cover!(first < last);
}

#[kani::proof]
fn a_cell_is_in_the_grid_whatever_the_box_every_f64() {
    let column = cell(kani::any(), kani::any(), kani::any(), COLUMNS_F);
    let row = cell(kani::any(), kani::any(), kani::any(), ROWS_F);
    assert!(column < COLUMNS && row < ROWS);
}
