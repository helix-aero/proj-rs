use super::*;

#[kani::proof]
#[kani::unwind(8)]
fn the_sums_of_any_order_up_to_five_stay_inside_their_coefficients() {
    let order: u32 = kani::any();
    let offset: u32 = kani::any();
    kani::assume(order <= 5 && offset <= 1);
    let ones = [1.0; 21];
    let count = real_count(order);
    let (x, y) = double_real_eval(order, &ones[..count], &ones[..count], 1.0, 1.0, offset);
    if offset == 0 {
        assert!(x == f64::from(count as u32) && y == x);
    }
    let line = single_real_eval(order, &ones[..count], 1.0, offset);
    assert!(offset == 1 || line == f64::from(order + 1));
    let _ = complex_eval(order, &ones[..complex_count(order)], 1.0, 1.0, offset);
    kani::cover!(order == 5 && offset == 1);
    kani::cover!(order == 0 && offset == 1);
}

#[kani::proof]
fn the_counts_of_every_accepted_degree_do_not_overflow() {
    let order: u32 = kani::any();
    kani::assume(order <= 10_000);
    let count = real_count(order);
    assert!(count >= order as usize + 1 && count <= 50_015_001);
    assert!(complex_count(order) <= 20_002);
}
