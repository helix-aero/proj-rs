use super::*;

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn units_of_a_measure_compare_the_same_in_both_orders_every_f64() {
    let left = UnitOfMeasure::new("", kani::any(), UnitKind::Linear);
    let right = UnitOfMeasure::new("", kani::any(), UnitKind::Linear);
    assert!(same_measure_unit(&left, &right) == same_measure_unit(&right, &left));
    kani::cover!(same_measure_unit(&left, &right) && left.factor != right.factor);
}
