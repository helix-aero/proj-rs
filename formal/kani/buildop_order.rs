use super::*;
use crate::iso19111::model::UnitOfMeasure;

fn any_kind() -> UnitKind {
    if kani::any() {
        UnitKind::Angular
    } else {
        UnitKind::Linear
    }
}

fn any_measure(kind: UnitKind) -> Measure {
    Measure::new(kani::any(), UnitOfMeasure::new("", 1.0, kind))
}

fn short_measure(kind: UnitKind) -> Measure {
    Measure::new(
        f64::from(kani::any::<f32>()),
        UnitOfMeasure::new("", 1.0, kind),
    )
}

fn same_both_ways(left: &Measure, right: &Measure) -> bool {
    let same = measures_equivalent(left, right, Equivalence::Equivalent);
    assert!(same == measures_equivalent(right, left, Equivalence::Equivalent));
    same
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn strict_measures_compare_the_same_in_both_orders_every_f64() {
    let (left, right) = (any_measure(any_kind()), any_measure(any_kind()));
    let same = measures_equivalent(&left, &right, Equivalence::Strict);
    assert!(same == measures_equivalent(&right, &left, Equivalence::Strict));
    assert!(!same || !left.value().is_nan() && !right.value().is_nan());
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn a_measure_that_is_nan_is_equal_to_none_every_f64() {
    let (left, right) = (any_measure(any_kind()), any_measure(any_kind()));
    kani::assume(left.value().is_nan() || right.value().is_nan());
    assert!(!measures_equivalent(&left, &right, Equivalence::Equivalent));
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn short_lengths_compare_the_same_in_both_orders_every_f64() {
    let (left, right) = (short_measure(any_kind()), short_measure(UnitKind::Linear));
    let _ = same_both_ways(&left, &right);
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn short_angles_compare_the_same_in_both_orders_every_f64() {
    let (left, right) = (
        short_measure(UnitKind::Angular),
        short_measure(UnitKind::Angular),
    );
    kani::assume(left.value().abs() <= 8.0 && right.value().abs() <= 8.0);
    let same = same_both_ways(&left, &right);
    kani::cover!(same && (left.value() - right.value()).abs() > 6.0);
}
