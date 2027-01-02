use super::*;
use crate::iso19111::model::{EllipsoidShape, UnitKind, UnitOfMeasure};

fn short_number() -> f64 {
    f64::from(kani::any::<f32>())
}

fn short_measure(kind: UnitKind) -> Measure {
    Measure::new(short_number(), UnitOfMeasure::new("", 1.0, kind))
}

#[kani::proof]
#[kani::solver(cadical)]
fn a_gap_is_the_same_in_both_orders_every_f64() {
    let (left, right): (f64, f64) = (kani::any(), kani::any());
    let (one, other) = ((left - right).abs(), (right - left).abs());
    assert!(one.to_bits() == other.to_bits() || one.is_nan() && other.is_nan());
}

#[kani::proof]
#[kani::solver(cadical)]
fn a_scale_is_the_same_in_both_orders_every_f64() {
    let (left, right): (f64, f64) = (kani::any(), kani::any());
    let (one, other) = (left.abs().max(right.abs()), right.abs().max(left.abs()));
    assert!(one.to_bits() == other.to_bits() || one.is_nan() && other.is_nan());
    assert!(one.is_nan() == (left.is_nan() && right.is_nan()));
}

#[kani::proof]
#[kani::solver(cadical)]
fn close_to_a_power_of_two_is_the_same_in_both_orders_every_f64() {
    let (left, right): (f64, f64) = (kani::any(), kani::any());
    let tolerance = 1.0 / 8_589_934_592.0;
    let close = close_si(left, right, tolerance);
    assert!(close == close_si(right, left, tolerance));
    kani::cover!(close && left != right);
    kani::cover!(close && left.is_infinite());
}

fn assert_short_values_close_in_both_orders(tolerance: f64) {
    let (left, right) = (short_number(), short_number());
    let close = close_si(left, right, tolerance);
    assert!(close == close_si(right, left, tolerance));
}

#[kani::proof]
#[kani::solver(cadical)]
fn short_values_compare_as_a_length_to_1e_10_in_both_orders_every_f64() {
    assert_short_values_close_in_both_orders(1e-10);
}

#[kani::proof]
#[kani::solver(cadical)]
fn short_values_compare_as_a_longitude_to_1e_8_in_both_orders_every_f64() {
    assert_short_values_close_in_both_orders(1e-8);
}

#[kani::proof]
#[kani::solver(cadical)]
fn short_values_compare_as_a_flattening_to_1e_5_in_both_orders_every_f64() {
    assert_short_values_close_in_both_orders(1e-5);
}

#[kani::proof]
fn a_nan_is_close_to_nothing_every_f64() {
    let (left, right): (f64, f64) = (kani::any(), kani::any());
    kani::assume(left.is_nan() || right.is_nan());
    assert!(!close_si(left, right, kani::any()));
}

#[kani::proof]
#[kani::solver(cadical)]
fn short_epochs_compare_the_same_in_both_orders_every_f64() {
    let epoch = || kani::any::<bool>().then(short_number);
    let (left, right) = (epoch(), epoch());
    for criterion in [Equivalence::Strict, Equivalence::Equivalent] {
        assert!(
            epoch_equivalent(left, right, criterion) == epoch_equivalent(right, left, criterion)
        );
    }
}

fn short_ellipsoid(name: &str) -> Ellipsoid {
    Ellipsoid::create(
        name,
        short_measure(UnitKind::Linear),
        EllipsoidShape::InverseFlattening(short_number()),
        "",
    )
}

#[kani::proof]
#[kani::unwind(18)]
#[kani::solver(cadical)]
fn short_ellipsoids_match_the_same_in_both_orders_every_f64() {
    let (left, right) = (short_ellipsoid(""), short_ellipsoid(""));
    assert!(ellipsoid_parameters_match(&left, &right) == ellipsoid_parameters_match(&right, &left));
}

#[kani::proof]
#[kani::unwind(18)]
#[kani::solver(cadical)]
fn clarke_1880_mod_matches_the_same_in_both_orders_every_f64() {
    let (left, right) = (short_ellipsoid("Clarke 1880 mod."), short_ellipsoid(""));
    assert!(ellipsoid_parameters_match(&left, &right) == ellipsoid_parameters_match(&right, &left));
}

fn same_object(_: &str, _: &str, _: Equivalence) -> bool {
    true
}

#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(object_name_equivalent, same_object)]
#[kani::solver(cadical)]
fn short_meridians_compare_the_same_in_both_orders_every_f64() {
    let meridian = || PrimeMeridian::create("", short_measure(UnitKind::Angular));
    let (left, right) = (meridian(), meridian());
    for criterion in [Equivalence::Strict, Equivalence::Equivalent] {
        assert!(
            meridian_equivalent_criterion(&left, &right, criterion)
                == meridian_equivalent_criterion(&right, &left, criterion)
        );
    }
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::solver(cadical)]
fn short_units_are_equal_in_both_orders_every_f64() {
    let unit = || UnitOfMeasure::new("", short_number(), UnitKind::Linear);
    let (left, right) = (unit(), unit());
    assert!((left == right) == (right == left));
}
