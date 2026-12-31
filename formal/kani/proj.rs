use super::*;

#[kani::proof]
fn a_coordinate_of_64_bits_keeps_its_bits() {
    let value: f64 = kani::any();
    assert!(value.into_f64().unwrap().to_bits() == value.to_bits());
    assert!(<f64 as CoordinateType>::from_f64(value).unwrap().to_bits() == value.to_bits());
}

#[kani::proof]
fn a_coordinate_of_32_bits_comes_back() {
    let value: f32 = kani::any();
    let wide = value.into_f64().unwrap();
    assert!(wide.is_nan() == value.is_nan() && wide.is_infinite() == value.is_infinite());
    let back = <f32 as CoordinateType>::from_f64(wide).unwrap();
    assert!(back == value || value.is_nan() && back.is_nan());
}

#[kani::proof]
fn narrowing_never_makes_a_number_of_a_nan() {
    let value: f64 = kani::any();
    let narrow = narrow_f32(value);
    assert!(narrow.is_nan() == value.is_nan());
    assert!(!value.is_infinite() || narrow.is_infinite());
    if value.abs() <= f64::from(f32::MAX) && value.abs() >= f64::from(f32::MIN_POSITIVE) {
        assert!((f64::from(narrow) - value).abs() <= value.abs() * 6.0e-8);
    }
    kani::cover!(value.is_finite() && narrow.is_infinite());
}
