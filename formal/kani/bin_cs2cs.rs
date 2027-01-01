use super::*;

#[kani::proof]
fn float_to_i32_is_the_nearest_reachable() {
    let value: f64 = kani::any();
    let whole = float_to_i32(value);
    if value.is_finite() && value.abs() < 2_147_483_647.0 {
        assert!((f64::from(whole) - value).abs() < 1.0);
        assert!(f64::from(whole).abs() <= value.abs());
    }
    assert!(!value.is_nan() || whole == 0);
}

#[kani::proof]
#[kani::unwind(14)]
fn atoi_never_overflows() {
    let bytes: [u8; 12] = kani::any();
    kani::assume(bytes[1..].iter().all(u8::is_ascii_digit));
    kani::assume(matches!(bytes[0], b'+' | b'-' | b'0'..=b'9'));
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let value = atoi(text);
    assert!((value >= 0) == (bytes[0] != b'-') || value == 0);
    kani::cover!(value == i32::MAX);
    kani::cover!(value == -i32::MAX);
}

#[kani::proof]
#[kani::unwind(7)]
fn a_number_format_has_a_bounded_width_and_precision() {
    let mut bytes: [u8; 5] = kani::any();
    bytes[0] = b'%';
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    if let Some(format) = parse_num_fmt(text) {
        assert!(format.width.unwrap_or(0) <= 1000);
        assert!(format.precision.unwrap_or(0) <= 1000);
        kani::cover!(format.width == Some(999));
    }
}

#[kani::proof]
fn a_mark_of_an_angle_is_inside_the_text() {
    let bytes: [u8; 3] = kani::any();
    let at: usize = kani::any();
    match dms_marker(&bytes, at) {
        DmsMark::Unit { which, adv } => {
            assert!((0..3).contains(&which));
            assert!(at + adv <= 3);
            kani::cover!(adv == 2);
        }
        DmsMark::Radians => assert!(at < 3),
        DmsMark::Plain => {}
    }
}

#[kani::proof]
fn a_whole_number_of_the_database_is_read_exactly() {
    let value: f64 = kani::any();
    kani::assume(value.abs() <= 9_007_199_254_740_992.0);
    if let Ok(whole) = float_to_i64(value) {
        assert!(whole as f64 == value);
        kani::cover!(whole < 0);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn the_words_of_a_definition_are_cut_inside_it() {
    let bytes: [u8; 4] = kani::any();
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return;
    };
    let words = raw_words(text);
    assert!(words.len() <= 2);
    kani::cover!(words.len() == 2);
}
