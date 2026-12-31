use super::*;
use std::num::ParseFloatError;

fn any_magnitude(_: &str) -> Result<f64, ParseFloatError> {
    Ok(kani::any_where(|value: &f64| *value >= 0.0))
}

fn one(_: &[u8]) -> Result<&str, std::str::Utf8Error> {
    Ok("1")
}

fn any_text<const N: usize>(bytes: &[u8; N]) -> &[u8] {
    let length = kani::any_where(|length: &usize| *length <= N);
    &bytes[..length]
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(<f64 as std::str::FromStr>::from_str, any_magnitude)]
#[kani::stub(std::str::from_utf8, one)]
fn strtod_reads_within_the_text() {
    let bytes: [u8; 6] = kani::any();
    let text = any_text(&bytes);
    let (value, read) = strtod(text);
    assert!(read <= text.len());
    assert!(read > 0 || value == 0.0);
    kani::cover!(read == 6);
}

#[kani::proof]
fn c_int_never_wraps() {
    let value: f64 = kani::any();
    let whole = c_int(value);
    if value > -2_147_483_649.0 && value < 2_147_483_648.0 {
        assert!((f64::from(whole) - value).abs() < 1.0);
    } else {
        assert!(whole == i32::MIN);
    }
    kani::cover!(value.is_nan());
}

#[kani::proof]
#[kani::unwind(10)]
fn trim_seconds_stays_within_the_text() {
    let bytes: [u8; 7] = kani::any();
    let length = kani::any_where(|length: &usize| *length <= 7);
    let mut text = bytes[..length].to_vec();
    trim_seconds(
        &mut text,
        kani::any_where(|suffix: &usize| *suffix == 2 || *suffix == 3),
    );
    assert!(text.len() <= length);
}
