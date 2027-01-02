use super::*;

#[kani::proof]
fn an_integral_number_is_an_i32() {
    let number: f64 = kani::any();
    kani::assume(number.is_finite());
    let integral = is_integral(number);
    let whole = number as i32;
    assert!(!integral || f64::from(whole) == number);
    kani::cover!(integral && whole == i32::MIN);
    kani::cover!(!integral && number > 1e300);
}
