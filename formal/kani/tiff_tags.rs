use super::*;

#[kani::proof]
#[kani::unwind(2)]
fn a_signed_number_is_not_a_size() {
    let value: i32 = kani::any();
    assert!(unsigned_value(Value::Signed(value)).is_err());
    let big: u64 = kani::any();
    assert!(unsigned_value(Value::UnsignedBig(big)).is_ok() == (big <= u64::from(u32::MAX)));
}
