use super::*;

#[kani::proof]
fn whole_zone_has_a_zone_on_each_side() {
    let quotient: f64 = kani::any();
    match whole_zone(quotient) {
        Ok(zone) => {
            assert!(zone.checked_add(1).is_some() && zone.checked_sub(1).is_some());
            assert!((f64::from(zone) - quotient).abs() < 1.0);
        }
        Err(_) => assert!(!(quotient.abs() < 2_147_483_647.0)),
    }
    kani::cover!(quotient.is_nan());
    kani::cover!(whole_zone(quotient) == Ok(-2_147_483_646));
}
