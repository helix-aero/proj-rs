use super::*;

#[kani::proof]
fn at_least_orders_the_versions() {
    let (major, minor, patch): (u32, u32, u32) = kani::any();
    let answer = at_least(major, minor, patch);
    if minor < 100 && patch < 100 {
        assert!(answer == ((major, minor, patch) <= (MAJOR, MINOR, PATCH)));
    }
    assert!(!answer || major <= MAJOR);
    kani::cover!(answer);
}
