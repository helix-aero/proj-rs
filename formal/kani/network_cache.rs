use super::*;

#[kani::proof]
fn a_record_expires_once_and_for_good() {
    let props = FileProperties {
        last_checked: kani::any(),
        ..FileProperties::default()
    };
    let (ttl, now): (i64, i64) = kani::any();
    let gone = expired(&props, ttl, now);
    assert!(!gone || ttl > 0);
    let later: i64 = kani::any();
    kani::assume(later >= now);
    assert!(!gone || expired(&props, ttl, later));
    kani::cover!(gone);
    kani::cover!(!gone && ttl > 0 && now == i64::MAX);
}

#[kani::proof]
fn the_wait_for_the_lock_never_shrinks() {
    let attempt: u32 = kani::any();
    kani::assume(attempt < u32::MAX);
    let wait = retry_delay(attempt);
    assert!(wait <= retry_delay(attempt + 1));
    assert!(wait >= Duration::from_millis(5) && wait <= Duration::from_millis(100));
}
