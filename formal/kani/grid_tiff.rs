use super::*;

fn any_entry(tag: u16) -> [Entry; 1] {
    [Entry {
        tag,
        kind: kani::any(),
        n: kani::any(),
        raw: kani::any(),
    }]
}

#[kani::proof]
#[kani::unwind(4)]
fn a_number_of_a_tag_is_the_one_stored_in_it() {
    let entries = any_entry(259);
    let number = entry_u16(&entries, 259);
    if let Some(number) = number {
        assert!(u32::from(number) == entries[0].raw || entries[0].kind == 3);
        assert!(entries[0].n == 1);
    }
    assert!(entry_u16(&entries, 260).is_none() && find(&entries, 260).is_none());
}
