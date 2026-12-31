use super::*;

const LEN: usize = 4;

fn any_comparison() -> [[bool; LEN]; LEN] {
    kani::any()
}

fn any_asymmetric_comparison() -> [[bool; LEN]; LEN] {
    let table = any_comparison();
    for left in 0..LEN {
        for right in 0..=left {
            kani::assume(!(table[left][right] && table[right][left]));
        }
    }
    table
}

fn holds_each_index_once(order: &[usize; LEN]) -> bool {
    let mut seen = [false; LEN];
    for &index in order {
        seen[index] = true;
    }
    seen == [true; LEN]
}

#[kani::proof]
#[kani::unwind(6)]
fn a_sort_with_any_comparison_keeps_every_element() {
    let table = any_comparison();
    let less = |left: usize, right: usize| table[left][right];
    let mut order = [0, 1, 2, 3];
    Sorter {
        order: &mut order,
        less: &less,
    }
    .final_insertion_sort(LEN);
    assert!(holds_each_index_once(&order));
    kani::cover!(order[0] == 3 && table[0][3] && table[3][0]);
}

#[kani::proof]
#[kani::unwind(6)]
fn a_partition_with_any_asymmetric_comparison_stays_in_its_range() {
    let table = any_asymmetric_comparison();
    let less = |left: usize, right: usize| table[left][right];
    let mut order = [0, 1, 2, 3];
    let cut = Sorter {
        order: &mut order,
        less: &less,
    }
    .unguarded_partition_pivot(0, LEN);
    assert!(0 < cut && cut < LEN);
    assert!(holds_each_index_once(&order));
    kani::cover!(cut == 2);
}

#[kani::proof]
#[kani::unwind(6)]
fn a_heap_sort_with_any_comparison_keeps_every_element() {
    let table = any_comparison();
    let less = |left: usize, right: usize| table[left][right];
    let mut order = [0, 1, 2, 3];
    Sorter {
        order: &mut order,
        less: &less,
    }
    .partial_sort(0, LEN);
    assert!(holds_each_index_once(&order));
    kani::cover!(order[0] == 3);
}
