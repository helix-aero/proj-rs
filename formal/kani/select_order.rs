use super::*;

fn any_candidate(step_count: usize) -> Characteristics {
    Characteristics {
        name: String::new(),
        area: kani::any(),
        accuracy: kani::any(),
        exportable: kani::any(),
        has_grids: kani::any(),
        grids_available: kani::any(),
        grids_known: kani::any(),
        step_count,
        proj_step_count: kani::any(),
        approx: kani::any(),
        ballpark_vertical: kani::any(),
        null: kani::any(),
        xyz_gridshift: kani::any(),
        etrs_pair: kani::any(),
        uses_etrf2000: kani::any(),
        uses_etrs89_generic: kani::any(),
    }
}

#[kani::proof]
fn two_candidates_are_never_each_before_the_other() {
    let a = any_candidate(1);
    let b = any_candidate(2);
    let first = precedes(&a, &b);
    assert!(!(first && precedes(&b, &a)));
    kani::cover!(first && a.area.is_nan() && b.accuracy.is_nan());
    kani::cover!(!first && !precedes(&b, &a));
}
