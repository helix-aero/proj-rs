use super::*;

fn any_box() -> BoundingBox {
    BoundingBox::new(kani::any(), kani::any(), kani::any(), kani::any())
}

fn has_a_nan(bounds: &BoundingBox) -> bool {
    bounds.west.is_nan() || bounds.east.is_nan() || bounds.south.is_nan() || bounds.north.is_nan()
}

#[kani::proof]
#[kani::unwind(3)]
fn an_intersection_test_ends_for_any_numbers() {
    let (a, b) = (any_box(), any_box());
    let meet = a.intersects(&b);
    assert!(!meet || !(a.north < b.south || a.south > b.north));
    kani::cover!(meet && a.west > a.east && b.west < b.east);
    kani::cover!(a.west.is_nan() && b.west < b.east);
}

#[kani::proof]
#[kani::unwind(3)]
fn two_boxes_of_one_kind_intersect_both_ways_or_not_at_all() {
    let (a, b) = (any_box(), any_box());
    kani::assume(!has_a_nan(&a) && !has_a_nan(&b));
    kani::assume((a.west <= a.east) == (b.west <= b.east));
    let meet = a.intersects(&b);
    assert!(meet == b.intersects(&a));
    kani::cover!(meet && a.west > a.east);
    kani::cover!(meet && a.west < a.east);
}

#[kani::proof]
#[kani::unwind(3)]
fn the_overlap_of_two_boxes_ends_within_their_latitudes() {
    let (a, b) = (any_box(), any_box());
    let common = a.overlap(&b);
    if let Some(common) = &common {
        if !has_a_nan(&a) && !has_a_nan(&b) {
            assert!(common.south >= a.south && common.south >= b.south);
            assert!(common.north <= a.north && common.north <= b.north);
            assert!(!has_a_nan(common));
        }
    }
    kani::cover!(common.is_some() && a.west > a.east && b.west < b.east);
}

#[kani::proof]
#[kani::unwind(3)]
fn a_checked_box_holds_its_bounds() {
    let (west, south, east, north): (f64, f64, f64, f64) = kani::any();
    match BoundingBox::create(west, south, east, north) {
        Err(_) => assert!(
            west.is_nan() || south.is_nan() || east.is_nan() || north.is_nan() || south > north
        ),
        Ok(bounds) => {
            assert!(!has_a_nan(&bounds) && south <= north);
            assert!(bounds.west <= west && bounds.east >= east);
            assert!(bounds.south <= south && bounds.north >= north);
            assert!(west != east || bounds.west < bounds.east);
            kani::cover!(bounds.west < west);
        }
    }
}

#[kani::proof]
fn a_box_contains_itself_when_it_has_a_width() {
    let a = any_box();
    kani::assume(!has_a_nan(&a) && a.south <= a.north && a.west != a.east);
    assert!(a.contains(&a));
}
