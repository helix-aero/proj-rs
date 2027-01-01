use super::*;

fn any_order() -> Order {
    if kani::any() {
        Order::LonLat
    } else {
        Order::LatLon
    }
}

fn anywhere(_: f64, _: f64, _: f64) -> (f64, f64, f64) {
    kani::any()
}

fn any_answer(_: &Map<'_>, _: Order, _: f64, _: [f64; 4]) -> bool {
    kani::any()
}

fn a_box(densify: usize, dims: Dims) {
    let sides = Sides {
        degree_input: kani::any(),
        degree_output: kani::any(),
        input_order: any_order(),
        output_order: any_order(),
        input_geocentric: false,
    };
    let _ = walk(
        &anywhere,
        &anywhere,
        sides,
        kani::any(),
        kani::any(),
        densify,
        dims,
    );
}

#[kani::proof]
#[kani::unwind(14)]
#[kani::stub(pole_in_box, any_answer)]
fn a_box_is_walked_inside_its_points_every_f64() {
    a_box(2, Dims::Two);
}

#[kani::proof]
#[kani::unwind(6)]
fn the_least_and_the_greatest_of_a_side_are_two_of_its_values_every_f64() {
    let data: [f64; 4] = kani::any();
    let length = kani::any_where(|length: &usize| (1..=4).contains(length));
    let side = &data[..length];
    let held = |found: f64| side.iter().any(|value| value.to_bits() == found.to_bits());
    assert!(held(simple_min(side)));
    assert!(held(simple_max(side)));
}
