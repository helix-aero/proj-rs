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
