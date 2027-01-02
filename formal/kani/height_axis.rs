use super::*;

fn any_axis() -> HeightAxis {
    if kani::any() {
        HeightAxis::Up
    } else {
        HeightAxis::Down
    }
}

#[kani::proof]
fn a_depth_comes_back_as_its_height() {
    let axis = any_axis();
    let z: f64 = kani::any();
    let back = axis.apply(axis.apply(z));
    assert!(back == z || z.is_nan() && back.is_nan());
    kani::cover!(axis == HeightAxis::Down && z.is_infinite());
}
