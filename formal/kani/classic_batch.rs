use super::*;

const COUNT: usize = 3;
const MARK: f64 = 77.0;

fn refuses_a_time_of_zero(coord: Coord) -> Result<Coord, TransformError> {
    if coord.t == 0.0 {
        return Err(TransformError::OutsideDomain);
    }
    Ok(Coord { z: MARK, ..coord })
}

#[kani::proof]
#[kani::unwind(5)]
fn a_step_without_lanes_runs_the_points_not_refused_one_by_one() {
    let before: [Coord; COUNT] = std::array::from_fn(|_| Coord {
        x: kani::any(),
        y: kani::any(),
        z: 1.0,
        t: if kani::any() { 0.0 } else { 2000.0 },
    });
    let earlier: [Option<TransformError>; COUNT] =
        std::array::from_fn(|_| kani::any::<bool>().then_some(TransformError::NoInverse));
    let (mut coords, mut failed) = (before, earlier);
    one_by_one(&mut coords, &mut failed, refuses_a_time_of_zero);
    let slot: usize = kani::any();
    kani::assume(slot < COUNT);
    let (was, now) = (before[slot], coords[slot]);
    assert!(now.x.to_bits() == was.x.to_bits() && now.y.to_bits() == was.y.to_bits());
    if earlier[slot].is_some() {
        assert!(now.z == 1.0 && failed[slot] == earlier[slot]);
    } else if was.t == 0.0 {
        assert!(failed[slot] == Some(TransformError::OutsideDomain) && now.z == 1.0);
    } else {
        assert!(failed[slot].is_none() && now.z == MARK);
    }
    kani::cover!(slot == 2 && now.z == MARK);
}
