use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

struct AnyBase;

impl Step for AnyBase {
    fn forward(&self, _: Coord) -> Result<Coord, TransformError> {
        if kani::any() {
            Ok(kani::any())
        } else {
            Err(TransformError::OutsideDomain)
        }
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        self.forward(coord)
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Projected
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (kani::any(), kani::any())
    }
}

fn three_gores() -> Interrupted {
    Interrupted {
        base: Box::new(AnyBase),
        a: kani::any(),
        ra: kani::any(),
        lam_borders: vec![kani::any(), kani::any(), kani::any()],
        lam_centers: vec![kani::any(), kani::any(), kani::any()],
        x_borders: vec![kani::any(), kani::any(), kani::any()],
        x_centers: vec![kani::any(), kani::any(), kani::any()],
    }
}

kernels_never_panic! {
    #[kani::unwind(5)]
    interrupted_forward_never_panics_every_f64 => any_forward(&three_gores());
    #[kani::unwind(5)]
    interrupted_inverse_never_panics_every_f64 => any_inverse(&three_gores());
}

#[kani::proof]
#[kani::unwind(5)]
fn gore_index_is_the_first_border_not_passed() {
    let borders: [f64; 4] = kani::any();
    let value: f64 = kani::any();
    match gore_index(&borders, value) {
        Some(index) => {
            assert!(value <= borders[index]);
            assert!(index == 0 || !(value <= borders[index - 1]));
        }
        None => assert!(borders.iter().all(|border| !(value <= *border))),
    }
    kani::cover!(gore_index(&borders, value) == Some(3));
}

#[kani::proof]
fn equal_gores_are_a_million_at_most() {
    let value: f64 = kani::any();
    match equal_gore_count(value) {
        Ok(count) => assert!(count <= 1_000_000),
        Err(_) => assert!(!(value >= 0.0 && value < 1_000_001.0)),
    }
    kani::cover!(value.is_nan());
}
