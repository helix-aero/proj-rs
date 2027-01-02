use super::*;
use crate::kani_support::kernels_never_panic;

#[kani::proof]
#[kani::unwind(6)]
fn a_product_of_two_matrices_reads_only_their_cells_every_f64() {
    let _ = mat_mul(kani::any(), kani::any());
}

#[kani::proof]
#[kani::unwind(25)]
fn the_faces_are_turned_one_by_one_every_f64() {
    let _ = Airocean::new(kani::any(), kani::any(), kani::any(), kani::any());
}

fn any_side(_: Xyz, _: Face) -> bool {
    kani::any()
}

fn any_airocean() -> Airocean {
    Airocean {
        air_faces: kani::any(),
        ico_air: kani::any(),
        air_ico: kani::any(),
        es: kani::any(),
        a: kani::any(),
        b: kani::any(),
    }
}

impl kani::Arbitrary for Xyz {
    fn any() -> Self {
        Self {
            x: kani::any(),
            y: kani::any(),
            z: kani::any(),
        }
    }
}

impl kani::Arbitrary for Face {
    fn any() -> Self {
        Self {
            p1: kani::any(),
            p2: kani::any(),
            p3: kani::any(),
        }
    }
}

crate::kani_support::never_panics! {
    #[kani::unwind(25)]
    #[kani::stub(in_face, any_side)]
    the_face_of_a_place_is_one_of_the_tables_every_f64 => {
        crate::kani_support::any_forward(&any_airocean());
    };
    #[kani::unwind(25)]
    #[kani::stub(in_face, any_side)]
    the_face_of_a_point_of_the_map_is_one_of_the_tables_every_f64 => {
        crate::kani_support::any_inverse(&any_airocean());
    };
}

kernels_never_panic! {
    a_side_of_a_face_is_told_every_f64 => {
        let _ = in_face(kani::any(), kani::any());
    };
}
