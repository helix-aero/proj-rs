use super::*;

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
