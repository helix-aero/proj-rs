use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

fn any_tri() -> Tri {
    Tri {
        sph: kani::any(),
        face: kani::any(),
    }
}

fn two_triangles() -> Poly {
    Poly {
        tris: vec![any_tri(), any_tri()],
        orient: kani::any(),
        orient_inv: kani::any(),
        x_off: kani::any(),
        y_off: kani::any(),
        rq: kani::any(),
        ellipsoidal: kani::any(),
        n: kani::any(),
        e: kani::any(),
        es: kani::any(),
        one_es: kani::any(),
        qp: kani::any(),
    }
}

kernels_never_panic! {
    #[kani::unwind(4)]
    polyhedral_forward_never_panics_every_f64 => any_forward(&two_triangles());
    #[kani::unwind(4)]
    polyhedral_inverse_never_panics_every_f64 => any_inverse(&two_triangles());
}

const CORNERS: usize = 4;
const FACES: usize = 3;

fn any_mesh() -> Mesh {
    let mut faces = Vec::with_capacity(FACES);
    for _ in 0..FACES {
        let face: [usize; 3] = kani::any_where(|face: &[usize; 3]| {
            face[0] < CORNERS && face[1] < CORNERS && face[2] < CORNERS
        });
        faces.push(face.to_vec());
    }
    Mesh {
        verts: vec![[0.0; 3]; CORNERS],
        faces,
    }
}

fn any_vector(_: [f64; 3]) -> [f64; 3] {
    kani::any()
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(normalize, any_vector)]
fn each_face_is_cut_in_two_triangles_a_side_every_f64() {
    let mesh = any_mesh();
    let cut = conway(&mesh.verts, &mesh.faces[..1], kani::any(), kani::any());
    assert!(cut.len() == 6);
}

#[kani::proof]
#[kani::unwind(5)]
fn the_area_of_a_face_reads_its_corners_every_f64() {
    let corners: [[f64; 3]; CORNERS] = kani::any();
    let face: [usize; 3] = kani::any_where(|face: &[usize; 3]| {
        face[0] < CORNERS && face[1] < CORNERS && face[2] < CORNERS
    });
    let count: usize = kani::any_where(|count| *count <= 3);
    let _ = polygon_area(&corners, &face[..count]);
}

#[kani::proof]
#[kani::unwind(6)]
fn the_middle_of_a_face_is_read_from_its_triangles_every_f64() {
    let triangles = [any_tri(), any_tri(), any_tri(), any_tri()];
    let length = kani::any_where(|length: &usize| *length <= 4);
    let face = kani::any_where(|face: &usize| *face <= 4);
    let corners = kani::any_where(|corners: &usize| *corners <= 4);
    kani::assume(2 * corners * face <= length);
    let _ = face_reference(&triangles[..length], face, corners, kani::any());
}

#[kani::proof]
#[kani::unwind(6)]
fn the_middle_of_a_face_is_read_from_its_corners_every_f64() {
    let corners: [[f64; 3]; 4] = kani::any();
    let face: [usize; 4] = kani::any_where(|face: &[usize; 4]| face.iter().all(|at| *at < 4));
    let length = kani::any_where(|length: &usize| *length <= 4);
    let _ = centroid(&corners, &face[..length]);
}
