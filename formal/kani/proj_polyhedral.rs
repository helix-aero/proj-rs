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

fn any_length(_: [f64; 3]) -> f64 {
    kani::any()
}

fn any_matrix(_: [f64; 3], _: [f64; 3], _: [f64; 3], _: [f64; 3], _: [f64; 3]) -> [[f64; 4]; 4] {
    [[0.0; 4]; 4]
}

fn any_image(_: [[f64; 4]; 4], _: [f64; 3]) -> [f64; 3] {
    [0.0; 3]
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(normalize, any_vector)]
#[kani::stub(length, any_length)]
#[kani::stub(rigid, any_matrix)]
#[kani::stub(apply, any_image)]
fn a_net_is_unfolded_inside_its_faces_or_refused_every_f64() {
    let parents: [i32; FACES] = kani::any();
    let net = unfold(&any_mesh(), &parents, kani::any());
    if let Ok(net) = net {
        assert!(net.faces.len() == FACES);
        assert!(net
            .faces
            .iter()
            .flatten()
            .all(|&corner| corner < net.verts.len()));
    }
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
