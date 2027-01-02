use vstd::prelude::*;

verus! {

struct Mesh {
    verts: Vec<[f64; 3]>,
    faces: Vec<Vec<usize>>,
}

spec fn whole(mesh: Mesh, corners: nat) -> bool {
    forall|face: int, corner: int|
        0 <= face < mesh.faces@.len() && 0 <= corner < corners ==> mesh.faces@[face]@.len() == corners
            && (#[trigger] mesh.faces@[face]@[corner]) < mesh.verts@.len()
}

spec fn a_net(parents: Seq<i32>) -> bool {
    forall|face: int| 0 <= face < parents.len() ==> 0 <= (#[trigger] parents[face]) <= parents.len()
}

#[verifier::external_body]
fn any_vertices<const NV: usize>() -> [[f64; 3]; NV] {
    unimplemented!()
}

#[verifier::external_body]
fn mesh<const NV: usize, const NF: usize, const NFV: usize>(verts: [[f64; 3]; NV], faces: &[[usize; NFV]; NF]) -> (mesh: Mesh)
    ensures
        mesh.verts@.len() == NV,
        mesh.faces@.len() == NF,
        forall|face: int| 0 <= face < NF ==> (#[trigger] mesh.faces@[face])@ == faces@[face]@,
{
    Mesh {
        verts: verts.to_vec(),
        faces: faces.iter().map(|face| face.to_vec()).collect(),
    }
}

// verus-mirror:start polyhedral_nets
const TSEA: [i32; 4] = [2, 3, 0, 3];
const TSEA_TRIANGLE: [i32; 4] = [3, 3, 0, 3];
const DSEA: [i32; 12] = [4, 7, 8, 0, 9, 10, 3, 4, 4, 5, 6, 9];
const DSEA_A5: [i32; 12] = [4, 6, 8, 9, 6, 0, 2, 12, 10, 5, 7, 11];
const DSEA_CRESCENT: [i32; 12] = [4, 3, 4, 0, 4, 5, 8, 9, 4, 9, 10, 9];
const DSEA_FLOWER: [i32; 12] = [4, 1, 1, 0, 1, 1, 12, 12, 4, 12, 12, 9];
const ISEA: [i32; 20] = [
    6, 7, 8, 9, 10, 11, 12, 0, 13, 14, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15,
];
// verus-mirror:end polyhedral_nets

proof fn each_net_names_faces_of_its_solid()
    ensures
        a_net(TSEA@),
        a_net(TSEA_TRIANGLE@),
        a_net(DSEA@),
        a_net(DSEA_A5@),
        a_net(DSEA_CRESCENT@),
        a_net(DSEA_FLOWER@),
        a_net(ISEA@),
{
}

// verus-mirror:start polyhedral_tetrahedron
// prod: fn tetrahedron() -> Mesh {
// verus-begin
fn tetrahedron() -> (result: Mesh)
    ensures
        result.verts@.len() == 4,
        result.faces@.len() == 4,
        whole(result, 3),
{
// verus-end
    // prod: const A: f64 = 0.942_809_041_582_063_5;
    // prod: const B: f64 = 0.816_496_580_927_726_0;
    mesh(
        // prod: [
        // prod: [0.0, 0.0, 1.0],
        // prod: [0.5 * A, B, -1.0 / 3.0],
        // prod: [0.5 * A, -B, -1.0 / 3.0],
        // prod: [-A, 0.0, -1.0 / 3.0],
        // prod: ],
        any_vertices::<4>(), // verus
        &[[0, 3, 2], [0, 2, 1], [1, 2, 3], [0, 1, 3]],
    )
}
// verus-mirror:end polyhedral_tetrahedron

// verus-mirror:start polyhedral_icosahedron
// prod: fn icosahedron() -> Mesh {
// verus-begin
fn icosahedron() -> (result: Mesh)
    ensures
        result.verts@.len() == 12,
        result.faces@.len() == 20,
        whole(result, 3),
{
// verus-end
    // prod: const A: f64 = 0.894_427_190_999_915_878_564;
    // prod: const B: f64 = 0.447_213_595_499_957_939_282;
    // prod: const C72: f64 = 0.309_016_994_374_947_424_102;
    // prod: const S72: f64 = 0.951_056_516_295_153_572_116;
    // prod: const C36: f64 = 0.809_016_994_374_947_424_102;
    // prod: const S36: f64 = 0.587_785_252_292_473_129_169;
    mesh(
        // prod: [
        // prod: [0.0, 0.0, 1.0],
        // prod: [-A, 0.0, B],
        // prod: [-A * C72, -A * S72, B],
        // prod: [A * C36, -A * S36, B],
        // prod: [A * C36, A * S36, B],
        // prod: [-A * C72, A * S72, B],
        // prod: [-A * C36, -A * S36, -B],
        // prod: [A * C72, -A * S72, -B],
        // prod: [A, 0.0, -B],
        // prod: [A * C72, A * S72, -B],
        // prod: [-A * C36, A * S36, -B],
        // prod: [0.0, 0.0, -1.0],
        // prod: ],
        any_vertices::<12>(), // verus
        &[
            [0, 1, 2],
            [0, 2, 3],
            [0, 3, 4],
            [0, 4, 5],
            [0, 5, 1],
            [1, 6, 2],
            [2, 7, 3],
            [3, 8, 4],
            [4, 9, 5],
            [5, 10, 1],
            [6, 7, 2],
            [7, 8, 3],
            [8, 9, 4],
            [9, 10, 5],
            [10, 6, 1],
            [11, 7, 6],
            [11, 8, 7],
            [11, 9, 8],
            [11, 10, 9],
            [11, 6, 10],
        ],
    )
}
// verus-mirror:end polyhedral_icosahedron

// verus-mirror:start polyhedral_dodecahedron
// prod: fn dodecahedron() -> Mesh {
// verus-begin
fn dodecahedron() -> (result: Mesh)
    ensures
        result.verts@.len() == 20,
        result.faces@.len() == 12,
        whole(result, 5),
{
// verus-end
    // prod: const A: f64 = 0.809_016_994_374_947_424_102_293_417_183;
    // prod: const B: f64 = 0.577_350_269_189_625_764_509_148_780_502;
    // prod: let z_ring = (4.0 * A - 1.0) / 3.0;
    mesh(
        // prod: [
        // prod: [0.0, 0.0, 1.0],
        // prod: [2.0 / 3.0, 0.0, z_ring],
        // prod: [z_ring, B, 1.0 / 3.0],
        // prod: [(2.0 - 2.0 * A) / 3.0, 2.0 * A * B, 1.0 / 3.0],
        // prod: [-1.0 / 3.0, B, z_ring],
        // prod: [-1.0 / 3.0, -B, z_ring],
        // prod: [z_ring, -B, 1.0 / 3.0],
        // prod: [(1.0 + 2.0 * A) / 3.0, (2.0 * A - 1.0) * B, -1.0 / 3.0],
        // prod: [(2.0 * A - 2.0) / 3.0, 2.0 * A * B, -1.0 / 3.0],
        // prod: [-(1.0 + 2.0 * A) / 3.0, (2.0 * A - 1.0) * B, 1.0 / 3.0],
        // prod: [(2.0 - 2.0 * A) / 3.0, -2.0 * A * B, 1.0 / 3.0],
        // prod: [(1.0 + 2.0 * A) / 3.0, -(2.0 * A - 1.0) * B, -1.0 / 3.0],
        // prod: [1.0 / 3.0, B, -z_ring],
        // prod: [-z_ring, B, -1.0 / 3.0],
        // prod: [-(1.0 + 2.0 * A) / 3.0, -(2.0 * A - 1.0) * B, 1.0 / 3.0],
        // prod: [(2.0 * A - 2.0) / 3.0, -2.0 * A * B, -1.0 / 3.0],
        // prod: [1.0 / 3.0, -B, -z_ring],
        // prod: [0.0, 0.0, -1.0],
        // prod: [-2.0 / 3.0, 0.0, -z_ring],
        // prod: [-z_ring, -B, -1.0 / 3.0],
        // prod: ],
        any_vertices::<20>(), // verus
        &[
            [0, 1, 2, 3, 4],
            [3, 8, 13, 9, 4],
            [0, 4, 9, 14, 5],
            [0, 5, 10, 6, 1],
            [1, 6, 11, 7, 2],
            [2, 7, 12, 8, 3],
            [9, 13, 18, 19, 14],
            [5, 14, 19, 15, 10],
            [6, 10, 15, 16, 11],
            [7, 11, 16, 17, 12],
            [8, 12, 17, 18, 13],
            [15, 19, 18, 17, 16],
        ],
    )
}
// verus-mirror:end polyhedral_dodecahedron

} // verus!

fn main() {}
