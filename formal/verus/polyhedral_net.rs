use vstd::prelude::*;

verus! {

global size_of usize == 8;

enum CreateError {
    IllegalValue(&'static str),
}

struct Mesh {
    verts: Vec<[f64; 3]>,
    faces: Vec<Vec<usize>>,
}

spec fn even(faces: Seq<Vec<usize>>, corners: int) -> bool {
    forall|face: int| 0 <= face < faces.len() ==> (#[trigger] faces[face])@.len() == corners
}

impl Mesh {
    spec fn wf(self) -> bool {
        &&& self.faces@.len() > 0
        &&& even(self.faces@, self.faces@[0]@.len() as int)
        &&& self.faces@[0]@.len() > 0
        &&& inside(self.faces@, self.verts@.len() as int)
    }
}

spec fn inside(faces: Seq<Vec<usize>>, count: int) -> bool {
    forall|face: int, slot: int| 0 <= face < faces.len() && 0 <= slot < faces[face]@.len() ==>
        #[trigger] faces[face]@[slot] < count
}

spec fn queued(queue: Seq<usize>, parents: Seq<i32>, root: int, head: int) -> bool {
    &&& queue.no_duplicates()
    &&& forall|i: int| 0 <= i < queue.len() ==> (#[trigger] queue[i]) < parents.len() && parents[queue[i] as int] >= 1
    &&& forall|i: int| 0 <= i < queue.len() ==> parents[#[trigger] queue[i] as int] == root + 1 || exists|j: int|
        0 <= j < head && parents[queue[i] as int] == #[trigger] queue[j] + 1
}

proof fn queue_is_short(queue: Seq<usize>, count: int)
    requires
        queue.no_duplicates(),
        0 <= count,
        forall|i: int| 0 <= i < queue.len() ==> (#[trigger] queue[i]) < count,
    ensures
        queue.len() <= count,
{
    let places = queue.map_values(|place: usize| place as int);
    assert(places.no_duplicates());
    places.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, count);
    assert(places.to_set().subset_of(vstd::set_lib::set_int_range(0, count)));
    vstd::set_lib::lemma_len_subset(places.to_set(), vstd::set_lib::set_int_range(0, count));
}

#[verifier::external_body]
fn first_root(parents: &[i32]) -> (root: Option<usize>)
    ensures
        root matches Some(root) ==> root < parents@.len() && parents@[root as int] == 0,
{
    parents.iter().position(|&parent| parent == 0)
}

#[verifier::external_body]
fn short(length: f64) -> bool {
    length < 1e-12
}

#[verifier::external_body]
fn centroid(verts: &Vec<[f64; 3]>, face: &Vec<usize>) -> [f64; 3]
    requires
        forall|slot: int| 0 <= slot < face@.len() ==> #[trigger] face@[slot] < verts@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn polygon_area(verts: &Vec<[f64; 3]>, face: &Vec<usize>) -> f64
    requires
        forall|slot: int| 0 <= slot < face@.len() ==> #[trigger] face@[slot] < verts@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn normalize(v: [f64; 3]) -> [f64; 3] {
    unimplemented!()
}

#[verifier::external_body]
fn add(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    unimplemented!()
}

#[verifier::external_body]
fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    unimplemented!()
}

#[verifier::external_body]
fn scale(a: [f64; 3], k: f64) -> [f64; 3] {
    unimplemented!()
}

#[verifier::external_body]
fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn length(a: [f64; 3]) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn rigid(normal: [f64; 3], from: [f64; 3], to: [f64; 3], a: [f64; 3], b: [f64; 3]) -> [[f64; 4]; 4] {
    unimplemented!()
}

#[verifier::external_body]
fn apply(m: [[f64; 4]; 4], v: [f64; 3]) -> [f64; 3] {
    unimplemented!()
}

#[verifier::external_body]
fn size_factor(total: f64) -> f64 {
    unimplemented!()
}

#[verifier::external_body]
fn blank_faces(corners: usize, count: usize) -> (faces: Vec<Vec<usize>>)
    ensures
        faces@.len() == count,
        forall|face: int| 0 <= face < count ==> (#[trigger] faces@[face])@.len() == corners,
        forall|face: int, slot: int| 0 <= face < count && 0 <= slot < corners ==> #[trigger] faces@[face]@[slot] == 0,
{
    vec![vec![0usize; corners]; count]
}

#[verifier::external_body]
fn placed(verts: Vec<[f64; 3]>, center: [f64; 3], factor: f64) -> (moved: Vec<[f64; 3]>)
    ensures
        moved@.len() == verts@.len(),
{
    unimplemented!()
}

// verus-mirror:start polyhedral_unfold
// prod: fn unfold(poly: &Mesh, parents: &[i32], up: [f64; 3]) -> Result<Mesh, CreateError> {
// verus-begin
fn unfold(poly: &Mesh, parents: &[i32], up: [f64; 3]) -> (result: Result<Mesh, CreateError>)
    requires
        poly.wf(),
        parents@.len() <= poly.faces@.len() < i32::MAX,
        forall|face: int| 0 <= face < parents@.len() ==> 0 <= #[trigger] parents@[face] <= poly.faces@.len(),
    ensures
        result matches Ok(net) ==> net.faces@.len() == poly.faces@.len() && net.wf(),
{
// verus-end
    let face_count = poly.faces.len();
    // prod: let nfv = poly.faces.first().map_or(0, Vec::len);
    let nfv = poly.faces[0].len(); // verus
    // prod: let Some(root) = parents.iter().position(|&parent| parent == 0) else {
    let Some(root) = first_root(parents) else { // verus
        return Err(CreateError::IllegalValue("net"));
    };
    let origin_poly = centroid(&poly.verts, &poly.faces[root]);
    let normal = normalize(origin_poly);
    let step = sub(up, scale(normal, dot(up, normal)));
    // prod: let offset_poly = if length(step) < 1e-12 {
    let offset_poly = if short(length(step)) { // verus
        poly.verts[poly.faces[root][0]]
    } else {
        add(origin_poly, step)
    };
    let root_matrix = rigid(
        normal,
        origin_poly,
        [0.0, 0.0, 0.0],
        offset_poly,
        [0.0, 1.0, 0.0],
    );
    let mut verts = Vec::new();
    // prod: let mut faces = vec![vec![0usize; nfv]; face_count];
    let mut faces = blank_faces(nfv, face_count); // verus
    for slot in 0..nfv
        // verus-begin
        invariant
            poly.wf(),
            nfv == poly.faces@[0]@.len(),
            parents@.len() <= poly.faces@.len() == face_count,
            faces@.len() == face_count,
            even(faces@, nfv as int),
            root < parents@.len(),
            slot == verts@.len(),
            forall|face: int, place: int| 0 <= face < face_count && 0 <= place < nfv ==>
                #[trigger] faces@[face]@[place] <= slot && (slot > 0 ==> faces@[face]@[place] < slot),
        // verus-end
    {
        let vertex = apply(root_matrix, poly.verts[poly.faces[root][slot]]);
        faces[root][slot] = verts.len();
        verts.push(vertex);
    }
    let mut queue = Vec::new();
    let root_id = i32::try_from(root + 1).map_err(|_| CreateError::IllegalValue("net"))?;
    // prod: for (index, parent) in parents.iter().enumerate() {
    // verus-begin
    for index in 0..parents.len()
        invariant
            root_id == root + 1,
            queued(queue@, parents@, root as int, 0),
            forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < index,
    {
        let parent = &parents[index];
    // verus-end
        if *parent == root_id {
            queue.push(index);
        }
    }
    let mut head = 0usize;
    proof { queue_is_short(queue@, parents@.len() as int); } // verus
    while head < queue.len()
        // verus-begin
        invariant
            poly.wf(),
            nfv == poly.faces@[0]@.len(),
            parents@.len() <= poly.faces@.len() == face_count,
            faces@.len() == face_count,
            even(faces@, nfv as int),
            root < parents@.len() < i32::MAX,
            parents@[root as int] == 0,
            forall|face: int| 0 <= face < parents@.len() ==> 0 <= #[trigger] parents@[face] <= poly.faces@.len(),
            verts@.len() > 0,
            inside(faces@, verts@.len() as int),
            head <= queue@.len() <= parents@.len(),
            queued(queue@, parents@, root as int, head as int),
        decreases parents@.len() - head,
        // verus-end
    {
        let child = queue[head];
        head += 1;
        let parent =
            usize::try_from(parents[child] - 1).map_err(|_| CreateError::IllegalValue("net"))?;
        let mut shared = Vec::new();
        // prod: for (child_slot, child_vertex) in poly.faces[child].iter().enumerate() {
        // prod: for (parent_slot, parent_vertex) in poly.faces[parent].iter().enumerate() {
        // verus-begin
        for child_slot in 0..poly.faces[child].len()
            invariant
                poly.wf(),
                nfv == poly.faces@[0]@.len(),
                child < poly.faces@.len(),
                parent < poly.faces@.len(),
                forall|i: int| 0 <= i < shared@.len() ==> (#[trigger] shared@[i]).0 < nfv && shared@[i].1 < nfv,
        {
            let child_vertex = &poly.faces[child][child_slot];
            for parent_slot in 0..poly.faces[parent].len()
                invariant
                    poly.wf(),
                    nfv == poly.faces@[0]@.len(),
                    child_slot < nfv,
                    parent < poly.faces@.len(),
                    forall|i: int| 0 <= i < shared@.len() ==> (#[trigger] shared@[i]).0 < nfv && shared@[i].1 < nfv,
            {
                let parent_vertex = &poly.faces[parent][parent_slot];
        // verus-end
                // prod: if child_vertex == parent_vertex {
                if *child_vertex == *parent_vertex { // verus
                    shared.push((child_slot, parent_slot));
                }
            }
        }
        if shared.len() < 2 {
            return Err(CreateError::IllegalValue("net"));
        }
        let (child_a, parent_a) = shared[0];
        let (child_b, parent_b) = shared[1];
        let net_a = faces[parent][parent_a];
        let net_b = faces[parent][parent_b];
        let child_normal = normalize(centroid(&poly.verts, &poly.faces[child]));
        let matrix = rigid(
            child_normal,
            poly.verts[poly.faces[child][child_a]],
            verts[net_a],
            poly.verts[poly.faces[child][child_b]],
            verts[net_b],
        );
        for slot in 0..nfv
            // verus-begin
            invariant
                poly.wf(),
                nfv == poly.faces@[0]@.len(),
                parents@.len() <= poly.faces@.len() == face_count,
                faces@.len() == face_count,
                even(faces@, nfv as int),
                child < parents@.len(),
                verts@.len() > 0,
                net_a < verts@.len(),
                net_b < verts@.len(),
                inside(faces@, verts@.len() as int),
            // verus-end
        {
            if slot == child_a {
                faces[child][slot] = net_a;
            } else if slot == child_b {
                faces[child][slot] = net_b;
            } else {
                let vertex = apply(matrix, poly.verts[poly.faces[child][slot]]);
                faces[child][slot] = verts.len();
                verts.push(vertex);
            }
        }
        // verus-begin
        let ghost before = queue@.len() as int;
        // verus-end
        let child_id = i32::try_from(child + 1).map_err(|_| CreateError::IllegalValue("net"))?;
        // prod: for (index, parent_id) in parents.iter().enumerate() {
        // verus-begin
        for index in 0..parents.len()
            invariant
                child_id == child + 1,
                child < parents@.len(),
                0 < head <= queue@.len(),
                queue@[head - 1] == child,
                queued(queue@, parents@, root as int, head as int),
                before <= queue@.len(),
                before >= head,
                forall|i: int| 0 <= i < before ==> parents@[#[trigger] queue@[i] as int] != child_id,
                forall|i: int| before <= i < queue@.len() ==> #[trigger] queue@[i] < index,
        {
            let parent_id = &parents[index];
        // verus-end
            if *parent_id == child_id {
                // verus-begin
                let ghost earlier = queue@;
                // verus-end
                queue.push(index);
                // verus-begin
                proof {
                    assert forall|i: int| 0 <= i < queue@.len() implies parents@[#[trigger] queue@[i] as int] == root + 1
                        || exists|j: int| 0 <= j < head && parents@[queue@[i] as int] == #[trigger] queue@[j] + 1 by {
                        if i == earlier.len() {
                            assert(queue@[head - 1] == child);
                        } else {
                            assert(queue@[i] == earlier[i]);
                            if parents@[earlier[i] as int] != root + 1 {
                                let j = choose|j: int| 0 <= j < head && parents@[earlier[i] as int] == #[trigger] earlier[j] + 1;
                                assert(queue@[j] == earlier[j]);
                            }
                        }
                    }
                }
                // verus-end
            }
        }
        proof { queue_is_short(queue@, parents@.len() as int); } // verus
    }
    let mut total = 0.0;
    // prod: for face in &faces {
    // verus-begin
    for at in 0..faces.len()
        invariant
            inside(faces@, verts@.len() as int),
    {
        let face = &faces[at];
    // verus-end
        total += polygon_area(&verts, face);
    }
    // prod: let factor = (4.0 * PI / total).sqrt();
    let factor = size_factor(total); // verus
    let center = centroid(&verts, &faces[root]);
    // prod: for vertex in &mut verts {
    // prod: *vertex = scale(sub(*vertex, center), factor);
    // prod: }
    let verts = placed(verts, center, factor); // verus
    Ok(Mesh { verts, faces })
}
// verus-mirror:end polyhedral_unfold

} // verus!

fn main() {}
