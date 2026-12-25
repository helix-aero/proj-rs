-- Written by formal/extract from src/projections/polyhedral.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.polyhedral.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.polyhedral.Poly.project_net {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Array α)) := do
  let vector := Gen.projections.polyhedral.Poly.to_cart (α := α) self lam phi
  let t'1 ← Rs.okOr ((Gen.projections.polyhedral.find_triangle (α := α)) self.tris vector) Gen.engine.TransformError.OutsideDomain
  let index := t'1
  let tri := Rs.idx self.tris index
  return (Gen.projections.polyhedral.snyder_fwd (α := α)) vector tri.sph tri.face

@[nospecialize] def Gen.projections.polyhedral.Poly.forward {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Gen.projections.polyhedral.Poly.project_net (α := α) self lam phi
  let point := t'1
  return (((Rs.idx point (0 : Int)) - self.x_off) * self.rq, ((Rs.idx point (1 : Int)) - self.y_off) * self.rq)

@[nospecialize] def Gen.projections.polyhedral.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.polyhedral.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

@[nospecialize] def Gen.projections.polyhedral.Poly.to_lonlat {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (vector : (Array α)) : (Except Gen.engine.TransformError (α × α)) := do
  let geographic := (Gen.projections.polyhedral.mat_vec (α := α)) self.orient_inv vector
  let t'1 ← (Gen.projections.polyhedral.aasin (α := α)) (Rs.idx geographic (2 : Int))
  let auth := t'1
  let phi := if self.ellipsoidal = true then ((Gen.projmath.authalic_inverse (α := α)) auth self.n self.e self.es self.one_es self.qp) else auth
  return ((Gen.projections.polyhedral.aatan2 (α := α)) (Rs.idx geographic (1 : Int)) (Rs.idx geographic (0 : Int)), phi)

@[nospecialize] def Gen.projections.polyhedral.Poly.inverse {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let point := #[(x / self.rq) + self.x_off, (y / self.rq) + self.y_off]
  for tri in self.tris do
    let bary := (Gen.projections.polyhedral.face_to_bary (α := α)) point tri.face
    if (((Rs.idx bary (0 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α))) ∧ ((Rs.idx bary (1 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α)))) ∧ ((Rs.idx bary (2 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α))) then
      let vector := (Gen.projections.polyhedral.snyder_inv (α := α)) point tri.face tri.sph
      return (← Gen.projections.polyhedral.Poly.to_lonlat (α := α) self vector)
  throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.polyhedral.Poly.toKernel {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.polyhedral.Poly.forward (α := α) self, inverse := Gen.projections.polyhedral.Poly.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.polyhedral.unfold {α : Type} [Num α] (poly : (Gen.projections.polyhedral.Mesh α)) (parents : (Array Int)) (up : (Array α)) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Mesh α)) := do
  let face_count := Int.ofNat poly.faces.size
  let nfv := (Option.map (fun (x__ : (Array Int)) => Int.ofNat x__.size) (Rs.getO poly.faces 0)).getD (0 : Int)
  let some root := (parents.findIdx? (fun (parent : Int) => decide (parent = (0 : Int)))).map Int.ofNat
    | throw (Gen.engine.CreateError.IllegalValue "net")
  let origin_poly := (Gen.projections.polyhedral.centroid (α := α)) poly.verts (Rs.idx poly.faces root)
  let normal := (Gen.projections.polyhedral.normalize (α := α)) origin_poly
  let step := (Gen.projections.polyhedral.sub (α := α)) up ((Gen.projections.polyhedral.scale (α := α)) normal ((Gen.projections.polyhedral.dot (α := α)) up normal))
  let offset_poly := if ((Gen.projections.polyhedral.length (α := α)) step) < (1.0e-12 : α) then (Rs.idx poly.verts (Rs.idx (Rs.idx poly.faces root) (0 : Int))) else ((Gen.projections.polyhedral.add (α := α)) origin_poly step)
  let root_matrix := (Gen.projections.polyhedral.rigid (α := α)) normal origin_poly #[(0.0 : α), (0.0 : α), (0.0 : α)] offset_poly #[(0.0 : α), (1.0 : α), (0.0 : α)]
  let mut verts : (Array (Array α)) := #[]
  let mut faces := Array.replicate (Int.toNat face_count) (Array.replicate (Int.toNat nfv) (0 : Int))
  for slot in Rs.rangeI (0 : Int) nfv do
    let vertex := (Gen.projections.polyhedral.apply (α := α)) root_matrix (Rs.idx poly.verts (Rs.idx (Rs.idx poly.faces root) slot))
    faces := Rs.setIdx faces root (Rs.setIdx (Rs.idx faces root) slot (Int.ofNat verts.size))
    verts := verts.push vertex
  let mut queue : (Array Int) := #[]
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "net") (if (-(2 ^ 31)) ≤ (root + (1 : Int)) ∧ (root + (1 : Int)) ≤ (2 ^ 31 - 1) then Except.ok (root + (1 : Int)) else Except.error ())
  let root_id := t'1
  for (index, parent) in parents.mapIdx fun k x => ((k : Int), x) do
    if parent = root_id then
      queue := queue.push index
  let mut head := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (head < (Int.ofNat queue.size)) then break
    let child := Rs.idx queue head
    head := head + (1 : Int)
    let t'2 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "net") (if 0 ≤ ((Rs.idx parents child) - (1 : Int)) ∧ ((Rs.idx parents child) - (1 : Int)) ≤ (2 ^ 64 - 1) then Except.ok ((Rs.idx parents child) - (1 : Int)) else Except.error ())
    let parent := t'2
    let mut shared : (Array (Int × Int)) := #[]
    for (child_slot, child_vertex) in (Rs.idx poly.faces child).mapIdx fun k x => ((k : Int), x) do
      for (parent_slot, parent_vertex) in (Rs.idx poly.faces parent).mapIdx fun k x => ((k : Int), x) do
        if child_vertex = parent_vertex then
          shared := shared.push (child_slot, parent_slot)
    if (Int.ofNat shared.size) < (2 : Int) then
      throw (Gen.engine.CreateError.IllegalValue "net")
    let (child_a, parent_a) := Rs.idx shared (0 : Int)
    let (child_b, parent_b) := Rs.idx shared (1 : Int)
    let net_a := Rs.idx (Rs.idx faces parent) parent_a
    let net_b := Rs.idx (Rs.idx faces parent) parent_b
    let child_normal := (Gen.projections.polyhedral.normalize (α := α)) ((Gen.projections.polyhedral.centroid (α := α)) poly.verts (Rs.idx poly.faces child))
    let matrix := (Gen.projections.polyhedral.rigid (α := α)) child_normal (Rs.idx poly.verts (Rs.idx (Rs.idx poly.faces child) child_a)) (Rs.idx verts net_a) (Rs.idx poly.verts (Rs.idx (Rs.idx poly.faces child) child_b)) (Rs.idx verts net_b)
    for slot in Rs.rangeI (0 : Int) nfv do
      if slot = child_a then
        faces := Rs.setIdx faces child (Rs.setIdx (Rs.idx faces child) slot net_a)
      else
        if slot = child_b then
          faces := Rs.setIdx faces child (Rs.setIdx (Rs.idx faces child) slot net_b)
        else
          let vertex := (Gen.projections.polyhedral.apply (α := α)) matrix (Rs.idx poly.verts (Rs.idx (Rs.idx poly.faces child) slot))
          faces := Rs.setIdx faces child (Rs.setIdx (Rs.idx faces child) slot (Int.ofNat verts.size))
          verts := verts.push vertex
    let t'3 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "net") (if (-(2 ^ 31)) ≤ (child + (1 : Int)) ∧ (child + (1 : Int)) ≤ (2 ^ 31 - 1) then Except.ok (child + (1 : Int)) else Except.error ())
    let child_id := t'3
    for (index, parent_id) in parents.mapIdx fun k x => ((k : Int), x) do
      if parent_id = child_id then
        queue := queue.push index
  let mut total := (0.0 : α)
  for face in faces do
    total := total + ((Gen.projections.polyhedral.polygon_area (α := α)) verts face)
  let factor := Num.sqrt (((4.0 : α) * (Num.pi : α)) / total)
  let center := (Gen.projections.polyhedral.centroid (α := α)) verts (Rs.idx faces root)
  for t'5 in Rs.rangeI 0 (Int.ofNat verts.size) do
    let t'8 := t'5
    verts := Rs.setIdx verts t'8 ((Gen.projections.polyhedral.scale (α := α)) ((Gen.projections.polyhedral.sub (α := α)) (Rs.idx verts t'8) center) factor)
  return ({ verts := verts, faces := faces } : (Gen.projections.polyhedral.Mesh α))

@[nospecialize] def Gen.projections.polyhedral.assemble {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (spec : (Gen.projections.polyhedral.Spec α)) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Poly α)) := do
  let earth := frame.earth
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
  let ellipsoidal := decide (¬ Num.eq es (0.0 : α))
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth
  let n := Gen.ellipsoid.Ellipsoid.n' (α := α) earth
  let qp := if ellipsoidal = true then ((Gen.projmath.authalic_q (α := α)) (1.0 : α) e one_es) else (0.0 : α)
  let up := (Gen.projections.polyhedral.orient_up (α := α)) spec.orient_lat spec.azi
  let t'1 ← (Gen.projections.polyhedral.unfold (α := α)) spec.mesh spec.parents up
  let net := t'1
  let sph := (Gen.projections.polyhedral.conway (α := α)) spec.mesh.verts spec.mesh.faces true spec.dual
  let face := (Gen.projections.polyhedral.conway (α := α)) net.verts net.faces false spec.dual
  let tris := (sph.zip face).map (fun ((sph_tri, face_tri) : ((Array (Array α)) × (Array (Array α)))) => ({ sph := sph_tri, face := #[#[Rs.idx (Rs.idx face_tri (0 : Int)) (0 : Int), Rs.idx (Rs.idx face_tri (0 : Int)) (1 : Int)], #[Rs.idx (Rs.idx face_tri (1 : Int)) (0 : Int), Rs.idx (Rs.idx face_tri (1 : Int)) (1 : Int)], #[Rs.idx (Rs.idx face_tri (2 : Int)) (0 : Int), Rs.idx (Rs.idx face_tri (2 : Int)) (1 : Int)]] } : (Gen.projections.polyhedral.Tri α)))
  let mut orient_lat := spec.orient_lat
  let mut orient_lon := spec.orient_lon
  let mut azi := spec.azi
  let t'2 ← Gen.engine.Params.number (α := α) params "orient_lat"
  match t'2 with
  | some deg =>
    orient_lat := if ellipsoidal = true then (let phi := Rs.toRadians deg; Rs.toDegrees ((Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) n e one_es qp)) else deg
  | _ =>
    pure ()
  let t'3 ← Gen.engine.Params.number (α := α) params "orient_lon"
  match t'3 with
  | some deg =>
    orient_lon := deg
  | _ =>
    pure ()
  let t'4 ← Gen.engine.Params.number (α := α) params "azi"
  match t'4 with
  | some deg =>
    azi := deg
  | _ =>
    pure ()
  let (orient, orient_inv) := (Gen.projections.polyhedral.orient_matrix (α := α)) orient_lat orient_lon azi
  let mut poly := ({ tris := tris, orient := orient, orient_inv := orient_inv, x_off := (0.0 : α), y_off := (0.0 : α), rq := if ellipsoidal = true then (Num.sqrt ((0.5 : α) * qp)) else (1.0 : α), ellipsoidal := ellipsoidal, n := n, e := e, es := es, one_es := one_es, qp := qp } : (Gen.projections.polyhedral.Poly α))
  let mut t'5 : (Array α) := default
  if ((Gen.engine.Params.flag (α := α) params "lat_0") = true) ∨ ((Gen.engine.Params.flag (α := α) params "lon_0") = true) then
    let lat := if (Gen.engine.Params.flag (α := α) params "lat_0") = true then frame.phi0 else (0.0 : α)
    let lon := if (Gen.engine.Params.flag (α := α) params "lon_0") = true then frame.lam0 else (0.0 : α)
    let t'6 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_0") (Gen.projections.polyhedral.Poly.project_net (α := α) poly lon lat)
    let point := t'6
    t'5 := point
  else
    let root := ((spec.parents.findIdx? (fun (parent : Int) => decide (parent = (0 : Int)))).map Int.ofNat).getD (0 : Int)
    let nfv := (Option.map (fun (x__ : (Array Int)) => Int.ofNat x__.size) (Rs.getO spec.mesh.faces 0)).getD (0 : Int)
    t'5 := (Gen.projections.polyhedral.face_reference (α := α)) poly.tris root nfv spec.bbox_origin
  let t'7 := t'5
  let x_off := Rs.idx t'7 0
  let y_off := Rs.idx t'7 1
  poly := ({ poly with x_off := x_off } : (Gen.projections.polyhedral.Poly α))
  poly := ({ poly with y_off := y_off } : (Gen.projections.polyhedral.Poly α))
  return poly

@[nospecialize] def Gen.projections.polyhedral.dodeca_spec {α : Type} [Num α] (params : Gen.engine.Params) (dual : Bool) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut orient_lon := (-36.0 : α)
  let mut t'1 : (Array Int) := default
  match Gen.engine.Params.text (α := α) params "net" with
  | none =>
    t'1 := (Gen.projections.polyhedral.DSEA (α := α) : (Array Int))
  | some "dsea" =>
    t'1 := (Gen.projections.polyhedral.DSEA (α := α) : (Array Int))
  | some "a5" =>
    orient_lon := (-36.0 : α) - (93.0 : α)
    t'1 := (Gen.projections.polyhedral.DSEA_A5 (α := α) : (Array Int))
  | some "crescent" =>
    t'1 := (Gen.projections.polyhedral.DSEA_CRESCENT (α := α) : (Array Int))
  | some "flower" =>
    t'1 := (Gen.projections.polyhedral.DSEA_FLOWER (α := α) : (Array Int))
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "net")
  let parents := t'1
  if ((Gen.engine.Params.flag (α := α) params "net") = true) ∧ ((Gen.engine.Params.text (α := α) params "net").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "net")
  return ({ mesh := Gen.projections.polyhedral.dodecahedron (α := α), parents := parents, dual := dual, orient_lat := Gen.projections.polyhedral.dodeca_orient_lat (α := α), orient_lon := orient_lon, azi := (240.0 : α), bbox_origin := false } : (Gen.projections.polyhedral.Spec α))

@[nospecialize] def Gen.projections.polyhedral.icosa_spec {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (dual : Bool) (shorthand : Bool) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut spec := ({ mesh := Gen.projections.polyhedral.icosahedron (α := α), parents := (Gen.projections.polyhedral.ISEA (α := α) : (Array Int)), dual := dual, orient_lat := (58.282525588539 : α), orient_lon := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (11.25 : α) else (11.20 : α), azi := (0.0 : α), bbox_origin := true } : (Gen.projections.polyhedral.Spec α))
  if shorthand = true then
    match Gen.engine.Params.text (α := α) params "orient" with
    | none =>
      if (Gen.engine.Params.flag (α := α) params "orient") = true then
        throw (Gen.engine.CreateError.IllegalValue "orient")
    | some "isea" =>
      pure ()
    | some "pole" =>
      spec := ({ spec with orient_lat := (90.0 : α) } : (Gen.projections.polyhedral.Spec α))
      spec := ({ spec with orient_lon := (0.0 : α) } : (Gen.projections.polyhedral.Spec α))
      spec := ({ spec with azi := (0.0 : α) } : (Gen.projections.polyhedral.Spec α))
    | some _ =>
      throw (Gen.engine.CreateError.IllegalValue "orient")
  return spec

@[nospecialize] def Gen.projections.polyhedral.tsea_spec {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut t'1 : (Array Int) := default
  match Gen.engine.Params.text (α := α) params "net" with
  | none =>
    t'1 := (Gen.projections.polyhedral.TSEA (α := α) : (Array Int))
  | some "tsea" =>
    t'1 := (Gen.projections.polyhedral.TSEA (α := α) : (Array Int))
  | some "triangle" =>
    t'1 := (Gen.projections.polyhedral.TSEA_TRIANGLE (α := α) : (Array Int))
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "net")
  let parents := t'1
  if ((Gen.engine.Params.flag (α := α) params "net") = true) ∧ ((Gen.engine.Params.text (α := α) params "net").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "net")
  let t'2 ← Gen.engine.Params.switch (α := α) params "dual"
  return ({ mesh := Gen.projections.polyhedral.tetrahedron (α := α), parents := parents, dual := t'2, orient_lat := (90.0 : α), orient_lon := (0.0 : α), azi := (0.0 : α), bbox_origin := false } : (Gen.projections.polyhedral.Spec α))

end ProjModel
