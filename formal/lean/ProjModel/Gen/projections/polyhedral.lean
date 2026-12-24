-- Written by formal/extract from src/projections/polyhedral.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.polyhedral.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "tsea" | "dsea" => some #["net", "dual", "orient_lat", "orient_lon", "azi"] | "isea" => some #["net", "dual", "orient", "orient_lat", "orient_lon", "azi"] | "ivea" => some #["orient", "orient_lat", "orient_lon", "azi"] | _ => none

def Gen.projections.polyhedral.ATOL {α : Type} [Num α] : α :=
  (1.0e-50 : α)

def Gen.projections.polyhedral.BARY_EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.polyhedral.DSEA {α : Type} [Num α] : (Array Int) :=
  #[(4 : Int), (7 : Int), (8 : Int), (0 : Int), (9 : Int), (10 : Int),
    (3 : Int), (4 : Int), (4 : Int), (5 : Int), (6 : Int), (9 : Int)]

def Gen.projections.polyhedral.DSEA_A5 {α : Type} [Num α] : (Array Int) :=
  #[(4 : Int), (6 : Int), (8 : Int), (9 : Int), (6 : Int), (0 : Int),
    (2 : Int), (12 : Int), (10 : Int), (5 : Int), (7 : Int), (11 : Int)]

def Gen.projections.polyhedral.DSEA_CRESCENT {α : Type} [Num α] : (Array Int) :=
  #[(4 : Int), (3 : Int), (4 : Int), (0 : Int), (4 : Int), (5 : Int),
    (8 : Int), (9 : Int), (4 : Int), (9 : Int), (10 : Int), (9 : Int)]

def Gen.projections.polyhedral.DSEA_FLOWER {α : Type} [Num α] : (Array Int) :=
  #[(4 : Int), (1 : Int), (1 : Int), (0 : Int), (1 : Int), (1 : Int),
    (12 : Int), (12 : Int), (4 : Int), (12 : Int), (12 : Int), (9 : Int)]

def Gen.projections.polyhedral.ISEA {α : Type} [Num α] : (Array Int) :=
  #[(6 : Int), (7 : Int), (8 : Int), (9 : Int), (10 : Int), (11 : Int),
    (12 : Int), (0 : Int), (13 : Int), (14 : Int), (7 : Int), (8 : Int),
    (8 : Int), (9 : Int), (10 : Int), (11 : Int), (12 : Int), (13 : Int),
    (14 : Int), (15 : Int)]

structure Gen.projections.polyhedral.Mesh (α : Type) where
  verts : (Array (Array α))
  faces : (Array (Array Int))
deriving Inhabited

def Gen.projections.polyhedral.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

structure Gen.projections.polyhedral.Tri (α : Type) where
  sph : (Array (Array α))
  face : (Array (Array α))
deriving Inhabited

structure Gen.projections.polyhedral.Poly (α : Type) where
  tris : (Array (Gen.projections.polyhedral.Tri α))
  orient : (Array (Array α))
  orient_inv : (Array (Array α))
  x_off : α
  y_off : α
  rq : α
  ellipsoidal : Bool
  n : α
  e : α
  es : α
  one_es : α
  qp : α
deriving Inhabited

def Gen.projections.polyhedral.mat_vec {α : Type} [Num α] (matrix : (Array (Array α))) (vector : (Array α)) : (Array α) :=
  #[(((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int))), (((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int))), (((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int)))]

def Gen.projections.polyhedral.Poly.to_cart {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (lam : α) (phi : α) : (Array α) :=
  (let auth := if self.ellipsoidal = true then ((Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) self.n self.e self.one_es self.qp) else phi; let geographic := #[(Num.cos auth) * (Num.cos lam), (Num.cos auth) * (Num.sin lam), Num.sin auth]; (Gen.projections.polyhedral.mat_vec (α := α)) self.orient geographic)

def Gen.projections.polyhedral.dot {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : α :=
  (((Rs.idx a (0 : Int)) * (Rs.idx b (0 : Int))) + ((Rs.idx a (1 : Int)) * (Rs.idx b (1 : Int)))) + ((Rs.idx a (2 : Int)) * (Rs.idx b (2 : Int)))

def Gen.projections.polyhedral.cross {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : (Array α) :=
  #[((Rs.idx a (1 : Int)) * (Rs.idx b (2 : Int))) - ((Rs.idx a (2 : Int)) * (Rs.idx b (1 : Int))), ((Rs.idx a (2 : Int)) * (Rs.idx b (0 : Int))) - ((Rs.idx a (0 : Int)) * (Rs.idx b (2 : Int))), ((Rs.idx a (0 : Int)) * (Rs.idx b (1 : Int))) - ((Rs.idx a (1 : Int)) * (Rs.idx b (0 : Int)))]

def Gen.projections.polyhedral.triple {α : Type} [Num α] (a : (Array α)) (b : (Array α)) (c : (Array α)) : α :=
  (Gen.projections.polyhedral.dot (α := α)) a ((Gen.projections.polyhedral.cross (α := α)) b c)

def Gen.projections.polyhedral.find_triangle {α : Type} [Num α] (tris : (Array (Gen.projections.polyhedral.Tri α))) (vector : (Array α)) : (Option Int) := Id.run do
  for (index, tri) in tris.mapIdx fun k x => ((k : Int), x) do
    if ((Gen.projections.polyhedral.dot (α := α)) vector (Rs.idx tri.sph (0 : Int))) ≤ (0.0 : α) then
      continue
    let t1 := (Gen.projections.polyhedral.triple (α := α)) vector (Rs.idx tri.sph (0 : Int)) (Rs.idx tri.sph (1 : Int))
    let t2 := (Gen.projections.polyhedral.triple (α := α)) vector (Rs.idx tri.sph (1 : Int)) (Rs.idx tri.sph (2 : Int))
    let t3 := (Gen.projections.polyhedral.triple (α := α)) vector (Rs.idx tri.sph (2 : Int)) (Rs.idx tri.sph (0 : Int))
    let positive := ((decide (t1 ≥ (0.0 : α))) && (decide (t2 ≥ (0.0 : α)))) && (decide (t3 ≥ (0.0 : α)))
    let negative := ((decide (t1 ≤ (0.0 : α))) && (decide (t2 ≤ (0.0 : α)))) && (decide (t3 ≤ (0.0 : α)))
    if (positive = true) ∨ (negative = true) then
      return some index
  return none

def Gen.projections.polyhedral.bary_to_face {α : Type} [Num α] (bary : (Array α)) (tri : (Array (Array α))) : (Array α) :=
  #[(((Rs.idx bary (0 : Int)) * (Rs.idx (Rs.idx tri (0 : Int)) (0 : Int))) + ((Rs.idx bary (1 : Int)) * (Rs.idx (Rs.idx tri (1 : Int)) (0 : Int)))) + ((Rs.idx bary (2 : Int)) * (Rs.idx (Rs.idx tri (2 : Int)) (0 : Int))), (((Rs.idx bary (0 : Int)) * (Rs.idx (Rs.idx tri (0 : Int)) (1 : Int))) + ((Rs.idx bary (1 : Int)) * (Rs.idx (Rs.idx tri (1 : Int)) (1 : Int)))) + ((Rs.idx bary (2 : Int)) * (Rs.idx (Rs.idx tri (2 : Int)) (1 : Int)))]

def Gen.projections.polyhedral.length {α : Type} [Num α] (vector : (Array α)) : α :=
  Num.hypot (Num.hypot (Rs.idx vector (0 : Int)) (Rs.idx vector (1 : Int))) (Rs.idx vector (2 : Int))

def Gen.projections.polyhedral.scale {α : Type} [Num α] (vector : (Array α)) (factor : α) : (Array α) :=
  #[(Rs.idx vector (0 : Int)) * factor, (Rs.idx vector (1 : Int)) * factor, (Rs.idx vector (2 : Int)) * factor]

def Gen.projections.polyhedral.normalize {α : Type} [Num α] (vector : (Array α)) : (Array α) :=
  (let norm := (Gen.projections.polyhedral.length (α := α)) vector; if Num.eq norm (0.0 : α) then vector else ((Gen.projections.polyhedral.scale (α := α)) vector ((1.0 : α) / norm)))

def Gen.projections.polyhedral.sub {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : (Array α) :=
  #[(Rs.idx a (0 : Int)) - (Rs.idx b (0 : Int)), (Rs.idx a (1 : Int)) - (Rs.idx b (1 : Int)), (Rs.idx a (2 : Int)) - (Rs.idx b (2 : Int))]

def Gen.projections.polyhedral.quadruple {α : Type} [Num α] (a : (Array α)) (b : (Array α)) (c : (Array α)) (d : (Array α)) : (Array α) :=
  (let crossed := (Gen.projections.polyhedral.cross (α := α)) c d; (Gen.projections.polyhedral.sub (α := α)) ((Gen.projections.polyhedral.scale (α := α)) b ((Gen.projections.polyhedral.dot (α := α)) a crossed)) ((Gen.projections.polyhedral.scale (α := α)) a ((Gen.projections.polyhedral.dot (α := α)) b crossed)))

def Gen.projections.polyhedral.sph_area {α : Type} [Num α] (v1 : (Array α)) (v2 : (Array α)) (v3 : (Array α)) : α :=
  (let numerator := (Gen.projections.polyhedral.triple (α := α)) v1 v2 v3; let denominator := (((1.0 : α) + ((Gen.projections.polyhedral.dot (α := α)) v1 v2)) + ((Gen.projections.polyhedral.dot (α := α)) v2 v3)) + ((Gen.projections.polyhedral.dot (α := α)) v3 v1); (2.0 : α) * (Num.atan2 numerator denominator))

def Gen.projections.polyhedral.add {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : (Array α) :=
  #[(Rs.idx a (0 : Int)) + (Rs.idx b (0 : Int)), (Rs.idx a (1 : Int)) + (Rs.idx b (1 : Int)), (Rs.idx a (2 : Int)) + (Rs.idx b (2 : Int))]

def Gen.projections.polyhedral.vector_difference {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : α :=
  (let apart := (Gen.projections.polyhedral.length (α := α)) ((Gen.projections.polyhedral.sub (α := α)) a b); let together := (Gen.projections.polyhedral.length (α := α)) ((Gen.projections.polyhedral.add (α := α)) a b); apart / (Num.hypot apart together))

def Gen.projections.polyhedral.snyder_fwd {α : Type} [Num α] (vector : (Array α)) (sph : (Array (Array α))) (face : (Array (Array α))) : (Array α) := Id.run do
  let (a, b, c) := (Rs.idx sph (0 : Int), Rs.idx sph (1 : Int), Rs.idx sph (2 : Int))
  let zed := (Gen.projections.polyhedral.normalize (α := α)) ((Gen.projections.polyhedral.sub (α := α)) vector a)
  let mut pole := (Gen.projections.polyhedral.normalize (α := α)) ((Gen.projections.polyhedral.quadruple (α := α)) a zed b c)
  if (((Gen.projections.polyhedral.dot (α := α)) pole b) + ((Gen.projections.polyhedral.dot (α := α)) pole c)) < (0.0 : α) then
    pole := #[-(Rs.idx pole (0 : Int)), -(Rs.idx pole (1 : Int)), -(Rs.idx pole (2 : Int))]
  let height := ((Gen.projections.polyhedral.vector_difference (α := α)) a vector) / ((Gen.projections.polyhedral.vector_difference (α := α)) a pole)
  let area_abc := (Gen.projections.polyhedral.sph_area (α := α)) a b c
  let scaled := height / area_abc
  let bary := #[(1.0 : α) - height, scaled * ((Gen.projections.polyhedral.sph_area (α := α)) a pole c), scaled * ((Gen.projections.polyhedral.sph_area (α := α)) a b pole)]
  return (Gen.projections.polyhedral.bary_to_face (α := α)) bary face

def Gen.projections.polyhedral.Poly.project_net {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Array α)) := do
  let vector := Gen.projections.polyhedral.Poly.to_cart (α := α) self lam phi
  let t'1 ← Rs.okOr ((Gen.projections.polyhedral.find_triangle (α := α)) self.tris vector) Gen.engine.TransformError.OutsideDomain
  let index := t'1
  let tri := Rs.idx self.tris index
  return (Gen.projections.polyhedral.snyder_fwd (α := α)) vector tri.sph tri.face

def Gen.projections.polyhedral.Poly.forward {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Gen.projections.polyhedral.Poly.project_net (α := α) self lam phi
  let point := t'1
  return (((Rs.idx point (0 : Int)) - self.x_off) * self.rq, ((Rs.idx point (1 : Int)) - self.y_off) * self.rq)

def Gen.projections.polyhedral.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.polyhedral.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

def Gen.projections.polyhedral.aatan2 {α : Type} [Num α] (north : α) (east : α) : α :=
  if ((Num.abs north) < (Gen.projections.polyhedral.ATOL (α := α) : α)) ∧ ((Num.abs east) < (Gen.projections.polyhedral.ATOL (α := α) : α)) then (0.0 : α) else (Num.atan2 north east)

def Gen.projections.polyhedral.Poly.to_lonlat {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (vector : (Array α)) : (Except Gen.engine.TransformError (α × α)) := do
  let geographic := (Gen.projections.polyhedral.mat_vec (α := α)) self.orient_inv vector
  let t'1 ← (Gen.projections.polyhedral.aasin (α := α)) (Rs.idx geographic (2 : Int))
  let auth := t'1
  let phi := if self.ellipsoidal = true then ((Gen.projmath.authalic_inverse (α := α)) auth self.n self.e self.es self.one_es self.qp) else auth
  return ((Gen.projections.polyhedral.aatan2 (α := α)) (Rs.idx geographic (1 : Int)) (Rs.idx geographic (0 : Int)), phi)

def Gen.projections.polyhedral.face_to_bary {α : Type} [Num α] (point : (Array α)) (tri : (Array (Array α))) : (Array α) :=
  (let d31 := #[(Rs.idx (Rs.idx tri (0 : Int)) (0 : Int)) - (Rs.idx (Rs.idx tri (2 : Int)) (0 : Int)), (Rs.idx (Rs.idx tri (0 : Int)) (1 : Int)) - (Rs.idx (Rs.idx tri (2 : Int)) (1 : Int))]; let d23 := #[(Rs.idx (Rs.idx tri (2 : Int)) (0 : Int)) - (Rs.idx (Rs.idx tri (1 : Int)) (0 : Int)), (Rs.idx (Rs.idx tri (2 : Int)) (1 : Int)) - (Rs.idx (Rs.idx tri (1 : Int)) (1 : Int))]; let d3p := #[(Rs.idx point (0 : Int)) - (Rs.idx (Rs.idx tri (2 : Int)) (0 : Int)), (Rs.idx point (1 : Int)) - (Rs.idx (Rs.idx tri (2 : Int)) (1 : Int))]; let det := ((Rs.idx d23 (0 : Int)) * (Rs.idx d31 (1 : Int))) - ((Rs.idx d23 (1 : Int)) * (Rs.idx d31 (0 : Int))); let b0 := (((Rs.idx d23 (0 : Int)) * (Rs.idx d3p (1 : Int))) - ((Rs.idx d23 (1 : Int)) * (Rs.idx d3p (0 : Int)))) / det; let b1 := (((Rs.idx d31 (0 : Int)) * (Rs.idx d3p (1 : Int))) - ((Rs.idx d31 (1 : Int)) * (Rs.idx d3p (0 : Int)))) / det; #[b0, b1, (1.0 : α) - (b0 + b1)])

def Gen.projections.polyhedral.angle {α : Type} [Num α] (a : (Array α)) (b : (Array α)) : α :=
  (let scaled_a := (Gen.projections.polyhedral.scale (α := α)) a ((Gen.projections.polyhedral.length (α := α)) b); let scaled_b := (Gen.projections.polyhedral.scale (α := α)) b ((Gen.projections.polyhedral.length (α := α)) a); (2.0 : α) * (Num.atan2 ((Gen.projections.polyhedral.length (α := α)) ((Gen.projections.polyhedral.sub (α := α)) scaled_a scaled_b)) ((Gen.projections.polyhedral.length (α := α)) ((Gen.projections.polyhedral.add (α := α)) scaled_a scaled_b))))

def Gen.projections.polyhedral.lerp {α : Type} [Num α] (a : (Array α)) (b : (Array α)) (t : α) : (Array α) :=
  #[(Rs.idx a (0 : Int)) + (t * ((Rs.idx b (0 : Int)) - (Rs.idx a (0 : Int)))), (Rs.idx a (1 : Int)) + (t * ((Rs.idx b (1 : Int)) - (Rs.idx a (1 : Int)))), (Rs.idx a (2 : Int)) + (t * ((Rs.idx b (2 : Int)) - (Rs.idx a (2 : Int))))]

def Gen.projections.polyhedral.slerp {α : Type} [Num α] (a : (Array α)) (b : (Array α)) (t : α) : (Array α) := Id.run do
  let gamma := (Gen.projections.polyhedral.angle (α := α)) a b
  if Num.eq gamma (0.0 : α) then
    return (Gen.projections.polyhedral.lerp (α := α)) a b t
  let sine := Num.sin gamma
  let weight_a := (Num.sin (((1.0 : α) - t) * gamma)) / sine
  let weight_b := (Num.sin (t * gamma)) / sine
  return (Gen.projections.polyhedral.add (α := α)) ((Gen.projections.polyhedral.scale (α := α)) a weight_a) ((Gen.projections.polyhedral.scale (α := α)) b weight_b)

def Gen.projections.polyhedral.snyder_inv {α : Type} [Num α] (point : (Array α)) (face : (Array (Array α))) (sph : (Array (Array α))) : (Array α) := Id.run do
  let (a, b, c) := (Rs.idx sph (0 : Int), Rs.idx sph (1 : Int), Rs.idx sph (2 : Int))
  let bary := (Gen.projections.polyhedral.face_to_bary (α := α)) point face
  let THRESHOLD : α := (1.0 : α) - (1.0e-14 : α)
  if (Rs.idx bary (0 : Int)) > THRESHOLD then
    return a
  if (Rs.idx bary (1 : Int)) > THRESHOLD then
    return b
  if (Rs.idx bary (2 : Int)) > THRESHOLD then
    return c
  let cross_bc := (Gen.projections.polyhedral.cross (α := α)) b c
  let area_abc := (Gen.projections.polyhedral.sph_area (α := α)) a b c
  let height := (1.0 : α) - (Rs.idx bary (0 : Int))
  let ratio := (Rs.idx bary (2 : Int)) / height
  let alpha := ratio * area_abc
  let sine := Num.sin alpha
  let half := Num.sin (alpha / (2.0 : α))
  let chord := ((2.0 : α) * half) * half
  let c01 := (Gen.projections.polyhedral.dot (α := α)) a b
  let c12 := (Gen.projections.polyhedral.dot (α := α)) b c
  let c20 := (Gen.projections.polyhedral.dot (α := α)) c a
  let s12 := (Gen.projections.polyhedral.length (α := α)) cross_bc
  let triple_product := (Gen.projections.polyhedral.dot (α := α)) a cross_bc
  let f_term := (sine * triple_product) + (chord * ((c01 * c12) - c20))
  let g_term := (chord * s12) * ((1.0 : α) + c01)
  let along := ((2.0 : α) / (Num.acos (Rs.clampF c12 (-1.0 : α) (1.0 : α)))) * (Num.atan2 g_term f_term)
  let edge := (Gen.projections.polyhedral.slerp (α := α)) b c along
  let span := (Gen.projections.polyhedral.vector_difference (α := α)) a edge
  let travel := (Num.asin (height * span)) / (Num.asin span)
  return (Gen.projections.polyhedral.slerp (α := α)) a edge travel

def Gen.projections.polyhedral.Poly.inverse {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let point := #[(x / self.rq) + self.x_off, (y / self.rq) + self.y_off]
  for tri in self.tris do
    let bary := (Gen.projections.polyhedral.face_to_bary (α := α)) point tri.face
    if (((Rs.idx bary (0 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α))) ∧ ((Rs.idx bary (1 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α)))) ∧ ((Rs.idx bary (2 : Int)) ≥ (-(Gen.projections.polyhedral.BARY_EPS (α := α) : α))) then
      let vector := (Gen.projections.polyhedral.snyder_inv (α := α)) point tri.face tri.sph
      return (← Gen.projections.polyhedral.Poly.to_lonlat (α := α) self vector)
  throw Gen.engine.TransformError.OutsideDomain

structure Gen.projections.polyhedral.Spec (α : Type) where
  mesh : (Gen.projections.polyhedral.Mesh α)
  parents : (Array Int)
  dual : Bool
  orient_lat : α
  orient_lon : α
  azi : α
  bbox_origin : Bool
deriving Inhabited

def Gen.projections.polyhedral.TSEA {α : Type} [Num α] : (Array Int) :=
  #[(2 : Int), (3 : Int), (0 : Int), (3 : Int)]

def Gen.projections.polyhedral.TSEA_TRIANGLE {α : Type} [Num α] : (Array Int) :=
  #[(3 : Int), (3 : Int), (0 : Int), (3 : Int)]

def Gen.projections.polyhedral.apply {α : Type} [Num α] (matrix : (Array (Array α))) (vector : (Array α)) : (Array α) :=
  #[((((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int)))) + (Rs.idx (Rs.idx matrix (0 : Int)) (3 : Int)), ((((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int)))) + (Rs.idx (Rs.idx matrix (1 : Int)) (3 : Int)), ((((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * (Rs.idx vector (0 : Int))) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * (Rs.idx vector (1 : Int)))) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * (Rs.idx vector (2 : Int)))) + (Rs.idx (Rs.idx matrix (2 : Int)) (3 : Int))]

def Gen.projections.polyhedral.dodeca_orient_lat {α : Type} [Num α] : α :=
  (let A : α := (0.809016994374947424102293417183 : α); Rs.toDegrees (Num.atan (((1.0 : α) + ((2.0 : α) * A)) / (2.0 : α))))

def Gen.projections.polyhedral.mesh {α : Type} [Num α] (verts : (Array (Array α))) (faces : (Array (Array Int))) : (Gen.projections.polyhedral.Mesh α) :=
  ({ verts := verts, faces := faces.map (fun (face : (Array Int)) => face) } : (Gen.projections.polyhedral.Mesh α))

def Gen.projections.polyhedral.dodecahedron {α : Type} [Num α] : (Gen.projections.polyhedral.Mesh α) :=
  (let A : α := (0.809016994374947424102293417183 : α); let B : α := (0.577350269189625764509148780502 : α); let z_ring := (((4.0 : α) * A) - (1.0 : α)) / (3.0 : α); (Gen.projections.polyhedral.mesh (α := α)) #[#[(0.0 : α), (0.0 : α), (1.0 : α)], #[(2.0 : α) / (3.0 : α), (0.0 : α), z_ring], #[z_ring, B, (1.0 : α) / (3.0 : α)], #[((2.0 : α) - ((2.0 : α) * A)) / (3.0 : α), ((2.0 : α) * A) * B, (1.0 : α) / (3.0 : α)], #[(-1.0 : α) / (3.0 : α), B, z_ring], #[(-1.0 : α) / (3.0 : α), -B, z_ring],
    #[z_ring, -B, (1.0 : α) / (3.0 : α)], #[((1.0 : α) + ((2.0 : α) * A)) / (3.0 : α), (((2.0 : α) * A) - (1.0 : α)) * B, (-1.0 : α) / (3.0 : α)], #[(((2.0 : α) * A) - (2.0 : α)) / (3.0 : α), ((2.0 : α) * A) * B, (-1.0 : α) / (3.0 : α)], #[(-((1.0 : α) + ((2.0 : α) * A))) / (3.0 : α), (((2.0 : α) * A) - (1.0 : α)) * B, (1.0 : α) / (3.0 : α)], #[((2.0 : α) - ((2.0 : α) * A)) / (3.0 : α), ((-2.0 : α) * A) * B, (1.0 : α) / (3.0 : α)], #[((1.0 : α) + ((2.0 : α) * A)) / (3.0 : α), (-(((2.0 : α) * A) - (1.0 : α))) * B, (-1.0 : α) / (3.0 : α)],
    #[(1.0 : α) / (3.0 : α), B, -z_ring], #[-z_ring, B, (-1.0 : α) / (3.0 : α)], #[(-((1.0 : α) + ((2.0 : α) * A))) / (3.0 : α), (-(((2.0 : α) * A) - (1.0 : α))) * B, (1.0 : α) / (3.0 : α)], #[(((2.0 : α) * A) - (2.0 : α)) / (3.0 : α), ((-2.0 : α) * A) * B, (-1.0 : α) / (3.0 : α)], #[(1.0 : α) / (3.0 : α), -B, -z_ring], #[(0.0 : α), (0.0 : α), (-1.0 : α)],
    #[(-2.0 : α) / (3.0 : α), (0.0 : α), -z_ring], #[-z_ring, -B, (-1.0 : α) / (3.0 : α)]] #[#[(0 : Int), (1 : Int), (2 : Int), (3 : Int), (4 : Int)], #[(3 : Int), (8 : Int), (13 : Int), (9 : Int), (4 : Int)], #[(0 : Int), (4 : Int), (9 : Int), (14 : Int), (5 : Int)], #[(0 : Int), (5 : Int), (10 : Int), (6 : Int), (1 : Int)], #[(1 : Int), (6 : Int), (11 : Int), (7 : Int), (2 : Int)], #[(2 : Int), (7 : Int), (12 : Int), (8 : Int), (3 : Int)],
    #[(9 : Int), (13 : Int), (18 : Int), (19 : Int), (14 : Int)], #[(5 : Int), (14 : Int), (19 : Int), (15 : Int), (10 : Int)], #[(6 : Int), (10 : Int), (15 : Int), (16 : Int), (11 : Int)], #[(7 : Int), (11 : Int), (16 : Int), (17 : Int), (12 : Int)], #[(8 : Int), (12 : Int), (17 : Int), (18 : Int), (13 : Int)], #[(15 : Int), (19 : Int), (18 : Int), (17 : Int), (16 : Int)]])

def Gen.projections.polyhedral.dodeca_spec {α : Type} [Num α] (params : Gen.engine.Params) (dual : Bool) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut orient_lon := (-36.0 : α)
  let mut t'1 : (Array Int) := default
  match Gen.engine.Params.text (α := α) params "net" with
  | .none =>
    t'1 := (Gen.projections.polyhedral.DSEA (α := α) : (Array Int))
  | .some "dsea" =>
    t'1 := (Gen.projections.polyhedral.DSEA (α := α) : (Array Int))
  | .some "a5" =>
    orient_lon := (-36.0 : α) - (93.0 : α)
    t'1 := (Gen.projections.polyhedral.DSEA_A5 (α := α) : (Array Int))
  | .some "crescent" =>
    t'1 := (Gen.projections.polyhedral.DSEA_CRESCENT (α := α) : (Array Int))
  | .some "flower" =>
    t'1 := (Gen.projections.polyhedral.DSEA_FLOWER (α := α) : (Array Int))
  | .some _ =>
    throw (Gen.engine.CreateError.IllegalValue "net")
  let parents := t'1
  if ((Gen.engine.Params.flag (α := α) params "net") = true) ∧ ((Gen.engine.Params.text (α := α) params "net").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "net")
  return ({ mesh := Gen.projections.polyhedral.dodecahedron (α := α), parents := parents, dual := dual, orient_lat := Gen.projections.polyhedral.dodeca_orient_lat (α := α), orient_lon := orient_lon, azi := (240.0 : α), bbox_origin := false } : (Gen.projections.polyhedral.Spec α))

def Gen.projections.polyhedral.face_reference {α : Type} [Num α] (tris : (Array (Gen.projections.polyhedral.Tri α))) (face : Int) (nfv : Int) (bbox : Bool) : (Array α) := Id.run do
  let fan := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (nfv * (2 : Int)))
  let start := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (fan * face))
  let end' := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (start + fan))) (Int.ofNat tris.size)
  let mut sum_x := (0.0 : α)
  let mut sum_y := (0.0 : α)
  let mut min_x := (Num.infinity : α)
  let mut max_x := (-Num.infinity : α)
  let mut min_y := (Num.infinity : α)
  let mut max_y := (-Num.infinity : α)
  let mut count := (0.0 : α)
  for tri in Rs.slice tris start end' do
    for corner in tri.face do
      sum_x := sum_x + (Rs.idx corner (0 : Int))
      sum_y := sum_y + (Rs.idx corner (1 : Int))
      min_x := Num.min min_x (Rs.idx corner (0 : Int))
      max_x := Num.max max_x (Rs.idx corner (0 : Int))
      min_y := Num.min min_y (Rs.idx corner (1 : Int))
      max_y := Num.max max_y (Rs.idx corner (1 : Int))
      count := count + (1.0 : α)
  if bbox = true then
    return #[(0.5 : α) * (min_x + max_x), (0.5 : α) * (min_y + max_y)]
  else
    if Num.eq count (0.0 : α) then
      return #[(0.0 : α), (0.0 : α)]
    else
      return #[sum_x / count, sum_y / count]

def Gen.projections.polyhedral.icosahedron {α : Type} [Num α] : (Gen.projections.polyhedral.Mesh α) :=
  (let A : α := (0.894427190999915878564 : α); let B : α := (0.447213595499957939282 : α); let C72 : α := (0.309016994374947424102 : α); let S72 : α := (0.951056516295153572116 : α); let C36 : α := (0.809016994374947424102 : α); let S36 : α := (0.587785252292473129169 : α); (Gen.projections.polyhedral.mesh (α := α)) #[#[(0.0 : α), (0.0 : α), (1.0 : α)], #[-A, (0.0 : α), B], #[(-A) * C72, (-A) * S72, B], #[A * C36, (-A) * S36, B], #[A * C36, A * S36, B], #[(-A) * C72, A * S72, B],
    #[(-A) * C36, (-A) * S36, -B], #[A * C72, (-A) * S72, -B], #[A, (0.0 : α), -B], #[A * C72, A * S72, -B], #[(-A) * C36, A * S36, -B], #[(0.0 : α), (0.0 : α), (-1.0 : α)]] #[#[(0 : Int), (1 : Int), (2 : Int)], #[(0 : Int), (2 : Int), (3 : Int)], #[(0 : Int), (3 : Int), (4 : Int)], #[(0 : Int), (4 : Int), (5 : Int)], #[(0 : Int), (5 : Int), (1 : Int)], #[(1 : Int), (6 : Int), (2 : Int)],
    #[(2 : Int), (7 : Int), (3 : Int)], #[(3 : Int), (8 : Int), (4 : Int)], #[(4 : Int), (9 : Int), (5 : Int)], #[(5 : Int), (10 : Int), (1 : Int)], #[(6 : Int), (7 : Int), (2 : Int)], #[(7 : Int), (8 : Int), (3 : Int)],
    #[(8 : Int), (9 : Int), (4 : Int)], #[(9 : Int), (10 : Int), (5 : Int)], #[(10 : Int), (6 : Int), (1 : Int)], #[(11 : Int), (7 : Int), (6 : Int)], #[(11 : Int), (8 : Int), (7 : Int)], #[(11 : Int), (9 : Int), (8 : Int)],
    #[(11 : Int), (10 : Int), (9 : Int)], #[(11 : Int), (6 : Int), (10 : Int)]])

def Gen.projections.polyhedral.icosa_spec {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (dual : Bool) (shorthand : Bool) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut spec := ({ mesh := Gen.projections.polyhedral.icosahedron (α := α), parents := (Gen.projections.polyhedral.ISEA (α := α) : (Array Int)), dual := dual, orient_lat := (58.282525588539 : α), orient_lon := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (11.25 : α) else (11.20 : α), azi := (0.0 : α), bbox_origin := true } : (Gen.projections.polyhedral.Spec α))
  if shorthand = true then
    match Gen.engine.Params.text (α := α) params "orient" with
    | .none =>
      if (Gen.engine.Params.flag (α := α) params "orient") = true then
        throw (Gen.engine.CreateError.IllegalValue "orient")
    | .some "isea" =>
      pure ()
    | .some "pole" =>
      spec := ({ spec with orient_lat := (90.0 : α) } : (Gen.projections.polyhedral.Spec α))
      spec := ({ spec with orient_lon := (0.0 : α) } : (Gen.projections.polyhedral.Spec α))
      spec := ({ spec with azi := (0.0 : α) } : (Gen.projections.polyhedral.Spec α))
    | .some _ =>
      throw (Gen.engine.CreateError.IllegalValue "orient")
  return spec

def Gen.projections.polyhedral.orient_matrix {α : Type} [Num α] (lat_deg : α) (lon_deg : α) (azi_deg : α) : ((Array (Array α)) × (Array (Array α))) :=
  (let lat := Rs.toRadians lat_deg; let lon := Rs.toRadians lon_deg; let azi := Rs.toRadians azi_deg; let alpha := (Rs.fracPi2 : α) - lat; let (ca, sa) := (Num.cos alpha, Num.sin alpha); let (cl, sl) := (Num.cos lon, Num.sin lon); let (cz, sz) := (Num.cos azi, Num.sin azi); let r00 := ca * cl; let r01 := ca * sl; let r02 := -sa; let r10 := -sl; let r11 := cl; let r20 := sa * cl; let r21 := sa * sl; let r22 := ca; let orient := #[#[(cz * r00) - (sz * r10), (cz * r01) - (sz * r11), cz * r02], #[(sz * r00) + (cz * r10), (sz * r01) + (cz * r11), sz * r02], #[r20, r21, r22]]; let orient_inv := #[#[Rs.idx (Rs.idx orient (0 : Int)) (0 : Int), Rs.idx (Rs.idx orient (1 : Int)) (0 : Int), Rs.idx (Rs.idx orient (2 : Int)) (0 : Int)], #[Rs.idx (Rs.idx orient (0 : Int)) (1 : Int), Rs.idx (Rs.idx orient (1 : Int)) (1 : Int), Rs.idx (Rs.idx orient (2 : Int)) (1 : Int)], #[Rs.idx (Rs.idx orient (0 : Int)) (2 : Int), Rs.idx (Rs.idx orient (1 : Int)) (2 : Int), Rs.idx (Rs.idx orient (2 : Int)) (2 : Int)]]; (orient, orient_inv))

def Gen.projections.polyhedral.orient_up {α : Type} [Num α] (lat_deg : α) (azi_deg : α) : (Array α) :=
  (let lat := Rs.toRadians lat_deg; let azi := Rs.toRadians azi_deg; #[(-(Num.cos azi)) * (Num.cos lat), (-(Num.sin azi)) * (Num.cos lat), Num.sin lat])

def Gen.projections.polyhedral.polygon_area {α : Type} [Num α] (verts : (Array (Array α))) (face : (Array Int)) : α := Id.run do
  let mut area := (0.0 : α)
  let nfv := Int.ofNat face.size
  for slot in Rs.rangeI (0 : Int) nfv do
    let start := Rs.idx verts (Rs.idx face slot)
    let end' := Rs.idx verts (Rs.idx face (Int.tmod (slot + (1 : Int)) nfv))
    area := area + (((Rs.idx start (0 : Int)) * (Rs.idx end' (1 : Int))) - ((Rs.idx start (1 : Int)) * (Rs.idx end' (0 : Int))))
  return (Num.abs area) * (0.5 : α)

def Gen.projections.polyhedral.rigid {α : Type} [Num α] (normal : (Array α)) (poly_a : (Array α)) (net_a : (Array α)) (poly_b : (Array α)) (net_b : (Array α)) : (Array (Array α)) :=
  (let axis_u := (Gen.projections.polyhedral.normalize (α := α)) ((Gen.projections.polyhedral.sub (α := α)) poly_b poly_a); let axis_v := (Gen.projections.polyhedral.cross (α := α)) normal axis_u; let edge := (Gen.projections.polyhedral.normalize (α := α)) ((Gen.projections.polyhedral.sub (α := α)) net_b net_a); let row0 := (Gen.projections.polyhedral.sub (α := α)) ((Gen.projections.polyhedral.scale (α := α)) axis_u (Rs.idx edge (0 : Int))) ((Gen.projections.polyhedral.scale (α := α)) axis_v (Rs.idx edge (1 : Int))); let row1 := (Gen.projections.polyhedral.add (α := α)) ((Gen.projections.polyhedral.scale (α := α)) axis_u (Rs.idx edge (1 : Int))) ((Gen.projections.polyhedral.scale (α := α)) axis_v (Rs.idx edge (0 : Int))); let shift0 := (Rs.idx net_a (0 : Int)) - ((Gen.projections.polyhedral.dot (α := α)) row0 poly_a); let shift1 := (Rs.idx net_a (1 : Int)) - ((Gen.projections.polyhedral.dot (α := α)) row1 poly_a); #[#[Rs.idx row0 (0 : Int), Rs.idx row0 (1 : Int), Rs.idx row0 (2 : Int), shift0], #[Rs.idx row1 (0 : Int), Rs.idx row1 (1 : Int), Rs.idx row1 (2 : Int), shift1], #[(0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α)], #[(0.0 : α), (0.0 : α), (0.0 : α), (1.0 : α)]])

def Gen.projections.polyhedral.tetrahedron {α : Type} [Num α] : (Gen.projections.polyhedral.Mesh α) :=
  (let A : α := (0.9428090415820635 : α); let B : α := (0.8164965809277260 : α); (Gen.projections.polyhedral.mesh (α := α)) #[#[(0.0 : α), (0.0 : α), (1.0 : α)], #[(0.5 : α) * A, B, (-1.0 : α) / (3.0 : α)], #[(0.5 : α) * A, -B, (-1.0 : α) / (3.0 : α)], #[-A, (0.0 : α), (-1.0 : α) / (3.0 : α)]] #[#[(0 : Int), (3 : Int), (2 : Int)], #[(0 : Int), (2 : Int), (1 : Int)], #[(1 : Int), (2 : Int), (3 : Int)], #[(0 : Int), (1 : Int), (3 : Int)]])

def Gen.projections.polyhedral.tsea_spec {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.projections.polyhedral.Spec α)) := do
  let mut t'1 : (Array Int) := default
  match Gen.engine.Params.text (α := α) params "net" with
  | .none =>
    t'1 := (Gen.projections.polyhedral.TSEA (α := α) : (Array Int))
  | .some "tsea" =>
    t'1 := (Gen.projections.polyhedral.TSEA (α := α) : (Array Int))
  | .some "triangle" =>
    t'1 := (Gen.projections.polyhedral.TSEA_TRIANGLE (α := α) : (Array Int))
  | .some _ =>
    throw (Gen.engine.CreateError.IllegalValue "net")
  let parents := t'1
  if ((Gen.engine.Params.flag (α := α) params "net") = true) ∧ ((Gen.engine.Params.text (α := α) params "net").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "net")
  return ({ mesh := Gen.projections.polyhedral.tetrahedron (α := α), parents := parents, dual := Gen.engine.Params.flag (α := α) params "dual", orient_lat := (90.0 : α), orient_lon := (0.0 : α), azi := (0.0 : α), bbox_origin := false } : (Gen.projections.polyhedral.Spec α))

end ProjModel
