-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.coord
import ProjModel.Gen.tmerc

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.interrupted.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "interrupted" then (some #["base", "gores"]) else none

structure Gen.projections.interrupted.ExactTmerc (α : Type) where
  tmerc : (Gen.tmerc.Tmerc α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.interrupted.ExactTmerc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.interrupted.ExactTmerc.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.tmerc coord.x coord.y)
  let projected := t'1
  return ({ x := projected.east, y := projected.north, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.interrupted.ExactTmerc.input_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.interrupted.ExactTmerc.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := coord.x, north := coord.y } : (Gen.coord.Projected α)))
  let geographic := t'1
  return ({ x := Rs.toRadians geographic.lon_deg, y := Rs.toRadians geographic.lat_deg, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.interrupted.ExactTmerc.output_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.interrupted.ExactTmerc.toStep {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (Gen.engine.Step α) where
  forward := Gen.projections.interrupted.ExactTmerc.forward (α := α) self
  inverse := Gen.projections.interrupted.ExactTmerc.inverse (α := α) self
  input_kind := Gen.projections.interrupted.ExactTmerc.input_kind (α := α) self
  output_kind := Gen.projections.interrupted.ExactTmerc.output_kind (α := α) self

structure Gen.projections.interrupted.Interrupted (α : Type) where
  base : (Gen.engine.Step α)
  a : α
  ra : α
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

def Gen.projections.interrupted.gore_index {α : Type} [Num α] (borders : (Array α)) (value : α) : (Option Int) :=
  (borders.findIdx? (fun (border : α) => decide (value ≤ border))).map Int.ofNat

def Gen.projections.interrupted.Interrupted.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut center_lam := (0.0 : α)
  let mut center_x := (0.0 : α)
  match (Gen.projections.interrupted.gore_index (α := α)) self.lam_borders lam with
  | .some index =>
    center_lam := Rs.idx self.lam_centers index
    center_x := Rs.idx self.x_centers index
  | _ =>
    pure ()
  let t'1 ← self.base.forward ((Gen.engine.Coord.xy (α := α)) (lam - center_lam) phi)
  let projected := t'1
  return ((projected.x * self.ra) + center_x, projected.y * self.ra)

def Gen.projections.interrupted.Interrupted.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut center_lam := (0.0 : α)
  let mut center_x := (0.0 : α)
  let mut start_lam := (0.0 : α)
  let mut end_lam := (0.0 : α)
  match (Gen.projections.interrupted.gore_index (α := α)) self.x_borders x with
  | .some index =>
    center_lam := Rs.idx self.lam_centers index
    center_x := Rs.idx self.x_centers index
    let last := decide ((index + (1 : Int)) = (Int.ofNat self.x_borders.size))
    end_lam := if last = true then (Num.pi : α) else (Rs.idx self.lam_borders index)
    start_lam := if index = (0 : Int) then (-(Num.pi : α)) else (Rs.idx self.lam_borders (index - (1 : Int)))
  | _ =>
    pure ()
  let t'1 ← self.base.inverse ((Gen.engine.Coord.xy (α := α)) ((x - center_x) * self.a) (y * self.a))
  let geographic := t'1
  let lam := geographic.x + center_lam
  if (lam > end_lam) ∨ (lam < start_lam) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, geographic.y)

structure Gen.projections.interrupted.Layout (α : Type) where
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

structure Gen.projections.interrupted.SphereTmerc (α : Type) where
  operation : (Gen.engine.Operation α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.interrupted.SphereTmerc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.interrupted.SphereTmerc.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.engine.Operation.forward (α := α) self.operation coord

def Gen.projections.interrupted.SphereTmerc.input_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.interrupted.SphereTmerc.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.engine.Operation.inverse (α := α) self.operation coord

def Gen.projections.interrupted.SphereTmerc.output_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.interrupted.SphereTmerc.toStep {α : Type} [Num α] (self : (Gen.projections.interrupted.SphereTmerc α)) : (Gen.engine.Step α) where
  forward := Gen.projections.interrupted.SphereTmerc.forward (α := α) self
  inverse := Gen.projections.interrupted.SphereTmerc.inverse (α := α) self
  input_kind := Gen.projections.interrupted.SphereTmerc.input_kind (α := α) self
  output_kind := Gen.projections.interrupted.SphereTmerc.output_kind (α := α) self

def Gen.projections.interrupted.child_frame {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Frame α) := Id.run do
  let mut child := frame
  child := ({ child with lam0 := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with phi0 := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with x0 := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with y0 := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with z0 := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with from_greenwich := (0.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with geoc := false } : (Gen.engine.Frame α))
  child := ({ child with over := true } : (Gen.engine.Frame α))
  child := ({ child with to_meter := (1.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with fr_meter := (1.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with vto_meter := (1.0 : α) } : (Gen.engine.Frame α))
  child := ({ child with vfr_meter := (1.0 : α) } : (Gen.engine.Frame α))
  return child

def Gen.projections.interrupted.equal_gore_count {α : Type} [Num α] (value : α) : (Except Gen.engine.CreateError Int) := do
  if (¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  let truncated := Num.trunc value
  if truncated > (1000000.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  return Rs.satInt 0 (2 ^ 64 - 1) truncated

def Gen.projections.interrupted.format_f64 {α : Type} [Num α] (value : α) : String :=
  "{value:?}"

def Gen.projections.interrupted.parse_gore_list {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError (Array α)) := do
  let mut sizes : (Array α) := #[]
  for piece in Rs.split text (Rs.pChar ',') do
    if piece.isEmpty = true then
      continue
    let token := Rs.trim piece
    if token.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "gores")
    let t'1 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "gores") (Rs.parseF token : Except Unit α)
    let value := t'1
    if ¬ ((Num.isFinite value) = true) then
      throw (Gen.engine.CreateError.IllegalValue "gores")
    sizes := sizes.push value
  return sizes

def Gen.projections.interrupted.gore_sizes {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Array α)) := do
  let mut t'1 : (Array α) := default
  if (Gen.engine.Params.flag (α := α) params "gores") = true then
    let t'2 ← (Gen.projections.interrupted.parse_gore_list (α := α)) ((Gen.engine.Params.text (α := α) params "gores").getD "")
    t'1 := t'2
  else
    t'1 := #[(3.0 : α)]
  let mut sizes := t'1
  if (Int.ofNat sizes.size) = (1 : Int) then
    let t'3 ← (Gen.projections.interrupted.equal_gore_count (α := α)) (Rs.idx sizes (0 : Int))
    let count := t'3
    sizes := Array.replicate (Int.toNat count) (1.0 : α)
  if sizes.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  return sizes

def Gen.projections.interrupted.layout {α : Type} [Num α] (base : (Gen.engine.Step α)) (sizes : (Array α)) (ra : α) : (Except Gen.engine.CreateError (Gen.projections.interrupted.Layout α)) := do
  let total := Rs.sumF sizes
  if (Num.eq total (0.0 : α)) ∨ (¬ ((Num.isFinite total) = true)) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  let mut lam_start := -(Num.pi : α)
  let mut x_semis : (Array α) := #[]
  let mut lam_centers : (Array α) := #[]
  let mut lam_borders : (Array α) := #[]
  for size in sizes do
    let lam_semi := (size * (Num.pi : α)) / total
    let t'1 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "gores") (base.forward ((Gen.engine.Coord.xy (α := α)) lam_semi (0.0 : α)))
    let width := t'1
    if ¬ ((Num.isFinite width.x) = true) then
      throw (Gen.engine.CreateError.IllegalValue "gores")
    x_semis := x_semis.push (width.x * ra)
    lam_centers := lam_centers.push (lam_start + lam_semi)
    let lam_end := lam_start + (lam_semi * (2.0 : α))
    lam_borders := lam_borders.push lam_end
    lam_start := lam_end
  let mut x_start := -(Rs.sumF x_semis)
  let mut x_centers : (Array α) := #[]
  let mut x_borders : (Array α) := #[]
  for width in x_semis do
    x_centers := x_centers.push (x_start + width)
    let x_end := x_start + (width * (2.0 : α))
    x_borders := x_borders.push x_end
    x_start := x_end
  let t'3 := Int.ofNat lam_borders.size - 1
  if 0 ≤ t'3 ∧ t'3 < Int.ofNat lam_borders.size then
    let t'6 := t'3
    lam_borders := Rs.setIdx lam_borders t'6 ((Rs.idx lam_borders t'6) + (1.0 : α))
  let t'8 := Int.ofNat x_borders.size - 1
  if 0 ≤ t'8 ∧ t'8 < Int.ofNat x_borders.size then
    let t'11 := t'8
    x_borders := Rs.setIdx x_borders t'11 ((Rs.idx x_borders t'11) + (100.0 : α))
  return ({ lam_borders := lam_borders, lam_centers := lam_centers, x_borders := x_borders, x_centers := x_centers } : (Gen.projections.interrupted.Layout α))

end ProjModel
