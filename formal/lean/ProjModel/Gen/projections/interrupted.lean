-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.coord
import ProjModel.Gen.engine
import ProjModel.Gen.tmerc

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.interrupted

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "interrupted" then (some #["base", "gores"]) else none

structure ExactTmerc (α : Type) where
  tmerc : (Gen.tmerc.Tmerc α)
  a : α
  es : α
deriving Inhabited

def ExactTmerc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (α × α) :=
  (self.a, self.es)

def ExactTmerc.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.tmerc coord.x coord.y)
  let projected := t'1
  return ({ x := projected.east, y := projected.north, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def ExactTmerc.input_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def ExactTmerc.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := coord.x, north := coord.y } : (Gen.coord.Projected α)))
  let geographic := t'1
  return ({ x := Rs.toRadians geographic.lon_deg, y := Rs.toRadians geographic.lat_deg, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def ExactTmerc.output_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def ExactTmerc.toStep {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (Gen.engine.Step α) where
  forward := Gen.projections.interrupted.ExactTmerc.forward (α := α) self
  inverse := Gen.projections.interrupted.ExactTmerc.inverse (α := α) self
  input_kind := Gen.projections.interrupted.ExactTmerc.input_kind (α := α) self
  output_kind := Gen.projections.interrupted.ExactTmerc.output_kind (α := α) self

structure Interrupted (α : Type) where
  base : (Gen.engine.Step α)
  a : α
  ra : α
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

def gore_index {α : Type} [Num α] (borders : (Array α)) (value : α) : (Option Int) :=
  (borders.findIdx? (fun (border : α) => decide (value ≤ border))).map Int.ofNat

def Interrupted.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Interrupted.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

structure Layout (α : Type) where
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

def child_frame {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Frame α) := Id.run do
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

def equal_gore_count {α : Type} [Num α] (value : α) : (Except Gen.engine.CreateError Int) := do
  if (¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  let truncated := Num.trunc value
  if truncated > (1000000.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  return Rs.satInt 0 (2 ^ 64 - 1) truncated

def format_f64 {α : Type} [Num α] (value : α) : String :=
  "{value:?}"

end Gen.projections.interrupted

end ProjModel
