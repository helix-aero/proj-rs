-- Written by formal/extract from src/projections/tmerczoned.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.tmerc

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.tmerczoned.KEYS {α : Type} [Num α] : (Array String) :=
  #["width"]

def Gen.projections.tmerczoned.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "tmerczoned" then (some (Gen.projections.tmerczoned.KEYS (α := α) : (Array String))) else none

structure Gen.projections.tmerczoned.Zoned (α : Type) where
  tmerc : (Gen.tmerc.Tmerc α)
  zone_width : α
  offset : α
  ra : α
deriving Inhabited

def Gen.projections.tmerczoned.step_err {α : Type} [Num α] (error : Gen.error.ProjectionError) : Gen.engine.TransformError :=
  match error with | Gen.error.ProjectionError.NonFinite => Gen.engine.TransformError.NonFinite | Gen.error.ProjectionError.InvalidLatitude => Gen.engine.TransformError.InvalidCoord | _ => Gen.engine.TransformError.OutsideDomain

def Gen.projections.tmerczoned.trunc_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  if ¬ ((Num.isFinite value) = true) then
    return (0 : Int)
  let truncated := Num.trunc value
  if (truncated < (Num.ofInt ((-(2 ^ 31)) : Int) : α)) ∨ (truncated > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) truncated

def Gen.projections.tmerczoned.Zoned.forward {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam'1 := lam
  if lam'1 < (0.0 : α) then
    lam'1 := lam'1 + (Rs.tau : α)
  let EPS : α := (1.0e-12 : α)
  let zone := ((Gen.projections.tmerczoned.trunc_i32 (α := α)) ((lam'1 / self.zone_width) + EPS)) + (1 : Int)
  let center := ((Num.ofInt zone : α) - (0.5 : α)) * self.zone_width
  let t'2 ← Except.mapError (Gen.projections.tmerczoned.step_err (α := α)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.tmerc (lam'1 - center) phi)
  let xy := t'2
  return ((xy.east * self.ra) + ((Num.ofInt zone : α) * self.offset), xy.north * self.ra)

def Gen.projections.tmerczoned.Zoned.inverse {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let zone := (Gen.projections.tmerczoned.trunc_i32 (α := α)) ((x / self.offset) + (0.5 : α))
  let local' := x - ((Num.ofInt zone : α) * self.offset)
  let t'1 ← Except.mapError (Gen.projections.tmerczoned.step_err (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := local' / self.ra, north := y / self.ra } : (Gen.coord.Projected α)))
  let geo := t'1
  let center := ((Num.ofInt zone : α) - (0.5 : α)) * self.zone_width
  return ((Rs.toRadians geo.lon_deg) + center, Rs.toRadians geo.lat_deg)

def Gen.projections.tmerczoned.build_zoned {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "width"
  let .some zone_width := t'1
    | throw (Gen.engine.CreateError.MissingArgument "width")
  if ¬ (((Num.isFinite zone_width) = true) ∧ (zone_width > (0.0 : α))) then
    throw (Gen.engine.CreateError.IllegalValue "width")
  let t'2 ← Except.mapError (fun (error : Gen.error.ProjectionError) => match error with | Gen.error.ProjectionError.InvalidScale => Gen.engine.CreateError.IllegalValue "k_0" | Gen.error.ProjectionError.NonFinite => Gen.engine.CreateError.IllegalValue "a" | _ => Gen.engine.CreateError.IllegalValue "parameter") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (0.0 : α) (0.0 : α) frame.k0 (0.0 : α) (0.0 : α))
  let tmerc := t'2
  return Gen.engine.classic_step (α := α) frame (Gen.projections.tmerczoned.Zoned.forward (α := α) ({ tmerc := tmerc, zone_width := zone_width, offset := (1000000.0 : α) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth), ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth } : (Gen.projections.tmerczoned.Zoned α))) (Gen.projections.tmerczoned.Zoned.inverse (α := α) ({ tmerc := tmerc, zone_width := zone_width, offset := (1000000.0 : α) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth), ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth } : (Gen.projections.tmerczoned.Zoned α)))

def Gen.projections.tmerczoned.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "tmerczoned" then
    return none
  let t'1 ← (Gen.projections.tmerczoned.build_zoned (α := α)) params frame
  return some t'1

end ProjModel
