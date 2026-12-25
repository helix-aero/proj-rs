-- Written by formal/extract from src/projections/tmerczoned.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.coord
import ProjModel.Gen.engine.s00
import ProjModel.Gen.error
import ProjModel.Gen.projections.tmerczoned.s00
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.tmerczoned.Zoned (α : Type) where
  tmerc : (Gen.tmerc.Tmerc α)
  zone_width : α
  offset : α
  ra : α
deriving Inhabited

@[nospecialize] def Gen.projections.tmerczoned.step_err {α : Type} [Num α] (error : Gen.error.ProjectionError) : Gen.engine.TransformError :=
  match error with | Gen.error.ProjectionError.NonFinite => Gen.engine.TransformError.NonFinite | Gen.error.ProjectionError.InvalidLatitude => Gen.engine.TransformError.InvalidCoord | _ => Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.tmerczoned.Zoned.forward {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam'1 := lam
  if lam'1 < (0.0 : α) then
    lam'1 := lam'1 + (Rs.tau : α)
  let EPS : α := (1.0e-12 : α)
  let zone := ((Gen.projections.tmerczoned.trunc_i32 (α := α)) ((lam'1 / self.zone_width) + EPS)) + (1 : Int)
  let center := ((Num.ofInt zone : α) - (0.5 : α)) * self.zone_width
  let t'2 ← Except.mapError (Gen.projections.tmerczoned.step_err (α := α)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.tmerc (lam'1 - center) phi)
  let xy := t'2
  return ((xy.east * self.ra) + ((Num.ofInt zone : α) * self.offset), xy.north * self.ra)

@[nospecialize] def Gen.projections.tmerczoned.Zoned.inverse {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let zone := (Gen.projections.tmerczoned.trunc_i32 (α := α)) ((x / self.offset) + (0.5 : α))
  let local' := x - ((Num.ofInt zone : α) * self.offset)
  let t'1 ← Except.mapError (Gen.projections.tmerczoned.step_err (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := local' / self.ra, north := y / self.ra } : (Gen.coord.Projected α)))
  let geo := t'1
  let center := ((Num.ofInt zone : α) - (0.5 : α)) * self.zone_width
  return ((Rs.toRadians geo.lon_deg) + center, Rs.toRadians geo.lat_deg)

@[nospecialize] def Gen.projections.tmerczoned.Zoned.toKernel {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.tmerczoned.Zoned.forward (α := α) self, inverse := Gen.projections.tmerczoned.Zoned.inverse (α := α) self }
  base

end ProjModel
