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
  overlap : Bool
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

@[nospecialize] def Gen.projections.tmerczoned.Zoned.holds {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (offset : α) : Bool :=
  (let EDGE : α := (1.0e-9 : α); decide ((Num.abs offset) ≤ (((0.5 : α) * self.zone_width) + EDGE)))

@[nospecialize] def Gen.projections.tmerczoned.Zoned.inverse_in {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (zone : Int) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let local' := x - ((Num.ofInt zone : α) * self.offset)
  let t'1 ← Except.mapError (Gen.projections.tmerczoned.step_err (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := local' / self.ra, north := y / self.ra } : (Gen.coord.Projected α)))
  let geo := t'1
  return (Rs.toRadians geo.lon_deg, Rs.toRadians geo.lat_deg)

@[nospecialize] def Gen.projections.tmerczoned.Zoned.longitude {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (zone : Int) (offset : α) : α :=
  offset + (((Num.ofInt zone : α) - (0.5 : α)) * self.zone_width)

@[nospecialize] def Gen.projections.tmerczoned.Zoned.inverse {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let zone := (Gen.projections.tmerczoned.trunc_i32 (α := α)) ((x / self.offset) + (0.5 : α))
  let t'1 ← Gen.projections.tmerczoned.Zoned.inverse_in (α := α) self zone x y
  let (offset, lat) := t'1
  if self.overlap = true then
    let local' := x - ((Num.ofInt zone : α) * self.offset)
    let next := if local' < (0.0 : α) then (zone - (1 : Int)) else (zone + (1 : Int))
    if next ≥ (1 : Int) then
      match Gen.projections.tmerczoned.Zoned.inverse_in (α := α) self next x y with
      | .ok (other, other_lat) =>
        if (Gen.projections.tmerczoned.Zoned.holds (α := α) self other) = true then
          if (Gen.projections.tmerczoned.Zoned.holds (α := α) self offset) = true then
            throw Gen.engine.TransformError.OutsideDomain
          return (Gen.projections.tmerczoned.Zoned.longitude (α := α) self next other, other_lat)
      | _ =>
        pure ()
  return (Gen.projections.tmerczoned.Zoned.longitude (α := α) self zone offset, lat)

@[nospecialize] def Gen.projections.tmerczoned.Zoned.toKernel {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.tmerczoned.Zoned.forward (α := α) self, inverse := Gen.projections.tmerczoned.Zoned.inverse (α := α) self }
  base

end ProjModel
