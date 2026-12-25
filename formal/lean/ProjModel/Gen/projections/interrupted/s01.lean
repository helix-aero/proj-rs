-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.coord
import ProjModel.Gen.engine.s00
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.interrupted.ExactTmerc (α : Type) where
  tmerc : (Gen.tmerc.Tmerc α)
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.forward_rad (α := α) self.tmerc coord.x coord.y)
  let projected := t'1
  return ({ x := projected.east, y := projected.north, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.input_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.inverse (α := α) self.tmerc ({ east := coord.x, north := coord.y } : (Gen.coord.Projected α)))
  let geographic := t'1
  return ({ x := Rs.toRadians geographic.lon_deg, y := Rs.toRadians geographic.lat_deg, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.output_kind {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.interrupted.child_frame {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Frame α) := Id.run do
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

@[nospecialize] def Gen.projections.interrupted.equal_gore_count {α : Type} [Num α] (value : α) : (Except Gen.engine.CreateError Int) := do
  if (¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  let truncated := Num.trunc value
  if truncated > (1000000.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  return Rs.satInt 0 (2 ^ 64 - 1) truncated

@[nospecialize] def Gen.projections.interrupted.parse_gore_list {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError (Array α)) := do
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

@[nospecialize] def Gen.projections.interrupted.gore_sizes {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Array α)) := do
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

end ProjModel
