-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geographic_in {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true))) ∨ (¬ ((Num.isFinite coord.z) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs coord.y) > (((Num.pi : α) / (2.0 : α)) + (1.0e-12 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  let mut lon := coord.x
  if (Num.abs lon) > (Num.pi : α) then
    if (Num.abs lon) > (10.0 : α) then
      throw Gen.engine.TransformError.InvalidCoord
    lon := (Gen.angle.adjlon (α := α)) lon
  return ({ x := lon, y := coord.y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.gridshift.enter {α : Type} [Num α] (prepare : Gen.engine.Prepare) (way : Gen.projections.gridshift.Way) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  (let finite := ((Num.isFinite coord.x) && (Num.isFinite coord.y)) && (Num.isFinite coord.z); (let t'1 := way; if (¬ (finite = true)) then (.error Gen.engine.TransformError.NonFinite) else (if (prepare = Gen.engine.Prepare.Skip) then (.ok coord) else (match t'1 with | Gen.projections.gridshift.Way.Forward => (Gen.projections.gridshift.geographic_in (α := α)) coord | Gen.projections.gridshift.Way.Inverse => .ok ({ coord with x := (Gen.angle.adjlon (α := α)) coord.x } : (Gen.engine.Coord α)) | _ => default))))

@[nospecialize] def Gen.projections.gridshift.grid_not_found {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.file (α := α)) (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)

@[nospecialize] def Gen.projections.gridshift.as_create {α : Type} [Num α] (fail : Gen.projections.gridshift.Fail) : Gen.engine.CreateError :=
  match fail with | Gen.projections.gridshift.Fail.Missing => Gen.projections.gridshift.grid_not_found (α := α) | Gen.projections.gridshift.Fail.Invalid => Gen.projections.gridshift.grid_not_found (α := α)

@[nospecialize] def Gen.projections.gridshift.is_grid_not_found {α : Type} [Num α] (error : Gen.engine.CreateError) : Bool :=
  match error with | Gen.engine.CreateError.Rejected _ text => (if (text = (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)) then true else (match error with | _ => false)) | _ => (match error with | _ => false)

@[nospecialize] def Gen.projections.gridshift.required_grids {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError String) :=
  Rs.okOr (Gen.engine.Params.text (α := α) params "grids") ((Gen.engine.CreateError.missing (α := α)) "+grids parameter missing.")

@[nospecialize] def Gen.projections.gridshift.parse_offset {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError α) := do
  if text.isEmpty = true then
    return (0.0 : α)
  Except.mapError (fun (_ : Unit) => (Gen.engine.CreateError.file (α := α)) "Invalid offset value") (Rs.parseF text : Except Unit α)

@[nospecialize] def Gen.projections.gridshift.now_year {α : Type} [Num α] : α :=
  (1970.0 : α) + (((Gen.projections.gridshift.f64_u64 (α := α)) (Gen.outside.unix_seconds (α := α))) / (((365.25 : α) * (24.0 : α)) * (3600.0 : α)))

@[nospecialize] def Gen.projections.gridshift.parse_t_final {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError α) := do
  match Gen.engine.Params.text (α := α) params "t_final" with
  | none =>
    return (0.0 : α)
  | some "now" =>
    return Gen.projections.gridshift.now_year (α := α)
  | some _ =>
    let t'1 ← Gen.engine.Params.number (α := α) params "t_final"
    Rs.okOr t'1 (Gen.engine.CreateError.IllegalValue "t_final")

@[nospecialize] def Gen.projections.gridshift.now_year_written {α : Type} [Num α] : α :=
  (let seconds := (Option.map (fun (elapsed : Int) => Int.tdiv elapsed 1000) (Gen.outside.since_epoch (α := α)).toOption).getD (0 : Int); (1970.0 : α) + (((Gen.projections.gridshift.f64_u64 (α := α)) seconds) / (((365.25 : α) * (24.0 : α)) * (3600.0 : α))))

end ProjModel
