-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.geographic_in {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

def Gen.projections.gridshift.grid_not_found {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.file (α := α)) (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)

def Gen.projections.gridshift.as_create {α : Type} [Num α] (fail : Gen.projections.gridshift.Fail) : Gen.engine.CreateError :=
  match fail with | Gen.projections.gridshift.Fail.Missing => Gen.projections.gridshift.grid_not_found (α := α) | Gen.projections.gridshift.Fail.Invalid => Gen.projections.gridshift.grid_not_found (α := α)

def Gen.projections.gridshift.is_grid_not_found {α : Type} [Num α] (error : Gen.engine.CreateError) : Bool :=
  match error with | Gen.engine.CreateError.Rejected _ text => (if (text = (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)) then true else (match error with | _ => false)) | _ => (match error with | _ => false)

def Gen.projections.gridshift.required_grids {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError String) :=
  Rs.okOr (Gen.engine.Params.text (α := α) params "grids") ((Gen.engine.CreateError.missing (α := α)) "+grids parameter missing.")

def Gen.projections.gridshift.parse_offset {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError α) := do
  if text.isEmpty = true then
    return (0.0 : α)
  Except.mapError (fun (_ : Unit) => (Gen.engine.CreateError.file (α := α)) "Invalid offset value") (Rs.parseF text : Except Unit α)

def Gen.projections.gridshift.parse_t_final {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError α) := do
  match Gen.engine.Params.text (α := α) params "t_final" with
  | none =>
    return (0.0 : α)
  | some "now" =>
    return Gen.projections.gridshift.now_year (α := α)
  | some _ =>
    let t'1 ← Gen.engine.Params.number (α := α) params "t_final"
    Rs.okOr t'1 (Gen.engine.CreateError.IllegalValue "t_final")

end ProjModel
