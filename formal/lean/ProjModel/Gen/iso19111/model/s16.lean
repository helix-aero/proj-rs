-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.proj_based_transformation {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  if ¬ ((Gen.iso19111.model.ConcatenatedOperation.is_proj_based (α := α) self) = true) then
    return none
  let t'1 ← Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) ({ self with source_epoch := none, target_epoch := none } : (Gen.iso19111.model.ConcatenatedOperation α)) Gen.iso19111.pipeline.ProjLines.Single
  let text := t'1
  return some ({ identified := self.identified, method := (Gen.iso19111.model.OperationMethod.create (α := α)) ("PROJ-based operation method (approximate): " ++ text) #[], parameters := #[], source := self.source, target := self.target, interpolation := none, accuracy := self.accuracy, accuracy_text := Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) self, version := self.version, point_motion := false, forward := none, inverted := false, source_epoch := none, target_epoch := none, ballpark := self.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.model.CompoundCRS.create_lax {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.model.CompoundCRS.create_lax_with_database (α := α)) name components none

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.is_proj_instantiable {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (known : Gen.iso19111.factory.GridAvailabilityUse) : Bool := Id.run do
  if (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) self db Gen.iso19111.pipeline.ProjLines.Single).toOption.isNone = true then
    return false
  return (Option.map (fun (grids : (Array Gen.iso19111.factory.GridDescription)) => grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available || (Rs.startsWith grid.short_name (Rs.pChar '@')))) (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) self db known).toOption).getD false

@[nospecialize] def Gen.iso19111.model.Crs.non_deprecated {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Crs α))) := do
  let mut t'1 : String := default
  match self with
  | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ =>
    t'1 := "geodetic_crs"
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := "projected_crs"
  | Gen.iso19111.model.Crs.Vertical _ =>
    t'1 := "vertical_crs"
  | Gen.iso19111.model.Crs.Compound _ =>
    t'1 := "compound_crs"
  | Gen.iso19111.model.Crs.Bound _ | Gen.iso19111.model.Crs.Engineering _ | Gen.iso19111.model.Crs.DerivedProjected _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ | Gen.iso19111.model.Crs.Derived _ =>
    return #[]
  let table := t'1
  let some identifier := Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) self) 0
    | return #[]
  let t'8 ← Gen.iso19111.factory.DatabaseContext.non_deprecated_codes (α := α) db table (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  let pairs := t'8
  let mut replacements : (Array (Gen.iso19111.model.Crs α)) := #[]
  for (authority, code) in pairs do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory code
    replacements := replacements.push t'9
  return replacements

@[nospecialize] def Gen.iso19111.model.Crs.strip_vertical_component {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.demote_to_2d (α := α) self none

end ProjModel
