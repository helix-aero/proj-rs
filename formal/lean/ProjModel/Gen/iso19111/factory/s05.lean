-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s04
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.pivot_leg {α : Type} [Num α] (from' : (Gen.iso19111.model.Crs α)) (to : (Gen.iso19111.model.Crs α)) : (Option (Option (Gen.iso19111.model.CoordinateOperation α))) :=
  match ((Gen.iso19111.factory.geographic_of (α := α)) from', (Gen.iso19111.factory.geographic_of (α := α)) to) with | (some left, some right) => (if ((Gen.iso19111.geodetic_ops.axis_reversal_between (α := α)) left right) = true then (Option.map some ((Gen.iso19111.geodetic_ops.axis_order_change (α := α)) from' to left right).toOption) else (some none)) | (none, none) => some none | (some _, none) | (none, some _) => Option.map (fun (operation : (Gen.iso19111.model.Conversion α)) => some (Gen.iso19111.model.CoordinateOperation.Conversion operation)) ((Gen.iso19111.factory.geographic_geocentric (α := α)) from' to)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (grids : Gen.iso19111.factory.AlternativeGridNames) (build : (Gen.iso19111.factory.AlternativeGridNames → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  if grids ≠ Gen.iso19111.factory.AlternativeGridNames.Proj then
    return (← build grids)
  let t'1 ← build Gen.iso19111.factory.AlternativeGridNames.Official
  let official := t'1
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := official
    | return (← build Gen.iso19111.factory.AlternativeGridNames.Proj)
  let t'2 ← (Gen.iso19111.proj_grid_substitution.substitute_proj_alternative_grid_names (α := α)) transformation self.db
  match t'2 with
  | some replacement =>
    return Gen.iso19111.model.CoordinateOperation.Transformation replacement
  | none =>
    return official

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operation_proj_string {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError String) :=
  (Gen.iso19111.projstring.operation_proj_string (α := α)) source target

end ProjModel
