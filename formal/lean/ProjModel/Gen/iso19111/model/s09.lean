-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.grids_needed_with {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)) := do
  let mut names : (Array String) := #[]
  let t'2 := Gen.iso19111.select.collect_file_parameters (α := α) self names
  names := t'2
  (Gen.iso19111.select.grid_descriptions (α := α)) db names known endpoint

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.grids_needed {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (known : Gen.iso19111.factory.GridAvailabilityUse) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)) :=
  Gen.iso19111.model.CoordinateOperation.grids_needed_with (α := α) self db known ""

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.grids_needed_at {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (known : Gen.iso19111.factory.GridAvailabilityUse) (endpoint : String) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.GridDescription)) :=
  Gen.iso19111.model.CoordinateOperation.grids_needed_with (α := α) self db known endpoint

end ProjModel
