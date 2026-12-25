-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s09

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.has_known_grid {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (Option.map (fun (grids : (Array Gen.iso19111.factory.GridDescription)) => grids.any (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation db Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable).toOption).getD false

@[nospecialize] def Gen.iso19111.compound.has_nontrivial_transformation {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : Bool :=
  (Option.map (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => (!(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) first)) || ((Gen.iso19111.compound.has_known_grid (α := α)) db first)) (Rs.getO operations 0)).getD false

end ProjModel
