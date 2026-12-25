-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.ProjBuilder.look_for_grid_info {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (name : String) (known : Gen.iso19111.factory.GridAvailabilityUse) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.iso19111.factory.DatabaseContext.create (α := α)).bind (fun (database : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.grid_lookup (α := α) database name known)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.GridLookup))

end ProjModel
