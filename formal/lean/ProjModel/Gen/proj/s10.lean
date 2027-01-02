-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.grids_needed {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Array Gen.iso19111.factory.GridDescription)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (do
          let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.GridsNeeded ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Except.map Gen.iso19111.model.CoordinateOperation.Conversion ((Gen.iso19111.model.Conversion.create_proj_based (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) self.definition))
          let operation := t'1
          let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.GridsNeeded ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.DatabaseContext.create (α := α))
          let db := t'2
          let known := if self.net.enabled = true then Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable else Gen.iso19111.factory.GridAvailabilityUse.UseForSorting
          Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.GridsNeeded ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.CoordinateOperation.grids_needed_with (α := α) operation db known self.net.endpoint))) : (Except Gen.proj.ProjError (Array Gen.iso19111.factory.GridDescription)))

end ProjModel
