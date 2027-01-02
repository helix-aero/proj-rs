-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.effective_operation {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  if (Gen.iso19111.model.ConcatenatedStep.is_reverse (α := α) step) = true then (Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) else (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)

@[nospecialize] def Gen.iso19111.identify.geodetic_equivalent_with_database {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticCRS α)) (right : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  match (left, right) with | (Gen.iso19111.model.GeodeticCRS.Geographic left'1, Gen.iso19111.model.GeodeticCRS.Geographic right'2) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with_database (α := α) left'1 right'2 criterion db | _ => Gen.iso19111.model.GeodeticCRS.is_equivalent_to_with (α := α) left right criterion

end ProjModel
