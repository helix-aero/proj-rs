-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_ops.crs_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  match ((Gen.iso19111.factory.geographic_of (α := α)) left, (Gen.iso19111.factory.geographic_of (α := α)) right) with | (some left'1, some right'2) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) left'1 right'2 Gen.iso19111.equiv.Equivalence.Equivalent | _ => Gen.iso19111.model.Crs.is_equivalent_to (α := α) left right

end ProjModel
