-- Written by formal/extract from src/iso19111/equiv.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s05
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.equiv.projected_conversion_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.ProjectedCRS α)) (right : (Gen.iso19111.model.ProjectedCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  let (own, other) := (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) left, Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) right)
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (Gen.iso19111.equiv.conversion_equivalent_for (α := α)) own other criterion
  return (((Gen.iso19111.equiv.conversion_equivalent_for (α := α)) own other Gen.iso19111.equiv.Equivalence.Equivalent) || (Gen.iso19111.model.Conversion.is_equivalent_to_with_source (α := α) own other (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) left) Gen.iso19111.equiv.Equivalence.Equivalent)) || (Gen.iso19111.model.Conversion.is_equivalent_to_with_source (α := α) own other (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) right) Gen.iso19111.equiv.Equivalence.Equivalent)

end ProjModel
