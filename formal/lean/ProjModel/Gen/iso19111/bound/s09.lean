-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound.compound_bound {α : Type} [Num α] (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if (Int.ofNat components.size) ≠ (2 : Int) then
    return none
  let horizontal := Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) (Rs.idx components (0 : Int)) db
  let vertical := Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) (Rs.idx components (1 : Int)) db
  if ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) horizontal (Rs.idx components (0 : Int))) = true) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) vertical (Rs.idx components (1 : Int))) = true) then
    return none
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) compound) #[horizontal, vertical]
  let mut created := t'1
  created := ({ created with identified := ({ created.identified with identifiers := compound.identified.identifiers } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
  created := ({ created with identified := ({ created.identified with deprecated := compound.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
  return some (Gen.iso19111.model.Crs.Compound created)

end ProjModel
