-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.normalize.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

partial def Gen.iso19111.normalize.normalized_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) := do
  if ((Gen.iso19111.normalize.must_axis_order_be_switched (α := α)) crs) = true then
    return (← (Gen.iso19111.normalize.reversed (α := α)) crs)
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  match crs with
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'3 ← (Gen.iso19111.normalize.normalized_crs (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
    t'1 := Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) t'3 (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound))
  | other =>
    t'1 := other
  some t'1

end ProjModel
