-- Written by formal/extract from src/projections/unit_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.unit_batch.s01
import ProjModel.Gen.simd.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.unit_batch.Forward.toLanes {α : Type} [Num α] (self : (Gen.projections.unit_batch.Forward α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.projections.unit_batch.Forward.point (α := α) self, lanes := Gen.projections.unit_batch.Forward.lanes (α := α) self }
  base

@[nospecialize] def Gen.projections.unit_batch.Inverse.toLanes {α : Type} [Num α] (self : (Gen.projections.unit_batch.Inverse α)) : (Gen.simd.Lanes α) :=
  let base : (Gen.simd.Lanes α) := { (default : (Gen.simd.Lanes α)) with point := Gen.projections.unit_batch.Inverse.point (α := α) self, lanes := Gen.projections.unit_batch.Inverse.lanes (α := α) self }
  base

end ProjModel
