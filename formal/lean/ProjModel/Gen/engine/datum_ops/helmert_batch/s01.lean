-- Written by formal/extract from src/projections/helmert_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.helmert_batch.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.engine.datum_ops.helmert_batch.run {α : Type} [Num α] (a0 : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (a1 : Bool) (a2 : α) (a3 : α) (a4 : (Array (Gen.engine.Coord α))) (a5 : (Array (Option Gen.engine.TransformError))) : (Array (Gen.engine.Coord α))

end ProjModel
