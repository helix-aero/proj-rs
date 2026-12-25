-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.coordoperation_create_inverse {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let (Gen.proj.Body.Native _, some pipeline) := (self.body, self.pipeline)
    | throw (Gen.proj.ProjCreateError.ProjError "the object is not a PROJ pipeline")
  let inverse := Gen.iso19111.pipeline.Pipeline.inverse (α := α) pipeline
  let text := Gen.iso19111.pipeline.Pipeline.render (α := α) inverse Gen.iso19111.pipeline.ProjStringLayout.Single
  let t'1 ← Except.mapError (Gen.proj.from_create (α := α)) ((Gen.engine.Operation.create (α := α)) text)
  let op := t'1
  let mut proj := (Gen.proj.built (α := α)) (Gen.proj.Body.Native op) text none
  proj := ({ proj with pipeline := some inverse } : (Gen.proj.Proj α))
  return proj

@[nospecialize] def Gen.proj.Proj.last_used_as {α : Type} [Num α] (self : (Gen.proj.Proj α)) (definition : String) : (Option (Gen.proj.Proj α)) := do
  let t'1 ← Gen.proj.Proj.last_used_iso (α := α) self
  let t'2 ← ((Gen.network.with_candidate_grids (α := α)) (fun (_ : Unit) => (Gen.engine.Operation.create (α := α)) definition) : (Except Gen.engine.CreateError (Gen.engine.Operation α))).toOption
  let operation := t'2
  let mut proj := (Gen.proj.built (α := α)) (Gen.proj.Body.Native operation) definition none
  proj := ({ proj with pipeline := some ((Gen.iso19111.pipeline.Pipeline.parse (α := α)) definition) } : (Gen.proj.Proj α))
  some proj

@[nospecialize] def Gen.proj.ProjBuilder.create_operations {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source target context) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))))

end ProjModel
