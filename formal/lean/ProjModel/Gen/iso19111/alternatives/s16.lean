-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.alternatives.Item.pipeline {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Item α)) (grids : (Option (Gen.network.GridContext α))) : (Option (Gen.engine.Operation α)) :=
  self.operation.getD ((fun (_ : Unit) => self.definition.bind (fun (text : String) => (let create := fun (_ : Unit) => ((Gen.network.with_candidate_grids (α := α)) (fun (_ : Unit) => (Gen.engine.Operation.create (α := α)) text) : (Except Gen.engine.CreateError (Gen.engine.Operation α))); (match grids with | some grids'1 => ((Gen.network.with_context (α := α)) grids'1 create : (Except Gen.engine.CreateError (Gen.engine.Operation α))) | none => create ()).toOption))) ())

end ProjModel
