-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.select.CandidateFilter.keeps {α : Type} [Num α] (self : (Gen.iso19111.select.CandidateFilter α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  match self.accuracy.filter (fun (limit : α) => decide (¬ Num.eq limit (0.0 : α))) with
  | some limit =>
    let accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) operation
    if (accuracy < (0.0 : α)) ∨ (accuracy > limit) then
      return false
  | _ =>
    pure ()
  match self.ballpark with
  | Gen.iso19111.select.Ballpark.Allowed =>
    return true
  | Gen.iso19111.select.Ballpark.Forbidden =>
    return !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation)

end ProjModel
