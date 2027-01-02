-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.lcc2sp_parallels_swapped {α : Type} [Num α] (left : (Gen.iso19111.model.Conversion α)) (right : (Gen.iso19111.model.Conversion α)) : Bool :=
  (let near := fun (a : α) (b : α) => (Gen.iso19111.equiv.close_si (α := α)) a b (2.0e-10 : α); ((near (Gen.iso19111.model.Conversion.numeric_degrees (α := α) left (8823 : Int)) (Gen.iso19111.model.Conversion.numeric_degrees (α := α) right (8824 : Int))) && (near (Gen.iso19111.model.Conversion.numeric_degrees (α := α) left (8824 : Int)) (Gen.iso19111.model.Conversion.numeric_degrees (α := α) right (8823 : Int)))) && (#[(8821 : Int), (8822 : Int), (8826 : Int), (8827 : Int)].all (fun (code : Int) => near (Gen.iso19111.model.Conversion.numeric_si (α := α) left code) (Gen.iso19111.model.Conversion.numeric_si (α := α) right code))))

end ProjModel
