-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.lcc2sp_parallels_swapped {α : Type} [Num α] (left : (Gen.iso19111.model.Conversion α)) (right : (Gen.iso19111.model.Conversion α)) : Bool :=
  (let near := fun (a : α) (b : α) => decide ((Num.abs (a - b)) ≤ ((2.0e-10 : α) * (Num.abs a))); ((near (Gen.iso19111.model.Conversion.numeric_degrees (α := α) left (8823 : Int)) (Gen.iso19111.model.Conversion.numeric_degrees (α := α) right (8824 : Int))) && (near (Gen.iso19111.model.Conversion.numeric_degrees (α := α) left (8824 : Int)) (Gen.iso19111.model.Conversion.numeric_degrees (α := α) right (8823 : Int)))) && (#[(8821 : Int), (8822 : Int), (8826 : Int), (8827 : Int)].all (fun (code : Int) => near (Gen.iso19111.model.Conversion.numeric_si (α := α) left code) (Gen.iso19111.model.Conversion.numeric_si (α := α) right code))))

@[nospecialize] def Gen.iso19111.buildop.helmert_parameters_match {α : Type} [Num α] (left : (Gen.iso19111.model.Transformation α)) (right : (Gen.iso19111.model.Transformation α)) : Bool := Id.run do
  let (.ok (some left'1), .ok (some right'2)) := (Gen.iso19111.model.Transformation.towgs84_strict (α := α) left, Gen.iso19111.model.Transformation.towgs84_strict (α := α) right)
    | return false
  return (left'1.zip right'2).all (fun ((left'3, right'4) : (α × α)) => (let difference := Num.abs (left'3 - right'4); decide (difference ≤ ((1.0e-10 : α) * (Num.abs left'3)))))

end ProjModel
