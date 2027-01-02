-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.helmert_parameters_match {α : Type} [Num α] (left : (Gen.iso19111.model.Transformation α)) (right : (Gen.iso19111.model.Transformation α)) : Bool := Id.run do
  let (.ok (some left'1), .ok (some right'2)) := (Gen.iso19111.model.Transformation.towgs84_strict (α := α) left, Gen.iso19111.model.Transformation.towgs84_strict (α := α) right)
    | return false
  return (left'1.zip right'2).all (fun ((left'3, right'4) : (α × α)) => (Gen.iso19111.equiv.close_si (α := α)) left'3 right'4 (1.0e-10 : α))

end ProjModel
