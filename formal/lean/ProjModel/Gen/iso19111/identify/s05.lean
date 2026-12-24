-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.identify.identify_proj_string {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option String) := do
  let mut t'1 : String := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transf =>
    let t'3 ← (Gen.iso19111.model.Transformation.export_to_proj_string (α := α) transf Gen.iso19111.pipeline.ProjLines.Single).toOption
    t'1 := t'3
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'5 ← (Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) concatenated Gen.iso19111.pipeline.ProjLines.Single).toOption
    t'1 := t'5
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return (← none)
  let text := t'1
  some (Rs.replace text (Rs.pStr " +rx=0 +ry=0 +rz=0 +s=0 +convention=position_vector") "")

end ProjModel
