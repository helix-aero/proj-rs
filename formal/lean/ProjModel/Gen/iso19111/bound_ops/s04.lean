-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_ops.clarke_66_transformation {α : Type} [Num α] (transformation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut transf := transformation
  let t'2 := Gen.iso19111.bound_ops.set_endpoints (α := α) transf source target
  transf := t'2
  let name := "Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target)
  match transf with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with identified := ({ conversion.identified with name := name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
    transf := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation'4 =>
    let mut transformation'4 := transformation'4
    transformation'4 := ({ transformation'4 with identified := ({ transformation'4.identified with name := name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
    transf := Gen.iso19111.model.CoordinateOperation.Transformation transformation'4
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with name := name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    transf := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return transf

end ProjModel
