-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.transformations.s00
import ProjModel.Gen.iso19111.buildop.transformations.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.build {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (code : Int) (values : (Array (Gen.iso19111.model.ParameterValue α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) props source target code values (Gen.iso19111.buildop.transformations.empty_domain (α := α))
  let mut transformation := t'1
  transformation := ({ transformation with identified := ({ transformation.identified with domains := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  transformation := ({ transformation with accuracy := accuracy } : (Gen.iso19111.model.Transformation α))
  if props.name.isNone = true then
    transformation := ({ transformation with identified := ({ transformation.identified with name := (Gen.iso19111.buildop.transformations.transformation_name (α := α)) ((Option.map (Gen.iso19111.model.Crs.name (α := α)) (Gen.iso19111.model.Transformation.source_crs (α := α) transformation)).getD default) ((Option.map (Gen.iso19111.model.Crs.name (α := α)) (Gen.iso19111.model.Transformation.target_crs (α := α) transformation)).getD default) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  return transformation

@[nospecialize] def Gen.iso19111.buildop.transformations.molodensky {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (code : Int) (shifts : (Array α)) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (let values := #[(Gen.iso19111.model.ParameterValue.length (α := α)) (Rs.idx shifts (0 : Int)), (Gen.iso19111.model.ParameterValue.length (α := α)) (Rs.idx shifts (1 : Int)), (Gen.iso19111.model.ParameterValue.length (α := α)) (Rs.idx shifts (2 : Int)), (Gen.iso19111.model.ParameterValue.length (α := α)) (Rs.idx shifts (3 : Int)), (Gen.iso19111.model.ParameterValue.scale (α := α)) (Rs.idx shifts (4 : Int))]; (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy)

end ProjModel
