-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s02
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s15
import ProjModel.Gen.crs_text
import ProjModel.Gen.engine.s16
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.check_derived_projected {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) := do
  let t'1 ← (Gen.crs.user_crs (α := α)) text
  let crs := t'1
  let Gen.iso19111.model.Crs.DerivedProjected derived := crs
    | throw (Gen.proj.ProjCreateError.ProjError (text ++ " is not a derived projected CRS"))
  let t'2 ← (Gen.crs.derived_projected_pipeline (α := α)) derived
  let (definition, _) := t'2
  let t'3 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create_projection (α := α)) definition)
  return ()

@[nospecialize] def Gen.crs.check_well_known {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) := do
  if ((Gen.crs_text.is_derived_projected (α := α)) text) = true then
    return (← (Gen.crs.check_derived_projected (α := α)) text)
  let t'1 ← Except.mapError Gen.proj.ProjCreateError.ProjError ((Gen.crs_text.to_proj (α := α)) text)
  let definition := t'1
  (Gen.crs.check_proj (α := α)) definition

end ProjModel
