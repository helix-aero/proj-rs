-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.crs.s17
import ProjModel.Gen.crs_text
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.gie_api.s17
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj.Proj.factors {α : Type} [Num α] (self : (Gen.proj.Proj α)) (lon : α) (lat : α) : (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) :=
  match self.body with | Gen.proj.Body.Native op => Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.proj.ProjError.InvalidCoordinate) (Gen.engine.Operation.factors (α := α) op lon lat) | Gen.proj.Body.Single => (Gen.gie_api.crs_factors (α := α)) self.definition lon lat | Gen.proj.Body.Iso _ => .error (Gen.proj.ProjError.Conversion "the factors of a CRS-to-CRS transform are not built")

def Gen.proj.Proj.new {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← (Gen.proj.reject_nul (α := α)) definition
  if (Rs.trim definition).isEmpty = true then
    throw (Gen.proj.ProjCreateError.ProjError "empty definition")
  if ((Gen.proj.is_epsg (α := α)) definition) = true then
    let t'2 ← (Gen.crs.check_crs (α := α)) definition
    return (Gen.proj.built (α := α)) Gen.proj.Body.Single definition none
  if ((Gen.crs_text.is_crs_text (α := α)) definition) = true then
    match (Gen.crs.check_well_known (α := α)) definition with
    | .error error =>
      let t'3 ← Except.mapError (fun (_ : Gen.proj.ProjCreateError) => error) ((Gen.crs.check_readable (α := α)) definition)
    | _ =>
      pure ()
    return (Gen.proj.built (α := α)) Gen.proj.Body.Single definition none
  let t'4 ← Except.mapError (Gen.proj.from_create (α := α)) ((Gen.engine.Operation.create (α := α)) definition)
  let op := t'4
  let mut proj := (Gen.proj.built (α := α)) (Gen.proj.Body.Native op) definition none
  proj := ({ proj with pipeline := some ((Gen.iso19111.pipeline.Pipeline.parse (α := α)) definition) } : (Gen.proj.Proj α))
  return proj

def Gen.proj.Proj.try_from {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  (Gen.proj.Proj.new (α := α)) definition

def Gen.proj.ProjBuilder.proj {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.proj.Proj.new (α := α)) definition) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

def Gen.proj.ProjBuilder.proj_from_operation {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single)
  let definition := t'1
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => ((Gen.network.with_grids_deferred_at_creation (α := α)) (fun (_ : Unit) => (Gen.proj.Proj.new (α := α)) definition) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

end ProjModel
