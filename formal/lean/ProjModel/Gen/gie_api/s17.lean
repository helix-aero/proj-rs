-- Written by formal/extract from src/gie_api.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s16
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gie_api.crs_factors_of.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)) (lon : α) (lat : α), (Except Gen.proj.ProjError (Gen.gie_api.Factors α))) (crs : (Gen.iso19111.model.Crs α)) (lon : α) (lat : α) : (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) := do
  let mut t'1 : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) := default
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    let t'3 ← Rs.okOr (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0) Gen.proj.ProjError.NotATransform
    let first := t'3
    return (← (rec') first lon lat)
  | Gen.iso19111.model.Crs.Projected projected =>
    let t'5 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.Definition) (Gen.iso19111.model.Crs.export_to_proj_string (α := α) (Gen.iso19111.model.Crs.Projected projected))
    let definition := t'5
    let t'6 ← Except.mapError (fun (_ : Gen.engine.CreateError) => Gen.proj.ProjError.Definition) ((Gen.engine.Operation.create_projection (α := α)) definition)
    let op := t'6
    t'1 := Gen.engine.Operation.factors (α := α) op lon lat
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    let t'8 ← Except.mapError (fun (_ : Gen.proj.ProjCreateError) => Gen.proj.ProjError.Definition) ((Gen.crs.derived_projected_pipeline (α := α)) derived)
    let (definition, unit) := t'8
    let t'9 ← Except.mapError (fun (_ : Gen.engine.CreateError) => Gen.proj.ProjError.Definition) ((Gen.engine.Operation.create_projection (α := α)) definition)
    let op := t'9
    t'1 := Gen.engine.Operation.factors_in_metres (α := α) op lon lat unit
  | _ =>
    throw Gen.proj.ProjError.NotATransform
  let factors := t'1
  Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.proj.ProjError.InvalidCoordinate) factors

@[nospecialize] def Gen.gie_api.crs_factors_of.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)) (lon : α) (lat : α), (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) :=
  match n with
  | 0 => fun crs lon lat => default
  | n + 1 => fun crs lon lat => Gen.gie_api.crs_factors_of.once (α := α) (Gen.gie_api.crs_factors_of.deep (α := α) n) crs lon lat

@[nospecialize] def Gen.gie_api.crs_factors_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (lon : α) (lat : α) : (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) :=
  Gen.gie_api.crs_factors_of.once (α := α) (Gen.gie_api.crs_factors_of.deep (α := α) Rs.loopFuel) crs lon lat

@[nospecialize] def Gen.gie_api.crs_factors {α : Type} [Num α] (text : String) (lon : α) (lat : α) : (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.Definition) (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.Definition) ((Gen.iso19111.json.create_from_user_input (α := α)) text db)
  let crs := t'2
  (Gen.gie_api.crs_factors_of (α := α)) crs lon lat

end ProjModel
