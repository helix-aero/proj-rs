-- Written by formal/extract from src/iso19111/esri_parammap.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.esri_parammap.mercator_variant_b {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (squared_eccentricity : (Option α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Conversion α))) := do
  if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) ≠ "9804" then
    return none
  let some e2 := squared_eccentricity
    | return none
  if ¬ Num.eq ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8801 : Int)) (0.0 : α) then
    return none
  let k0 := (Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8805 : Int)
  if ¬ ((k0 > (0.0 : α)) ∧ (k0 ≤ ((1.0 : α) + (1.0e-10 : α)))) then
    return none
  let phi := if k0 ≥ (1.0 : α) then (0.0 : α) else (Num.acos (Num.sqrt (((1.0 : α) - e2) / (((1.0 : α) / (k0 * k0)) - e2))))
  let latitude := phi / (Gen.iso19111.model.UnitOfMeasure.degree (α := α)).factor
  Except.map some ((Gen.iso19111.model.Conversion.create_mercator_variant_b (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) latitude ((Gen.iso19111.esri_parammap.numeric (α := α)) conversion (8802 : Int) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8806 : Int)) ((Gen.iso19111.esri_parammap.si_value (α := α)) conversion (8807 : Int)))

end ProjModel
