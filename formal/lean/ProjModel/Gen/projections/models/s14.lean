-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.defmodel.s13
import ProjModel.Gen.projections.models.deformation.s13
import ProjModel.Gen.projections.models.horner.s02
import ProjModel.Gen.projections.models.s00
import ProjModel.Gen.projections.models.s01
import ProjModel.Gen.projections.models.tinshift.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Array String) := default
  match name with
  | "deformation" | "defmodel" | "tinshift" | "horner" =>
    t'1 := ((Gen.projections.models.extra_keys (α := α)) name).getD #[]
  | _ =>
    return none
  let extra := t'1
  for (key, _) in Gen.engine.Params.entries (α := α) params do
    if (¬ (((Gen.projections.models.GLOBAL_KEYS (α := α) : (Array String)).contains key) = true)) ∧ (¬ ((extra.contains key) = true)) then
      throw (Gen.engine.CreateError.UnknownParameter key)
  let mut t'4 : (Gen.engine.Step α) := default
  match name with
  | "deformation" =>
    let t'6 ← (Gen.projections.models.deformation.build (α := α)) params frame
    t'4 := t'6
  | "defmodel" =>
    let t'8 ← (Gen.projections.models.defmodel.build (α := α)) params frame
    t'4 := t'8
  | "tinshift" =>
    let t'10 ← (Gen.projections.models.tinshift.build (α := α)) params frame
    t'4 := t'10
  | "horner" =>
    let t'12 ← (Gen.projections.models.horner.build (α := α)) params frame
    t'4 := t'12
  | _ =>
    return none
  let step := t'4
  return some step

end ProjModel
