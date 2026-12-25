-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.defmodel.s13
import ProjModel.Gen.projections.models.deformation.s13
import ProjModel.Gen.projections.models.horner.s02
import ProjModel.Gen.projections.models.tinshift.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "deformation" =>
    let t'3 ← (Gen.projections.models.deformation.build (α := α)) params frame
    t'1 := t'3
  | "defmodel" =>
    let t'5 ← (Gen.projections.models.defmodel.build (α := α)) params frame
    t'1 := t'5
  | "tinshift" =>
    let t'7 ← (Gen.projections.models.tinshift.build (α := α)) params frame
    t'1 := t'7
  | "horner" =>
    let t'9 ← (Gen.projections.models.horner.build (α := α)) params frame
    t'1 := t'9
  | _ =>
    return none
  let step := t'1
  return some step

end ProjModel
