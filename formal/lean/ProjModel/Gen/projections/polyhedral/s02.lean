-- Written by formal/extract from src/projections/polyhedral.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.polyhedral.s00
import ProjModel.Gen.projections.polyhedral.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.polyhedral.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.projections.polyhedral.Spec α) := default
  match name with
  | "tsea" =>
    let t'3 ← (Gen.projections.polyhedral.tsea_spec (α := α)) params
    t'1 := t'3
  | "dsea" =>
    if (Gen.engine.Params.flag (α := α) params "dual") = true then
      let t'5 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame true false
      t'1 := t'5
    else
      let t'6 ← (Gen.projections.polyhedral.dodeca_spec (α := α)) params false
      t'1 := t'6
  | "isea" =>
    if (Gen.engine.Params.flag (α := α) params "dual") = true then
      let t'8 ← (Gen.projections.polyhedral.dodeca_spec (α := α)) params true
      t'1 := t'8
    else
      let t'9 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame false true
      t'1 := t'9
  | "ivea" =>
    let t'11 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame true true
    t'1 := t'11
  | _ =>
    return none
  let spec := t'1
  let t'13 ← (Gen.projections.polyhedral.assemble (α := α)) params frame spec
  let kernel := t'13
  let mut placed := frame
  placed := ({ placed with lam0 := (0.0 : α) } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := (0.0 : α) } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.polyhedral.Poly.toKernel (α := α) kernel))

end ProjModel
