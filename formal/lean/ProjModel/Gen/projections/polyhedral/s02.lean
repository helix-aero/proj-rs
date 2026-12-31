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

@[nospecialize] def Gen.projections.polyhedral.Poly.toKernel {α : Type} [Num α] (self : (Gen.projections.polyhedral.Poly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.polyhedral.Poly.forward (α := α) self, inverse := Gen.projections.polyhedral.Poly.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.polyhedral.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.projections.polyhedral.Spec α) := default
  match name with
  | "tsea" =>
    let t'3 ← (Gen.projections.polyhedral.tsea_spec (α := α)) params
    t'1 := t'3
  | "dsea" =>
    let t'5 ← Gen.engine.Params.switch (α := α) params "dual"
    if t'5 = true then
      let t'6 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame true false
      t'1 := t'6
    else
      let t'7 ← (Gen.projections.polyhedral.dodeca_spec (α := α)) params false
      t'1 := t'7
  | "isea" =>
    let t'9 ← Gen.engine.Params.switch (α := α) params "dual"
    if t'9 = true then
      let t'10 ← (Gen.projections.polyhedral.dodeca_spec (α := α)) params true
      t'1 := t'10
    else
      let t'11 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame false true
      t'1 := t'11
  | "ivea" =>
    let t'13 ← (Gen.projections.polyhedral.icosa_spec (α := α)) params frame true true
    t'1 := t'13
  | _ =>
    return none
  let spec := t'1
  let t'15 ← (Gen.projections.polyhedral.assemble (α := α)) params frame spec
  let kernel := t'15
  let mut placed := frame
  placed := ({ placed with lam0 := (0.0 : α) } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := (0.0 : α) } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.polyhedral.Poly.toKernel (α := α) kernel))

end ProjModel
