-- Written by formal/extract from src/projections/airocean.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.airocean.s00
import ProjModel.Gen.projections.airocean.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.airocean.Airocean.toKernel {α : Type} [Num α] (self : (Gen.projections.airocean.Airocean α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.airocean.Airocean.forward (α := α) self, inverse := Gen.projections.airocean.Airocean.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.airocean.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "airocean" then
    return none
  let mut t'1 : Bool := default
  match Gen.engine.Params.text (α := α) params "orient" with
  | none | some "vertical" =>
    t'1 := false
  | some "horizontal" =>
    t'1 := true
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "orient")
  let horizontal := t'1
  let earth := frame.earth
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.airocean.Airocean.toKernel (α := α) ((Gen.projections.airocean.Airocean.new (α := α)) horizontal (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) (Gen.ellipsoid.Ellipsoid.b (α := α) earth) (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))))

end ProjModel
