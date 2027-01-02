-- Written by formal/extract from src/projections/qsc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.qsc.s00
import ProjModel.Gen.projections.qsc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.qsc.Qsc.toKernel {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.qsc.Qsc.forward (α := α) self, inverse := Gen.projections.qsc.Qsc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.qsc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "qsc" then
    return none
  let earth := frame.earth
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
  let ellipsoidal := decide (¬ Num.eq es (0.0 : α))
  let one_minus_f := if ellipsoidal = true then (Num.sqrt ((1.0 : α) - es)) else (1.0 : α)
  let face := if frame.phi0 ≥ ((Rs.fracPi2 : α) - ((Rs.fracPi4 : α) / (2.0 : α))) then Gen.projections.qsc.Face.Top else (if frame.phi0 ≤ (-((Rs.fracPi2 : α) - ((Rs.fracPi4 : α) / (2.0 : α)))) then Gen.projections.qsc.Face.Bottom else (if (Num.abs frame.lam0) ≤ (Rs.fracPi4 : α) then Gen.projections.qsc.Face.Front else (if (Num.abs frame.lam0) ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α)) then (if frame.lam0 > (0.0 : α) then Gen.projections.qsc.Face.Right else Gen.projections.qsc.Face.Left) else Gen.projections.qsc.Face.Back)))
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.qsc.Qsc.toKernel (α := α) ({ face := face, ellipsoidal := ellipsoidal, a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth, b := (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * one_minus_f, one_minus_f := one_minus_f, one_minus_f_sq := one_minus_f * one_minus_f } : (Gen.projections.qsc.Qsc α))))

end ProjModel
