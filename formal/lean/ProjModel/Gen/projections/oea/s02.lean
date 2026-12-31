-- Written by formal/extract from src/projections/oea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.oea.s00
import ProjModel.Gen.projections.oea.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.oea.Oea.toKernel {α : Type} [Num α] (self : (Gen.projections.oea.Oea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.oea.Oea.forward (α := α) self, inverse := Gen.projections.oea.Oea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.oea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "oea" then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params "n"
  let n := t'1.getD (0.0 : α)
  if n ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "n")
  let t'2 ← Gen.engine.Params.number (α := α) params "m"
  let m := t'2.getD (0.0 : α)
  if m ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "m")
  let t'3 ← Gen.engine.Params.radians (α := α) params "theta"
  let theta := t'3.getD (0.0 : α)
  let rn := (1.0 : α) / n
  let rm := (1.0 : α) / m
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.oea.Oea.toKernel (α := α) ({ theta := theta, m := m, n := n, two_r_m := (2.0 : α) * rm, two_r_n := (2.0 : α) * rn, rm := rm, rn := rn, hm := (0.5 : α) * m, hn := (0.5 : α) * n, cp0 := Num.cos frame.phi0, sp0 := Num.sin frame.phi0 } : (Gen.projections.oea.Oea α))))

end ProjModel
