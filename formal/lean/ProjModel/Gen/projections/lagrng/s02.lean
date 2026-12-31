-- Written by formal/extract from src/projections/lagrng.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.lagrng.s00
import ProjModel.Gen.projections.lagrng.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.lagrng.Lagrange.toKernel {α : Type} [Num α] (self : (Gen.projections.lagrng.Lagrange α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.lagrng.Lagrange.forward (α := α) self, inverse := Gen.projections.lagrng.Lagrange.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.lagrng.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "lagrng" then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params "W"
  let w := t'1.getD (2.0 : α)
  if w ≤ (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for W: it should be > 0")
  let hw := (0.5 : α) * w
  let rw := (1.0 : α) / w
  let hrw := (0.5 : α) * rw
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let sin_phi1 := Num.sin (t'2.getD (0.0 : α))
  if (Num.abs ((Num.abs sin_phi1) - (1.0 : α))) < (Gen.projections.lagrng.TOL (α := α) : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be < 90°")
  let a1 := Num.powf (((1.0 : α) - sin_phi1) / ((1.0 : α) + sin_phi1)) hrw
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.lagrng.Lagrange.toKernel (α := α) ({ a1 := a1, a2 := a1 * a1, hrw := hrw, hw := hw, rw := rw, w := w } : (Gen.projections.lagrng.Lagrange α))))

end ProjModel
