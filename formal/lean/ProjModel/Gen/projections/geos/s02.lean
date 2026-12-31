-- Written by formal/extract from src/projections/geos.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.geos.s00
import ProjModel.Gen.projections.geos.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.geos.Geos.toKernel {α : Type} [Num α] (self : (Gen.projections.geos.Geos α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.geos.Geos.forward (α := α) self, inverse := Gen.projections.geos.Geos.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.geos.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "geos" then
    return none
  let mut t'1 : Bool := default
  match Gen.engine.Params.text (α := α) params "sweep" with
  | none =>
    t'1 := false
  | some "x" =>
    t'1 := true
  | some "y" =>
    t'1 := false
  | some _ =>
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for sweep: it should be equal to x or y.")
  let flip_axis := t'1
  let t'2 ← Gen.engine.Params.number (α := α) params "h"
  let radius_g_1 := (t'2.getD (0.0 : α)) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  if (radius_g_1 ≤ (0.0 : α)) ∨ (radius_g_1 > (1.0e10 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h.")
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.geos.Geos.toKernel (α := α) ({ radius_p := if ellips = true then (Num.sqrt one_es) else (1.0 : α), radius_p2 := if ellips = true then one_es else (1.0 : α), radius_p_inv2 := if ellips = true then ((1.0 : α) / one_es) else (1.0 : α), radius_g := (1.0 : α) + radius_g_1, radius_g_1 := radius_g_1, c := (((1.0 : α) + radius_g_1) * ((1.0 : α) + radius_g_1)) - (1.0 : α), flip_axis := flip_axis, ellips := ellips } : (Gen.projections.geos.Geos α))))

end ProjModel
