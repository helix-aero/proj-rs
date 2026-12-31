-- Written by formal/extract from src/projections/sphere_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.sphere_ops.s00
import ProjModel.Gen.projections.sphere_ops.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere_ops.EqEarth.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere_ops.EqEarth α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere_ops.EqEarth.forward (α := α) self, inverse := Gen.projections.sphere_ops.EqEarth.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere_ops.Bertin1953.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere_ops.Bertin1953 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere_ops.Bertin1953.forward (α := α) self, inverse := Gen.projections.sphere_ops.Bertin1953.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere_ops.bertin_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut placed := frame
  placed := ({ placed with lam0 := (0.0 : α) } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α) } : (Gen.engine.Frame α))
  let t'1 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α))
  placed := ({ placed with earth := t'1 } : (Gen.engine.Frame α))
  placed := ({ placed with factor_es := (0.0 : α) } : (Gen.engine.Frame α))
  return (Gen.engine.classic_step (α := α)) placed (Gen.projections.sphere_ops.Bertin1953.toKernel (α := α) ({ cos_delta_phi := Num.cos (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), sin_delta_phi := Num.sin (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), cos_delta_gamma := (1.0 : α), sin_delta_gamma := (0.0 : α) } : (Gen.projections.sphere_ops.Bertin1953 α)))

@[nospecialize] def Gen.projections.sphere_ops.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "eqearth" =>
    return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.sphere_ops.EqEarth.toKernel (α := α) ((Gen.projections.sphere_ops.eqearth_kernel (α := α)) frame)))
  | "bertin1953" =>
    let t'3 ← (Gen.projections.sphere_ops.bertin_step (α := α)) frame
    return some t'3
  | _ =>
    return none

end ProjModel
