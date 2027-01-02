-- Written by formal/extract from src/projections/misc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.misc.s00
import ProjModel.Gen.projections.misc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.misc.August.toKernel {α : Type} [Num α] (self : Gen.projections.misc.August) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.August.forward (α := α) self, inverse := Gen.projections.misc.August.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Boggs.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Boggs) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Boggs.forward (α := α) self, inverse := Gen.projections.misc.Boggs.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Denoy.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Denoy) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Denoy.forward (α := α) self, inverse := Gen.projections.misc.Denoy.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Larr.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Larr) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Larr.forward (α := α) self, inverse := Gen.projections.misc.Larr.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Lask.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Lask) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Lask.forward (α := α) self, inverse := Gen.projections.misc.Lask.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Nell.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Nell) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Nell.forward (α := α) self, inverse := Gen.projections.misc.Nell.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Putp2.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Putp2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Putp2.forward (α := α) self, inverse := Gen.projections.misc.Putp2.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.Wag7.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Wag7) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Wag7.forward (α := α) self, inverse := Gen.projections.misc.Wag7.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.misc.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "august" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.August.toKernel (α := α) Gen.projections.misc.August.mk)
  | "boggs" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Boggs.toKernel (α := α) Gen.projections.misc.Boggs.mk)
  | "denoy" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Denoy.toKernel (α := α) Gen.projections.misc.Denoy.mk)
  | "larr" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Larr.toKernel (α := α) Gen.projections.misc.Larr.mk)
  | "lask" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Lask.toKernel (α := α) Gen.projections.misc.Lask.mk)
  | "nell" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Nell.toKernel (α := α) Gen.projections.misc.Nell.mk)
  | "putp2" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Putp2.toKernel (α := α) Gen.projections.misc.Putp2.mk)
  | "wag7" =>
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.misc.Wag7.toKernel (α := α) Gen.projections.misc.Wag7.mk)
  | _ =>
    return none
  let step := t'1
  return some step

end ProjModel
