-- Written by formal/extract from src/projections/sphere3.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere3.s00
import ProjModel.Gen.projections.sphere3.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere3.Aitoff.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Aitoff.forward (α := α) self, inverse := Gen.projections.sphere3.Aitoff.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere3.Sconic.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Sconic.forward (α := α) self, inverse := Gen.projections.sphere3.Sconic.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere3.step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Step α) :=
  (Gen.engine.classic_step (α := α)) frame kernel

@[nospecialize] def Gen.projections.sphere3.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : Gen.projections.sphere3.ConicKind := default
  match name with
  | "euler" =>
    t'1 := Gen.projections.sphere3.ConicKind.Euler
  | "murd1" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd1
  | "murd2" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd2
  | "murd3" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd3
  | "pconic" =>
    t'1 := Gen.projections.sphere3.ConicKind.Pconic
  | "tissot" =>
    t'1 := Gen.projections.sphere3.ConicKind.Tissot
  | "vitk1" =>
    t'1 := Gen.projections.sphere3.ConicKind.Vitk1
  | "aitoff" =>
    return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Aitoff.toKernel (α := α) ({ wintri := false, cosphi1 := (1.0 : α) } : (Gen.projections.sphere3.Aitoff α))))
  | "wintri" =>
    let mut t'11 : α := default
    if (Gen.engine.Params.flag (α := α) params "lat_1") = true then
      let t'12 ← Gen.engine.Params.radians (α := α) params "lat_1"
      let lat1 := t'12.getD (0.0 : α)
      let cosphi1 := Num.cos lat1
      if Num.eq cosphi1 (0.0 : α) then
        throw (Gen.engine.CreateError.IllegalValue "lat_1")
      t'11 := cosphi1
    else
      t'11 := (0.636619772367581343 : α)
    let cosphi1 := t'11
    return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Aitoff.toKernel (α := α) ({ wintri := true, cosphi1 := cosphi1 } : (Gen.projections.sphere3.Aitoff α))))
  | _ =>
    return none
  let kind := t'1
  let t'14 ← (Gen.projections.sphere3.sconic (α := α)) frame params kind
  return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Sconic.toKernel (α := α) t'14))

end ProjModel
