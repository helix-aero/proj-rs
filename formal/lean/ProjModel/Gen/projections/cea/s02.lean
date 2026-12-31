-- Written by formal/extract from src/projections/cea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.cea.s00
import ProjModel.Gen.projections.cea.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.cea.Cea.toKernel {α : Type} [Num α] (self : (Gen.projections.cea.Cea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.cea.Cea.forward (α := α) self, inverse := Gen.projections.cea.Cea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.cea.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "cea" then
    return none
  let mut k0 := frame.k0
  let ellips := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α))
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  match t'1 with
  | some lat_ts =>
    k0 := Num.cos lat_ts
    if k0 < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_ts")
    if ellips = true then
      let t := Num.sin lat_ts
      k0 := k0 / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * t) * t)))
  | _ =>
    pure ()
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth
  let qp := if ellips = true then ((Gen.projmath.authalic_q (α := α)) (1.0 : α) e one_es) else (0.0 : α)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.cea.Cea.toKernel (α := α) ({ k0 := k0, ellips := ellips, e := e, n := Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, one_es := one_es, qp := qp } : (Gen.projections.cea.Cea α))))

end ProjModel
