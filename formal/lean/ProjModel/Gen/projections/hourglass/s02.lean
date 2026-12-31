-- Written by formal/extract from src/projections/hourglass.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.hourglass.s00
import ProjModel.Gen.projections.hourglass.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.hourglass.Hourglass.toKernel {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.hourglass.Hourglass.forward (α := α) self, inverse := Gen.projections.hourglass.Hourglass.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.hourglass.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "hourglass" then
    return none
  let t'1 ← (Gen.projections.hourglass.positive_param (α := α)) params "n"
  let n := t'1
  let t'2 ← (Gen.projections.hourglass.positive_param (α := α)) params "s"
  let s := t'2
  let mut t'3 : Int := default
  if (Gen.engine.Params.flag (α := α) params "outinvalid") = true then
    let t'4 ← Gen.engine.Params.integer (α := α) params "outinvalid"
    t'3 := t'4.getD (0 : Int)
  else
    t'3 := (1 : Int)
  let outinvalid := t'3
  let np1 := n + (1.0 : α)
  let earth := frame.earth
  let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
  let (l, qp, ellips) := if ¬ Num.eq e (0.0 : α) then (let factor := (1.0 : α) + (((Gen.ellipsoid.Ellipsoid.one_es (α := α) earth) / e) * (Num.atanh e)); let l := Num.sqrt ((((Rs.fracPi2 : α) * np1) / n) * factor); (l, (Gen.projmath.authalic_q (α := α)) (1.0 : α) e (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth), true)) else (Num.sqrt (((Num.pi : α) * np1) / n), (2.0 : α), false)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.hourglass.Hourglass.toKernel (α := α) ({ n := n, np1 := np1, sqrts := Num.sqrt s, l := l, l_nm1_n := Num.powf l ((n - (1.0 : α)) / n), l_1mn := Num.powf l ((1.0 : α) - n), qp := qp, outinvalid := outinvalid, ellips := ellips, en := Gen.ellipsoid.Ellipsoid.n' (α := α) earth, e := e, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth } : (Gen.projections.hourglass.Hourglass α))))

end ProjModel
