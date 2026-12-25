-- Written by formal/extract from src/projections/guyou.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.guyou.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.guyou.acos_proj {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) value)

@[nospecialize] def Gen.projections.guyou.asin_proj {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) value)

@[nospecialize] def Gen.projections.guyou.Guyou.forward {α : Type} [Num α] (self : Gen.projections.guyou.Guyou) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ((Num.abs lam) - (Gen.projections.guyou.TOL (α := α) : α)) > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) < (Gen.projections.guyou.TOL (α := α) : α) then
    let y := if phi < (0.0 : α) then (-(Gen.projections.guyou.POLE_Y (α := α) : α)) else (Gen.projections.guyou.POLE_Y (α := α) : α)
    return ((0.0 : α), y)
  let sl := Num.sin lam
  let sp := Num.sin phi
  let cp := Num.cos phi
  let t'1 ← (Gen.projections.guyou.acos_proj (α := α)) (((cp * sl) - sp) * (Gen.projections.guyou.RSQRT2 (α := α) : α))
  let a := t'1
  let t'2 ← (Gen.projections.guyou.acos_proj (α := α)) (((cp * sl) + sp) * (Gen.projections.guyou.RSQRT2 (α := α) : α))
  let b := t'2
  let sm := decide (lam < (0.0 : α))
  let sn := decide (phi < (0.0 : α))
  let cos_sum := Num.cos (a + b)
  let min_cos := if cos_sum < (0.0 : α) then cos_sum else (0.0 : α)
  let t'3 ← (Gen.projections.guyou.asin_proj (α := α)) (Num.sqrt ((1.0 : α) + min_cos))
  let mut m := t'3
  if sm = true then
    m := -m
  let cos_diff := Num.cos (a - b)
  let max_cos := if (0.0 : α) < cos_diff then cos_diff else (0.0 : α)
  let t'4 ← (Gen.projections.guyou.asin_proj (α := α)) (Num.sqrt (Num.abs ((1.0 : α) - max_cos)))
  let mut n := t'4
  if sn = true then
    n := -n
  return ((Gen.projections.guyou.ell_int_5 (α := α)) m, (Gen.projections.guyou.ell_int_5 (α := α)) n)

@[nospecialize] def Gen.projections.guyou.Guyou.inverse {α : Type} [Num α] (self : Gen.projections.guyou.Guyou) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.guyou.Guyou.toKernel {α : Type} [Num α] (self : Gen.projections.guyou.Guyou) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.guyou.Guyou.forward (α := α) self, inverse := Gen.projections.guyou.Guyou.inverse (α := α) self }
  base

end ProjModel
