-- Written by formal/extract from src/projections/guyou.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.guyou.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "guyou" then (some #[]) else none

structure Gen.projections.guyou.Guyou where
deriving Inhabited, Repr, DecidableEq

def Gen.projections.guyou.POLE_Y {α : Type} [Num α] : α :=
  (1.85407 : α)

def Gen.projections.guyou.RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865475244008443620 : α)

def Gen.projections.guyou.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

def Gen.projections.guyou.acos_proj {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aacos (α := α)) value)

def Gen.projections.guyou.asin_proj {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) value)

def Gen.projections.guyou.M_2_PI {α : Type} [Num α] : α :=
  (0.63661977236758134308 : α)

def Gen.projections.guyou.ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
  let C0 : α := (2.19174570831038 : α)
  let C : (Array α) := #[(-8.58691003636495e-07 : α), (2.02692115653689e-07 : α), (3.12960480765314e-05 : α), (5.30394739921063e-05 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]
  let y := phi * (Gen.projections.guyou.M_2_PI (α := α) : α)
  let y'1 := (((2.0 : α) * y) * y) - (1.0 : α)
  let y2 := (2.0 : α) * y'1
  let mut d1 := (0.0 : α)
  let mut d2 := (0.0 : α)
  for coefficient in C do
    let temp := d1
    d1 := ((y2 * d1) - d2) + coefficient
    d2 := temp
  return phi * (((y'1 * d1) - d2) + ((0.5 : α) * C0))

def Gen.projections.guyou.Guyou.forward {α : Type} [Num α] (self : Gen.projections.guyou.Guyou) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.guyou.Guyou.inverse {α : Type} [Num α] (self : Gen.projections.guyou.Guyou) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

end ProjModel
