-- Written by formal/extract from src/projections/mod_ster.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.mod_ster.ALASKA_ES {α : Type} [Num α] : α :=
  (0.00676866 : α)

structure Gen.projections.mod_ster.Complex (α : Type) where
  re : α
  im : α
deriving Inhabited

@[nospecialize] def Gen.projections.mod_ster.c {α : Type} [Num α] (re : α) (im : α) : (Gen.projections.mod_ster.Complex α) :=
  ({ re := re, im := im } : (Gen.projections.mod_ster.Complex α))

@[nospecialize] def Gen.projections.mod_ster.ALSK_E {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9945303 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0052083 : α) (-0.0027404 : α), (Gen.projections.mod_ster.c (α := α)) (0.0072721 : α) (0.0048181 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0151089 : α) (-0.1932526 : α), (Gen.projections.mod_ster.c (α := α)) (0.0642675 : α) (-0.1381226 : α), (Gen.projections.mod_ster.c (α := α)) (0.3582802 : α) (-0.2884586 : α)]

@[nospecialize] def Gen.projections.mod_ster.ALSK_S {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9972523 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0052513 : α) (-0.0041175 : α), (Gen.projections.mod_ster.c (α := α)) (0.0074606 : α) (0.0048125 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0153783 : α) (-0.1968253 : α), (Gen.projections.mod_ster.c (α := α)) (0.0636871 : α) (-0.1408027 : α), (Gen.projections.mod_ster.c (α := α)) (0.3660976 : α) (-0.2937382 : α)]

@[nospecialize] def Gen.projections.mod_ster.GS48 {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.98879 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (-0.050909 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.075528 : α) (0.0 : α)]

@[nospecialize] def Gen.projections.mod_ster.GS50_E {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9827497 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0210669 : α) (0.0053804 : α), (Gen.projections.mod_ster.c (α := α)) (-0.1031415 : α) (-0.0571664 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0323337 : α) (-0.0322847 : α), (Gen.projections.mod_ster.c (α := α)) (0.0502303 : α) (0.1211983 : α), (Gen.projections.mod_ster.c (α := α)) (0.0251805 : α) (0.0895678 : α),
    (Gen.projections.mod_ster.c (α := α)) (-0.0012315 : α) (-0.1416121 : α), (Gen.projections.mod_ster.c (α := α)) (0.0072202 : α) (-0.1317091 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0194029 : α) (0.0759677 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0210072 : α) (0.0834037 : α)]

@[nospecialize] def Gen.projections.mod_ster.GS50_S {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.9842990 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0211642 : α) (0.0037608 : α), (Gen.projections.mod_ster.c (α := α)) (-0.1036018 : α) (-0.0575102 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0329095 : α) (-0.0320119 : α), (Gen.projections.mod_ster.c (α := α)) (0.0499471 : α) (0.1223335 : α), (Gen.projections.mod_ster.c (α := α)) (0.0260460 : α) (0.0899805 : α),
    (Gen.projections.mod_ster.c (α := α)) (0.0007388 : α) (-0.1435792 : α), (Gen.projections.mod_ster.c (α := α)) (0.0075848 : α) (-0.1334108 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0216473 : α) (0.0776645 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0225161 : α) (0.0853673 : α)]

@[nospecialize] def Gen.projections.mod_ster.LEE_OS {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.721316 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (-0.0088162 : α) (-0.00617325 : α)]

@[nospecialize] def Gen.projections.mod_ster.MIL_OS {α : Type} [Num α] : (Array (Gen.projections.mod_ster.Complex α)) :=
  #[(Gen.projections.mod_ster.c (α := α)) (0.924500 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.0 : α) (0.0 : α), (Gen.projections.mod_ster.c (α := α)) (0.019430 : α) (0.0 : α)]

structure Gen.projections.mod_ster.ModSter (α : Type) where
  coeff : (Array (Gen.projections.mod_ster.Complex α))
  phi0 : α
  schio : α
  cchio : α
  e : α
  inverse_scale : α
deriving Inhabited

@[nospecialize] def Gen.projections.mod_ster.conformal {α : Type} [Num α] (phi : α) (e : α) : α :=
  (let esphi := e * (Num.sin phi); let ratio := Num.powf (((1.0 : α) - esphi) / ((1.0 : α) + esphi)) ((0.5 : α) * e); ((2.0 : α) * (Num.atan ((Num.tan (((Rs.fracPi2 : α) + phi) * (0.5 : α))) * ratio))) - (Rs.fracPi2 : α))

@[nospecialize] def Gen.projections.mod_ster.zpoly1 {α : Type} [Num α] (z : (Gen.projections.mod_ster.Complex α)) (coeff : (Array (Gen.projections.mod_ster.Complex α))) : (Gen.projections.mod_ster.Complex α) := Id.run do
  let mut a := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    let t := a.re
    a := ({ a with re := (term.re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
    a := ({ a with im := (term.im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t := a.re
  a := ({ a with re := (z.re * t) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  return a

@[nospecialize] def Gen.projections.mod_ster.EPSLN {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.projections.mod_ster.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

@[nospecialize] def Gen.projections.mod_ster.conformal_inverse_step {α : Type} [Num α] (chi : α) (phi : α) (esphi : α) (e : α) : α :=
  (let ratio := Num.powf (((1.0 : α) + esphi) / ((1.0 : α) - esphi)) ((0.5 : α) * e); (((2.0 : α) * (Num.atan ((Num.tan (((Rs.fracPi2 : α) + chi) * (0.5 : α))) * ratio))) - (Rs.fracPi2 : α)) - phi)

@[nospecialize] def Gen.projections.mod_ster.zpolyd1 {α : Type} [Num α] (z : (Gen.projections.mod_ster.Complex α)) (coeff : (Array (Gen.projections.mod_ster.Complex α))) : ((Gen.projections.mod_ster.Complex α) × (Gen.projections.mod_ster.Complex α)) := Id.run do
  let mut index := (Int.ofNat coeff.size) - (1 : Int)
  let mut a := Rs.idx coeff index
  let mut b := a
  let mut first := true
  for _ in [0:Rs.loopFuel] do
    if ¬ (index > (0 : Int)) then break
    if first = true then
      first := false
    else
      let t := b.re
      b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.mod_ster.Complex α))
      b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
    index := index - (1 : Int)
    let t := a.re
    a := ({ a with re := ((Rs.idx coeff index).re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
    a := ({ a with im := ((Rs.idx coeff index).im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t := b.re
  b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.mod_ster.Complex α))
  b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.mod_ster.Complex α))
  let t'1 := a.re
  a := ({ a with re := (z.re * t'1) - (z.im * a.im) } : (Gen.projections.mod_ster.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t'1) } : (Gen.projections.mod_ster.Complex α))
  return (a, b)

@[nospecialize] def Gen.projections.mod_ster.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "alsk" | "gs50" | "gs48" | "lee_os" | "mil_os" => some #[] | _ => none

end ProjModel
