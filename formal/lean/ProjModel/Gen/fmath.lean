-- Written by formal/extract from src/fmath.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.fmath.atanh_libm {α : Type} [Num α] (x : α) : α := Id.run do
  let TINY : α := (3.725290298461914e-9 : α)
  let xa := Num.abs x
  let mut t'1 : α := default
  if xa < (0.5 : α) then
    if xa < TINY then
      return x
    let t := xa + xa
    t'1 := (0.5 : α) * (Num.ln1p (t + ((t * xa) / ((1.0 : α) - xa))))
  else
    if xa < (1.0 : α) then
      t'1 := (0.5 : α) * (Num.ln1p ((xa + xa) / ((1.0 : α) - xa)))
    else
      if xa > (1.0 : α) then
        if True then
          let zero := x - x
          return zero / zero
      else
        return x / (0.0 : α)
  let t := t'1
  return Num.copysign t x

@[nospecialize] def Gen.fmath.ATANH_TAIL {α : Type} [Num α] : (Array α) :=
  #[(1.0 : α) / (3.0 : α), (1.0 : α) / (5.0 : α), (1.0 : α) / (7.0 : α), (1.0 : α) / (9.0 : α), (1.0 : α) / (11.0 : α), (1.0 : α) / (13.0 : α),
    (1.0 : α) / (15.0 : α), (1.0 : α) / (17.0 : α), (1.0 : α) / (19.0 : α), (1.0 : α) / (21.0 : α), (1.0 : α) / (23.0 : α), (1.0 : α) / (25.0 : α)]

@[nospecialize] def Gen.fmath.SCALAR_SERIES_LIMIT {α : Type} [Num α] : α :=
  (0.1 : α)

@[nospecialize] def Gen.fmath.estrin9 {α : Type} [Num α] (x : α) (c : (Array α)) : α :=
  (let x2 := x * x; let x4 := x2 * x2; let low := (((Rs.idx c (0 : Int)) + ((Rs.idx c (1 : Int)) * x)) + (x2 * ((Rs.idx c (2 : Int)) + ((Rs.idx c (3 : Int)) * x)))) + (x4 * (((Rs.idx c (4 : Int)) + ((Rs.idx c (5 : Int)) * x)) + (x2 * ((Rs.idx c (6 : Int)) + ((Rs.idx c (7 : Int)) * x))))); low + ((x4 * x4) * (Rs.idx c (8 : Int))))

@[nospecialize] def Gen.fmath.atanh_small {α : Type} [Num α] (x : α) : (Option α) :=
  if (Num.abs x) < (Gen.fmath.SCALAR_SERIES_LIMIT (α := α) : α) then (let z := x * x; some (((x * z) * ((Gen.fmath.estrin9 (α := α)) z (Rs.slice (Gen.fmath.ATANH_TAIL (α := α) : (Array α)) (0 : Int) (9 : Int)))) + x)) else none

@[nospecialize] def Gen.fmath.ASINH_SERIES {α : Type} [Num α] : (Array α) :=
  #[(-0.16666666666666666 : α), (0.075 : α), (-0.044642857142857144 : α), (0.030381944444444444 : α), (-0.022372159090909092 : α), (0.017352764423076924 : α),
    (-0.01396484375 : α), (0.011551800896139705 : α), (-0.009761609529194078 : α), (0.008390335809616815 : α), (-0.0073125258735988454 : α)]

@[nospecialize] def Gen.fmath.asinh {α : Type} [Num α] (x : α) : α :=
  if (Num.abs x) < (Gen.fmath.SCALAR_SERIES_LIMIT (α := α) : α) then (let z := x * x; ((x * z) * ((Gen.fmath.estrin9 (α := α)) z (Rs.slice (Gen.fmath.ASINH_SERIES (α := α) : (Array α)) (0 : Int) (9 : Int)))) + x) else (Num.asinh x)

@[nospecialize] def Gen.fmath.hypot {α : Type} [Num α] (x : α) (y : α) : α :=
  (let a := Num.abs x; let b := Num.abs y; let big := Num.max a b; let small := Num.min a b; if ((a + b) < (1.0e150 : α)) ∧ ((big > (1.0e-150 : α)) ∨ (Num.eq big (0.0 : α))) then (Num.sqrt ((big * big) + (small * small))) else (Num.hypot x y))

@[nospecialize] def Gen.fmath.SINH_COEFFS {α : Type} [Num α] : (Array α) :=
  #[(1.0 : α) / (6.0 : α), (1.0 : α) / (120.0 : α), (1.0 : α) / (5040.0 : α), (1.0 : α) / (362880.0 : α), (1.0 : α) / (39916800.0 : α), (1.0 : α) / (6227020800.0 : α), (1.0 : α) / (1307674368000.0 : α), (1.0 : α) / (355687428096000.0 : α)]

@[nospecialize] def Gen.fmath.estrin6 {α : Type} [Num α] (x : α) (c : (Array α)) : α :=
  (let x2 := x * x; (((Rs.idx c (0 : Int)) + ((Rs.idx c (1 : Int)) * x)) + (x2 * ((Rs.idx c (2 : Int)) + ((Rs.idx c (3 : Int)) * x)))) + ((x2 * x2) * ((Rs.idx c (4 : Int)) + ((Rs.idx c (5 : Int)) * x))))

@[nospecialize] def Gen.fmath.sinh {α : Type} [Num α] (x : α) : α :=
  if (Num.abs x) < (Gen.fmath.SCALAR_SERIES_LIMIT (α := α) : α) then (let z := x * x; ((x * z) * ((Gen.fmath.estrin6 (α := α)) z (Rs.slice (Gen.fmath.SINH_COEFFS (α := α) : (Array α)) (0 : Int) (6 : Int)))) + x) else (Num.sinh x)

end ProjModel
