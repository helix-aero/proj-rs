-- Written by formal/extract from src/projections/nzmg.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.nzmg.AXIS {α : Type} [Num α] : α :=
  (6378388.0 : α)

@[nospecialize] def Gen.projections.nzmg.FALSE_EASTING {α : Type} [Num α] : α :=
  (2510000.0 : α)

@[nospecialize] def Gen.projections.nzmg.FALSE_NORTHING {α : Type} [Num α] : α :=
  (6023150.0 : α)

structure Gen.projections.nzmg.Complex (α : Type) where
  re : α
  im : α
deriving Inhabited

@[nospecialize] def Gen.projections.nzmg.BF {α : Type} [Num α] : (Array (Gen.projections.nzmg.Complex α)) :=
  #[({ re := (0.7557853228 : α), im := (0.0 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (0.249204646 : α), im := (0.003371507 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.001541739 : α), im := (0.041058560 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.10162907 : α), im := (0.01727609 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.26623489 : α), im := (-0.36249218 : α) } : (Gen.projections.nzmg.Complex α)), ({ re := (-0.6870983 : α), im := (-1.1651967 : α) } : (Gen.projections.nzmg.Complex α))]

@[nospecialize] def Gen.projections.nzmg.RAD_TO_SEC5 {α : Type} [Num α] : α :=
  (2.062648062470963551564733573 : α)

@[nospecialize] def Gen.projections.nzmg.TPSI {α : Type} [Num α] : (Array α) :=
  #[(0.6399175073 : α), (-0.1358797613 : α), (0.063294409 : α), (-0.02526853 : α), (0.0117879 : α), (-0.0055161 : α),
    (0.0026906 : α), (-0.001333 : α), (0.00067 : α), (-0.00034 : α)]

@[nospecialize] def Gen.projections.nzmg.horner {α : Type} [Num α] (value : α) (coeff : (Array α)) : α := Id.run do
  let mut acc := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    acc := term + (value * acc)
  return acc * value

@[nospecialize] def Gen.projections.nzmg.zpoly1 {α : Type} [Num α] (z : (Gen.projections.nzmg.Complex α)) (coeff : (Array (Gen.projections.nzmg.Complex α))) : (Gen.projections.nzmg.Complex α) := Id.run do
  let mut a := Rs.idx coeff ((Int.ofNat coeff.size) - (1 : Int))
  for term in Rs.slice coeff.reverse (1 : Int) (Int.ofNat coeff.reverse.size) do
    let t := a.re
    a := ({ a with re := (term.re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
    a := ({ a with im := (term.im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t := a.re
  a := ({ a with re := (z.re * t) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  return a

@[nospecialize] def Gen.projections.nzmg.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.projections.nzmg.EPSLN {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.nzmg.SEC5_TO_RAD {α : Type} [Num α] : α :=
  (0.4848136811095359935899141023 : α)

@[nospecialize] def Gen.projections.nzmg.TPHI {α : Type} [Num α] : (Array α) :=
  #[(1.5627014243 : α), (0.5185406398 : α), (-0.03333098 : α), (-0.1052906 : α), (-0.0368594 : α), (0.007317 : α),
    (0.01220 : α), (0.00394 : α), (-0.0013 : α)]

@[nospecialize] def Gen.projections.nzmg.zpolyd1 {α : Type} [Num α] (z : (Gen.projections.nzmg.Complex α)) (coeff : (Array (Gen.projections.nzmg.Complex α))) : ((Gen.projections.nzmg.Complex α) × (Gen.projections.nzmg.Complex α)) := Id.run do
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
      b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.nzmg.Complex α))
      b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
    index := index - (1 : Int)
    let t := a.re
    a := ({ a with re := ((Rs.idx coeff index).re + (z.re * t)) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
    a := ({ a with im := ((Rs.idx coeff index).im + (z.re * a.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t := b.re
  b := ({ b with re := (a.re + (z.re * t)) - (z.im * b.im) } : (Gen.projections.nzmg.Complex α))
  b := ({ b with im := (a.im + (z.re * b.im)) + (z.im * t) } : (Gen.projections.nzmg.Complex α))
  let t'1 := a.re
  a := ({ a with re := (z.re * t'1) - (z.im * a.im) } : (Gen.projections.nzmg.Complex α))
  a := ({ a with im := (z.re * a.im) + (z.im * t'1) } : (Gen.projections.nzmg.Complex α))
  return (a, b)

@[nospecialize] def Gen.projections.nzmg.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "nzmg" then (some #[]) else none

end ProjModel
