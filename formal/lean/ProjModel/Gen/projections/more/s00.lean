-- Written by formal/extract from src/projections/more.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.more.NatEarth where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.more.NatEarth2 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.more.Nicol where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.more.Poly (α : Type) where
  ml0 : α
  phi0 : α
  es : α
  one_es : α
  meridian : (Option (Gen.projmath.Meridian α))
deriving Inhabited

structure Gen.projections.more.Rpoly (α : Type) where
  phi0 : α
  mode : Bool
  fxa : α
  fxb : α
deriving Inhabited

structure Gen.projections.more.Urm5 (α : Type) where
  m : α
  rmn : α
  q3 : α
  n : α
deriving Inhabited

structure Gen.projections.more.Vandg where
  over : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.more.Vandg23 where
  third : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.more.Vandg4 where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.more.VANDG_TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.more.VANDG_C2_27 {α : Type} [Num α] : α :=
  (0.07407407407407407407 : α)

@[nospecialize] def Gen.projections.more.VANDG_HPISQ {α : Type} [Num α] : α :=
  (4.93480220054467930934 : α)

@[nospecialize] def Gen.projections.more.VANDG_PI4_3 {α : Type} [Num α] : α :=
  (4.18879020478639098458 : α)

@[nospecialize] def Gen.projections.more.VANDG_PISQ {α : Type} [Num α] : α :=
  (9.86960440108935861869 : α)

@[nospecialize] def Gen.projections.more.VANDG_THIRD {α : Type} [Num α] : α :=
  (0.33333333333333333333 : α)

@[nospecialize] def Gen.projections.more.VANDG_TPISQ {α : Type} [Num α] : α :=
  (19.73920880217871723738 : α)

@[nospecialize] def Gen.projections.more.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "urm5" =>
    t'1 := #["n", "q", "alpha"]
  | "rpoly" =>
    t'1 := #["lat_ts"]
  | "vandg" | "natearth" | "natearth2" | "poly" | "vandg2" | "vandg3" | "vandg4" | "nicol" =>
    t'1 := #[]
  | _ =>
    return none
  return some t'1

end ProjModel
