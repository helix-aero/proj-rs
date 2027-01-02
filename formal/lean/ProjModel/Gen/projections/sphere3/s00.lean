-- Written by formal/extract from src/projections/sphere3.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.sphere3.Aitoff (α : Type) where
  wintri : Bool
  cosphi1 : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere3.aitoff_forward {α : Type} [Num α] (lam : α) (phi : α) : (α × α) :=
  (let sin_half_lam := Num.sin ((0.5 : α) * lam); let sin_phi := Num.sin phi; let cos_phi := Num.cos phi; let sin_alpha := Num.hypot (cos_phi * sin_half_lam) sin_phi; let scale := if Num.eq sin_alpha (0.0 : α) then (1.0 : α) else ((Num.atan2 sin_alpha (cos_phi * (Num.cos ((0.5 : α) * lam)))) / sin_alpha); ((((2.0 : α) * cos_phi) * sin_half_lam) * scale, sin_phi * scale))

@[nospecialize] def Gen.projections.sphere3.EPSILON {α : Type} [Num α] : α :=
  (1.0e-12 : α)

inductive Gen.projections.sphere3.ConicKind where
  | Euler
  | Murd1
  | Murd2
  | Murd3
  | Pconic
  | Tissot
  | Vitk1
deriving Inhabited, Repr, DecidableEq
def Gen.projections.sphere3.ConicKind.toIdx : Gen.projections.sphere3.ConicKind → Int
  | .Euler => 0
  | .Murd1 => 1
  | .Murd2 => 2
  | .Murd3 => 3
  | .Pconic => 4
  | .Tissot => 5
  | .Vitk1 => 6

structure Gen.projections.sphere3.Sconic (α : Type) where
  n : α
  rho_c : α
  rho_0 : α
  sig : α
  c1 : α
  c2 : α
  kind : Gen.projections.sphere3.ConicKind
deriving Inhabited

@[nospecialize] def Gen.projections.sphere3.LAT_1 {α : Type} [Num α] : (Array String) :=
  #["lat_1"]

@[nospecialize] def Gen.projections.sphere3.LAT_12 {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2"]

@[nospecialize] def Gen.projections.sphere3.NONE {α : Type} [Num α] : (Array String) :=
  #[]

@[nospecialize] def Gen.projections.sphere3.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "euler" | "murd1" | "murd2" | "murd3" | "pconic" | "tissot" | "vitk1" =>
    t'1 := (Gen.projections.sphere3.LAT_12 (α := α) : (Array String))
  | "wintri" =>
    t'1 := (Gen.projections.sphere3.LAT_1 (α := α) : (Array String))
  | "aitoff" =>
    t'1 := (Gen.projections.sphere3.NONE (α := α) : (Array String))
  | _ =>
    return none
  return some t'1

end ProjModel
