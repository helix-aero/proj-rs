-- Written by formal/extract from src/projections/guyou.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.guyou.Guyou where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.guyou.POLE_Y {α : Type} [Num α] : α :=
  (1.85407 : α)

@[nospecialize] def Gen.projections.guyou.RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865475244008443620 : α)

@[nospecialize] def Gen.projections.guyou.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

@[nospecialize] def Gen.projections.guyou.M_2_PI {α : Type} [Num α] : α :=
  (0.63661977236758134308 : α)

@[nospecialize] def Gen.projections.guyou.ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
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

@[nospecialize] def Gen.projections.guyou.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "guyou" then (some #[]) else none

end ProjModel
