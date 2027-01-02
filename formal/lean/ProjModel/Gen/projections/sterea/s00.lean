-- Written by formal/extract from src/projections/sterea.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.sterea.Gauss (α : Type) where
  c : α
  k : α
  e : α
  ratexp : α
  inv_c : α
  cgb : (Array α)
deriving Inhabited

structure Gen.projections.sterea.Sterea (α : Type) where
  gauss : (Gen.projections.sterea.Gauss α)
  sinc0 : α
  cosc0 : α
  r2 : α
  k0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.sterea.srat {α : Type} [Num α] (esinp : α) (ratexp : α) : α :=
  Num.powf (((1.0 : α) - esinp) / ((1.0 : α) + esinp)) ratexp

@[nospecialize] def Gen.projections.sterea.Gauss.forward {α : Type} [Num α] (self : (Gen.projections.sterea.Gauss α)) (lam : α) (phi : α) : (α × α) :=
  (let phi'1 := ((2.0 : α) * (Num.atan ((self.k * (Num.powf (Num.tan (((0.5 : α) * phi) + (Rs.fracPi4 : α))) self.c)) * ((Gen.projections.sterea.srat (α := α)) (self.e * (Num.sin phi)) self.ratexp)))) - (Rs.fracPi2 : α); (self.c * lam, phi'1))

@[nospecialize] def Gen.projections.sterea.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "sterea" then (some #[]) else none

@[nospecialize] def Gen.projections.sterea.DEL_TOL {α : Type} [Num α] : α :=
  (1.0e-14 : α)

end ProjModel
