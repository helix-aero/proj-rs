-- Written by formal/extract from src/projections/col_urban.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.col_urban.Urban (α : Type) where
  phi0 : α
  h0 : α
  rho0 : α
  a_coeff : α
  b_coeff : α
  c_coeff : α
  d_coeff : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.col_urban.nu {α : Type} [Num α] (es : α) (sinphi : α) : α :=
  (1.0 : α) / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi)))

@[nospecialize] def Gen.projections.col_urban.rho {α : Type} [Num α] (es : α) (sinphi : α) : α :=
  ((1.0 : α) - es) / (Num.powf ((1.0 : α) - ((es * sinphi) * sinphi)) (1.5 : α))

@[nospecialize] def Gen.projections.col_urban.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "col_urban" then (some #["h_0"]) else none

end ProjModel
