-- Written by formal/extract from src/projections/airy.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.airy.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.airy.Mode.toIdx : Gen.projections.airy.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.airy.Airy (α : Type) where
  mode : Gen.projections.airy.Mode
  sinph0 : α
  cosph0 : α
  p_halfpi : α
  cb : α
  no_cut : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.airy.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.airy.KEYS {α : Type} [Num α] : (Array String) :=
  #["no_cut", "lat_b"]

@[nospecialize] def Gen.projections.airy.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "airy" then (some (Gen.projections.airy.KEYS (α := α) : (Array String))) else none

end ProjModel
