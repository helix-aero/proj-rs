-- Written by formal/extract from src/projections/aeqd.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.aeqd.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.aeqd.Mode.toIdx : Gen.projections.aeqd.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

@[nospecialize] def Gen.projections.aeqd.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.aeqd.TOL {α : Type} [Num α] : α :=
  (1.0e-14 : α)

@[nospecialize] def Gen.projections.aeqd.KEYS {α : Type} [Num α] : (Array String) :=
  #["guam"]

@[nospecialize] def Gen.projections.aeqd.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "aeqd" then (some (Gen.projections.aeqd.KEYS (α := α) : (Array String))) else none

end ProjModel
