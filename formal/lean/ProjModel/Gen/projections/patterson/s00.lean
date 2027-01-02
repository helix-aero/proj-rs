-- Written by formal/extract from src/projections/patterson.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.patterson.Patterson where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.patterson.K1 {α : Type} [Num α] : α :=
  (1.0148 : α)

@[nospecialize] def Gen.projections.patterson.K2 {α : Type} [Num α] : α :=
  (0.23185 : α)

@[nospecialize] def Gen.projections.patterson.K3 {α : Type} [Num α] : α :=
  (-0.14499 : α)

@[nospecialize] def Gen.projections.patterson.K4 {α : Type} [Num α] : α :=
  (0.02406 : α)

@[nospecialize] def Gen.projections.patterson.C1 {α : Type} [Num α] : α :=
  (Gen.projections.patterson.K1 (α := α) : α)

@[nospecialize] def Gen.projections.patterson.C2 {α : Type} [Num α] : α :=
  (5.0 : α) * (Gen.projections.patterson.K2 (α := α) : α)

@[nospecialize] def Gen.projections.patterson.C3 {α : Type} [Num α] : α :=
  (7.0 : α) * (Gen.projections.patterson.K3 (α := α) : α)

@[nospecialize] def Gen.projections.patterson.C4 {α : Type} [Num α] : α :=
  (9.0 : α) * (Gen.projections.patterson.K4 (α := α) : α)

@[nospecialize] def Gen.projections.patterson.EPS11 {α : Type} [Num α] : α :=
  (1.0e-11 : α)

@[nospecialize] def Gen.projections.patterson.MAX_Y {α : Type} [Num α] : α :=
  (1.790857183 : α)

@[nospecialize] def Gen.projections.patterson.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "patterson" then (some #[]) else none

end ProjModel
