-- Written by formal/extract from src/projections/calcofi.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.calcofi.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.calcofi.PT_O_LAMBDA {α : Type} [Num α] : α :=
  (-2.1144663887911301 : α)

@[nospecialize] def Gen.projections.calcofi.PT_O_LINE {α : Type} [Num α] : α :=
  (80.0 : α)

@[nospecialize] def Gen.projections.calcofi.PT_O_PHI {α : Type} [Num α] : α :=
  (0.59602993955606354 : α)

@[nospecialize] def Gen.projections.calcofi.PT_O_STATION {α : Type} [Num α] : α :=
  (60.0 : α)

@[nospecialize] def Gen.projections.calcofi.RAD_TO_DEG {α : Type} [Num α] : α :=
  (57.295779513082321 : α)

@[nospecialize] def Gen.projections.calcofi.ROTATION {α : Type} [Num α] : α :=
  (0.52359877559829882 : α)

@[nospecialize] def Gen.projections.calcofi.mercator {α : Type} [Num α] (phi : α) (e : α) (sphere : Bool) : α :=
  if sphere = true then (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi)))) else (-(Num.ln ((Gen.projmath.tsfn (α := α)) phi (Num.sin phi) e)))

@[nospecialize] def Gen.projections.calcofi.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.projections.calcofi.LINE_TO_RAD {α : Type} [Num α] : α :=
  (0.0034906585039886592 : α)

@[nospecialize] def Gen.projections.calcofi.STATION_TO_RAD {α : Type} [Num α] : α :=
  (0.0011635528346628863 : α)

@[nospecialize] def Gen.projections.calcofi.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "calcofi" then (some #[]) else none

end ProjModel
