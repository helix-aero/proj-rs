-- Written by formal/extract from src/projections/bipc.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.bipc.Bipc where
  noskew : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.bipc.AZ_AB {α : Type} [Num α] : α :=
  (0.81650043674686363166 : α)

@[nospecialize] def Gen.projections.bipc.AZ_BA {α : Type} [Num α] : α :=
  (1.82261843856185925133 : α)

@[nospecialize] def Gen.projections.bipc.C20 {α : Type} [Num α] : α :=
  (0.93969262078590838411 : α)

@[nospecialize] def Gen.projections.bipc.C45 {α : Type} [Num α] : α :=
  (0.70710678118654752469 : α)

@[nospecialize] def Gen.projections.bipc.C_AZC {α : Type} [Num α] : α :=
  (0.69691523038678375519 : α)

@[nospecialize] def Gen.projections.bipc.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.bipc.F {α : Type} [Num α] : α :=
  (1.89724742567461030582 : α)

@[nospecialize] def Gen.projections.bipc.LAM_B {α : Type} [Num α] : α :=
  (-0.34894976726250681539 : α)

@[nospecialize] def Gen.projections.bipc.N {α : Type} [Num α] : α :=
  (0.63055844881274687180 : α)

@[nospecialize] def Gen.projections.bipc.R104 {α : Type} [Num α] : α :=
  (1.81514242207410275904 : α)

@[nospecialize] def Gen.projections.bipc.R110 {α : Type} [Num α] : α :=
  (1.91986217719376253360 : α)

@[nospecialize] def Gen.projections.bipc.RHO_C {α : Type} [Num α] : α :=
  (1.20709121521568721927 : α)

@[nospecialize] def Gen.projections.bipc.S20 {α : Type} [Num α] : α :=
  (-0.34202014332566873287 : α)

@[nospecialize] def Gen.projections.bipc.S45 {α : Type} [Num α] : α :=
  (0.70710678118654752410 : α)

@[nospecialize] def Gen.projections.bipc.S_AZC {α : Type} [Num α] : α :=
  (0.71715351331143607555 : α)

@[nospecialize] def Gen.projections.bipc.T {α : Type} [Num α] : α :=
  (1.27246578267089012270 : α)

@[nospecialize] def Gen.projections.bipc.ONEEPS {α : Type} [Num α] : α :=
  (1.000000001 : α)

@[nospecialize] def Gen.projections.bipc.SAME_POINT {α : Type} [Num α] : α :=
  (1.0e-7 : α)

inductive Gen.projections.bipc.Cone where
  | A
  | B
deriving Inhabited, Repr, DecidableEq
def Gen.projections.bipc.Cone.toIdx : Gen.projections.bipc.Cone → Int
  | .A => 0
  | .B => 1

@[nospecialize] def Gen.projections.bipc.Cone.other {α : Type} [Num α] (self : Gen.projections.bipc.Cone) : Gen.projections.bipc.Cone :=
  match self with | Gen.projections.bipc.Cone.A => Gen.projections.bipc.Cone.B | Gen.projections.bipc.Cone.B => Gen.projections.bipc.Cone.A

@[nospecialize] def Gen.projections.bipc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "bipc" then (some #["ns"]) else none

end ProjModel
