-- Written by formal/extract from src/projections/sphere_ops.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.sphere_ops.Authalic (α : Type) where
  | Sphere
  | Ellipsoid (qp : α) (n : α) (e : α) (es : α) (one_es : α)
deriving Inhabited

structure Gen.projections.sphere_ops.EqEarth (α : Type) where
  rqda : α
  authalic : (Gen.projections.sphere_ops.Authalic α)
deriving Inhabited

@[nospecialize] def Gen.projections.sphere_ops.A1 {α : Type} [Num α] : α :=
  (1.340264 : α)

@[nospecialize] def Gen.projections.sphere_ops.A2 {α : Type} [Num α] : α :=
  (-0.081106 : α)

@[nospecialize] def Gen.projections.sphere_ops.A3 {α : Type} [Num α] : α :=
  (0.000893 : α)

@[nospecialize] def Gen.projections.sphere_ops.A4 {α : Type} [Num α] : α :=
  (0.003796 : α)

@[nospecialize] def Gen.projections.sphere_ops.equal_earth_m {α : Type} [Num α] : α :=
  (Num.sqrt (3.0 : α)) / (2.0 : α)

@[nospecialize] def Gen.projections.sphere_ops.EPS {α : Type} [Num α] : α :=
  (1.0e-11 : α)

@[nospecialize] def Gen.projections.sphere_ops.MAX_ITER {α : Type} [Num α] : Int :=
  (12 : Int)

@[nospecialize] def Gen.projections.sphere_ops.MAX_Y {α : Type} [Num α] : α :=
  (1.3173627591574 : α)

structure Gen.projections.sphere_ops.Bertin1953 (α : Type) where
  cos_delta_phi : α
  sin_delta_phi : α
  cos_delta_gamma : α
  sin_delta_gamma : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere_ops.DELTA_LAMBDA {α : Type} [Num α] : α :=
  ((-16.5 : α) * (Num.pi : α)) / (180.0 : α)

@[nospecialize] def Gen.projections.sphere_ops.M_TWOPI {α : Type} [Num α] : α :=
  (6.28318530717958647693 : α)

@[nospecialize] def Gen.projections.sphere_ops.adjlon_proj {α : Type} [Num α] (longitude : α) : α := Id.run do
  let mut longitude := longitude
  if (Num.abs longitude) < ((Num.pi : α) + (1.0e-12 : α)) then
    return longitude
  longitude := longitude + (Num.pi : α)
  longitude := longitude - ((Gen.projections.sphere_ops.M_TWOPI (α := α) : α) * (Num.floor (longitude / (Gen.projections.sphere_ops.M_TWOPI (α := α) : α))))
  longitude := longitude - (Num.pi : α)
  return longitude

@[nospecialize] def Gen.projections.sphere_ops.DELTA_PHI {α : Type} [Num α] : α :=
  ((-42.0 : α) * (Num.pi : α)) / (180.0 : α)

@[nospecialize] def Gen.projections.sphere_ops.NO_KEYS {α : Type} [Num α] : (Array String) :=
  #[]

@[nospecialize] def Gen.projections.sphere_ops.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (name = "eqearth") ∨ (name = "bertin1953") then (some (Gen.projections.sphere_ops.NO_KEYS (α := α) : (Array String))) else none

end ProjModel
