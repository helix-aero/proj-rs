-- Written by formal/extract from src/projections/healpix.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.healpix.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.healpix.Healpix.forward {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi'1 := Gen.projections.healpix.Healpix.auth_forward (α := α) self phi; let (x, y) := (Gen.projections.healpix.healpix_sphere (α := α)) lam phi'1; let (x'2, y'3) := if self.rhealpix = true then ((Gen.projections.healpix.combine_caps (α := α)) x y self.north_square self.south_square false) else ((Gen.projections.healpix.rotate (α := α)) x y (-self.rot)); .ok (x'2 * self.radius, y'3 * self.radius))

@[nospecialize] def Gen.projections.healpix.Healpix.inverse {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (x'1, y'2) := (x / self.radius, y / self.radius)
  let mut t'3 : (α × α) := default
  if self.rhealpix = true then
    if ¬ (((Gen.projections.healpix.in_image (α := α)) x'1 y'2 true self.north_square self.south_square) = true) then
      throw Gen.engine.TransformError.OutsideDomain
    t'3 := (Gen.projections.healpix.combine_caps (α := α)) x'1 y'2 self.north_square self.south_square true
  else
    let (x'4, y'5) := (Gen.projections.healpix.rotate (α := α)) x'1 y'2 self.rot
    if ¬ (((Gen.projections.healpix.in_image (α := α)) x'4 y'5 false (0 : Int) (0 : Int)) = true) then
      throw Gen.engine.TransformError.OutsideDomain
    t'3 := (x'4, y'5)
  let (x'6, y'7) := t'3
  let (lam, phi) := (Gen.projections.healpix.healpix_inverse_sphere (α := α)) x'6 y'7
  return (lam, Gen.projections.healpix.Healpix.auth_inverse (α := α) self phi)

@[nospecialize] def Gen.projections.healpix.Healpix.toKernel {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.healpix.Healpix.forward (α := α) self, inverse := Gen.projections.healpix.Healpix.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.healpix.square {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError Int) := do
  let t'1 ← Gen.engine.Params.integer (α := α) params key
  let value := t'1.getD (0 : Int)
  if (decide ((0 : Int) ≤ value) && decide (value ≤ (3 : Int))) = true then
    return value
  else
    throw (Gen.engine.CreateError.IllegalValue key)

end ProjModel
