-- Written by formal/extract from src/helmert.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.error

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.helmert.HelmertConvention where
  | PositionVector
  | CoordinateFrame
deriving Inhabited, Repr, DecidableEq
def Gen.helmert.HelmertConvention.toIdx : Gen.helmert.HelmertConvention → Int
  | .PositionVector => 0
  | .CoordinateFrame => 1

structure Gen.helmert.Helmert (α : Type) where
  tx : α
  ty : α
  tz : α
  rx : α
  ry : α
  rz : α
  scale : α
deriving Inhabited

structure Gen.helmert.HelmertParams (α : Type) where
  translation_x : α
  translation_y : α
  translation_z : α
  rotation_x_arcsec : α
  rotation_y_arcsec : α
  rotation_z_arcsec : α
  scale_ppm : α
  convention : Gen.helmert.HelmertConvention
deriving Inhabited

@[nospecialize] def Gen.helmert.Helmert.try_new {α : Type} [Num α] (params : (Gen.helmert.HelmertParams α)) : (Except Gen.error.ProjectionError (Gen.helmert.Helmert α)) := do
  let numbers := #[params.translation_x, params.translation_y, params.translation_z, params.rotation_x_arcsec, params.rotation_y_arcsec, params.rotation_z_arcsec, params.scale_ppm]
  if ¬ ((numbers.all (fun (value : α) => Num.isFinite value)) = true) then
    throw Gen.error.ProjectionError.NonFinite
  let sign := match params.convention with | Gen.helmert.HelmertConvention.PositionVector => (1.0 : α) | Gen.helmert.HelmertConvention.CoordinateFrame => (-1.0 : α)
  let arcsec := (Num.pi : α) / ((180.0 : α) * (3600.0 : α))
  return ({ tx := params.translation_x, ty := params.translation_y, tz := params.translation_z, rx := (sign * params.rotation_x_arcsec) * arcsec, ry := (sign * params.rotation_y_arcsec) * arcsec, rz := (sign * params.rotation_z_arcsec) * arcsec, scale := (1.0 : α) + (params.scale_ppm * (1.0e-6 : α)) } : (Gen.helmert.Helmert α))

@[nospecialize] def Gen.helmert.Helmert.apply {α : Type} [Num α] (self : (Gen.helmert.Helmert α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let rotated_x := (x - (self.rz * y)) + (self.ry * z); let rotated_y := ((self.rz * x) + y) - (self.rx * z); let rotated_z := (((-self.ry) * x) + (self.rx * y)) + z; ((self.scale * rotated_x) + self.tx, (self.scale * rotated_y) + self.ty, (self.scale * rotated_z) + self.tz))

@[nospecialize] def Gen.helmert.Helmert.apply_inverse {α : Type} [Num α] (self : (Gen.helmert.Helmert α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let x'1 := (x - self.tx) / self.scale; let y'2 := (y - self.ty) / self.scale; let z'3 := (z - self.tz) / self.scale; ((x'1 + (self.rz * y'2)) - (self.ry * z'3), (((-self.rz) * x'1) + y'2) + (self.rx * z'3), ((self.ry * x'1) - (self.rx * y'2)) + z'3))

@[nospecialize] def Gen.helmert.Helmert.beq {α : Type} [Num α] (a b : (Gen.helmert.Helmert α)) : Bool :=
  (decide (Num.eq a.tx b.tx)) && (decide (Num.eq a.ty b.ty)) && (decide (Num.eq a.tz b.tz)) && (decide (Num.eq a.rx b.rx)) && (decide (Num.eq a.ry b.ry)) && (decide (Num.eq a.rz b.rz)) && (decide (Num.eq a.scale b.scale))

@[nospecialize] def Gen.helmert.HelmertParams.beq {α : Type} [Num α] (a b : (Gen.helmert.HelmertParams α)) : Bool :=
  (decide (Num.eq a.translation_x b.translation_x)) && (decide (Num.eq a.translation_y b.translation_y)) && (decide (Num.eq a.translation_z b.translation_z)) && (decide (Num.eq a.rotation_x_arcsec b.rotation_x_arcsec)) && (decide (Num.eq a.rotation_y_arcsec b.rotation_y_arcsec)) && (decide (Num.eq a.rotation_z_arcsec b.rotation_z_arcsec)) && (decide (Num.eq a.scale_ppm b.scale_ppm)) && (decide (a.convention = b.convention))

end ProjModel
