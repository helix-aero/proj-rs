-- Written by formal/extract from src/projections/affine.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.affine.Coeffs (α : Type) where
  s11 : α
  s12 : α
  s13 : α
  s21 : α
  s22 : α
  s23 : α
  s31 : α
  s32 : α
  s33 : α
  tscale : α
deriving Inhabited

structure Gen.projections.affine.Offsets (α : Type) where
  x : α
  y : α
  z : α
  t : α
deriving Inhabited

@[nospecialize] def Gen.projections.affine.one_name {α : Type} [Num α] (lam : α) : α :=
  if lam < ((1.0e-12 : α) - (Num.pi : α)) then (lam + (Rs.tau : α)) else lam

@[nospecialize] def Gen.projections.affine.Coeffs.identity {α : Type} [Num α] : (Gen.projections.affine.Coeffs α) :=
  ({ s11 := (1.0 : α), s12 := (0.0 : α), s13 := (0.0 : α), s21 := (0.0 : α), s22 := (1.0 : α), s23 := (0.0 : α), s31 := (0.0 : α), s32 := (0.0 : α), s33 := (1.0 : α), tscale := (1.0 : α) } : (Gen.projections.affine.Coeffs α))

@[nospecialize] def Gen.projections.affine.inverse_coeffs {α : Type} [Num α] (forward : (Gen.projections.affine.Coeffs α)) : (Option (Gen.projections.affine.Coeffs α)) := Id.run do
  let a := forward.s11
  let b := forward.s12
  let c := forward.s13
  let d := forward.s21
  let e := forward.s22
  let f := forward.s23
  let g := forward.s31
  let h := forward.s32
  let i := forward.s33
  let big_a := (e * i) - (f * h)
  let big_b := -((d * i) - (f * g))
  let big_c := (d * h) - (e * g)
  let big_d := -((b * i) - (c * h))
  let big_e := (a * i) - (c * g)
  let big_f := -((a * h) - (b * g))
  let big_g := (b * f) - (c * e)
  let big_h := -((a * f) - (c * d))
  let big_i := (a * e) - (b * d)
  let det := ((a * big_a) + (b * big_b)) + (c * big_c)
  if ((Num.eq det (0.0 : α)) ∨ (¬ ((Num.isFinite det) = true))) ∨ (Num.eq forward.tscale (0.0 : α)) then
    return none
  return some ({ s11 := big_a / det, s12 := big_d / det, s13 := big_g / det, s21 := big_b / det, s22 := big_e / det, s23 := big_h / det, s31 := big_c / det, s32 := big_f / det, s33 := big_i / det, tscale := (1.0 : α) / forward.tscale } : (Gen.projections.affine.Coeffs α))

@[nospecialize] def Gen.projections.affine.ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α) / (3600.0 : α)

@[nospecialize] def Gen.projections.affine.AFFINE_KEYS {α : Type} [Num α] : (Array String) :=
  #["xoff", "yoff", "zoff", "toff", "s11", "s12",
    "s13", "s21", "s22", "s23", "s31", "s32",
    "s33", "tscale"]

@[nospecialize] def Gen.projections.affine.GEOG_KEYS {α : Type} [Num α] : (Array String) :=
  #["dlon", "dlat", "dh"]

@[nospecialize] def Gen.projections.affine.VERT_KEYS {α : Type} [Num α] : (Array String) :=
  #["dh", "slope_lat", "slope_lon"]

@[nospecialize] def Gen.projections.affine.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "affine" => some (Gen.projections.affine.AFFINE_KEYS (α := α) : (Array String)) | "geogoffset" => some (Gen.projections.affine.GEOG_KEYS (α := α) : (Array String)) | "vertoffset" => some (Gen.projections.affine.VERT_KEYS (α := α) : (Array String)) | _ => none

end ProjModel
