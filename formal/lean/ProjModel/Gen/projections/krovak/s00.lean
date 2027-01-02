-- Written by formal/extract from src/projections/krovak.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.krovak.BESSEL_A {α : Type} [Num α] : α :=
  (6377397.155 : α)

@[nospecialize] def Gen.projections.krovak.BESSEL_ES {α : Type} [Num α] : α :=
  (0.006674372230614 : α)

@[nospecialize] def Gen.projections.krovak.DEFAULT_LAM0 {α : Type} [Num α] : α :=
  (0.7417649320975901 : α) - (0.308341501185665 : α)

@[nospecialize] def Gen.projections.krovak.DEFAULT_PHI0 {α : Type} [Num α] : α :=
  (0.863937979737193 : α)

structure Gen.projections.krovak.Krovak (α : Type) where
  alpha : α
  k : α
  n : α
  rho0 : α
  easting_northing : Bool
  modified : Bool
  e : α
  x0 : α
  y0 : α
  sin_ad : α
  cos_ad : α
  sin_s0 : α
  tan_s0 : α
  rho_num : α
  inv_alpha : α
  inv_n : α
  k_pow : α
  cgb : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.krovak.X0 {α : Type} [Num α] : α :=
  (1089000.0 : α)

@[nospecialize] def Gen.projections.krovak.Y0 {α : Type} [Num α] : α :=
  (654000.0 : α)

@[nospecialize] def Gen.projections.krovak.asin_side {α : Type} [Num α] (sine : α) (cosine : α) : α :=
  (let angle := Num.asin (Rs.clampF sine (-1.0 : α) (1.0 : α)); if cosine < (0.0 : α) then ((Num.copysign (Num.pi : α) angle) - angle) else angle)

@[nospecialize] def Gen.projections.krovak.C1 {α : Type} [Num α] : α :=
  (2.946529277e-02 : α)

@[nospecialize] def Gen.projections.krovak.C10 {α : Type} [Num α] : α :=
  (-3.689471323e-24 : α)

@[nospecialize] def Gen.projections.krovak.C2 {α : Type} [Num α] : α :=
  (2.515965696e-02 : α)

@[nospecialize] def Gen.projections.krovak.C3 {α : Type} [Num α] : α :=
  (1.193845912e-07 : α)

@[nospecialize] def Gen.projections.krovak.C4 {α : Type} [Num α] : α :=
  (-4.668270147e-07 : α)

@[nospecialize] def Gen.projections.krovak.C5 {α : Type} [Num α] : α :=
  (9.233980362e-12 : α)

@[nospecialize] def Gen.projections.krovak.C6 {α : Type} [Num α] : α :=
  (1.523735715e-12 : α)

@[nospecialize] def Gen.projections.krovak.C7 {α : Type} [Num α] : α :=
  (1.696780024e-18 : α)

@[nospecialize] def Gen.projections.krovak.C8 {α : Type} [Num α] : α :=
  (4.408314235e-18 : α)

@[nospecialize] def Gen.projections.krovak.C9 {α : Type} [Num α] : α :=
  (-8.331083518e-24 : α)

@[nospecialize] def Gen.projections.krovak.correction {α : Type} [Num α] (xr : α) (yr : α) : (α × α) :=
  (let xr2 := xr * xr; let yr2 := yr * yr; let xr4 := xr2 * xr2; let yr4 := yr2 * yr2; let dx := ((((((((Gen.projections.krovak.C1 (α := α) : α) + ((Gen.projections.krovak.C3 (α := α) : α) * xr)) - ((Gen.projections.krovak.C4 (α := α) : α) * yr)) - ((((2.0 : α) * (Gen.projections.krovak.C6 (α := α) : α)) * xr) * yr)) + ((Gen.projections.krovak.C5 (α := α) : α) * (xr2 - yr2))) + (((Gen.projections.krovak.C7 (α := α) : α) * xr) * (xr2 - ((3.0 : α) * yr2)))) - (((Gen.projections.krovak.C8 (α := α) : α) * yr) * (((3.0 : α) * xr2) - yr2))) + (((((4.0 : α) * (Gen.projections.krovak.C9 (α := α) : α)) * xr) * yr) * (xr2 - yr2))) + ((Gen.projections.krovak.C10 (α := α) : α) * ((xr4 + yr4) - (((6.0 : α) * xr2) * yr2))); let dy := ((((((((Gen.projections.krovak.C2 (α := α) : α) + ((Gen.projections.krovak.C3 (α := α) : α) * yr)) + ((Gen.projections.krovak.C4 (α := α) : α) * xr)) + ((((2.0 : α) * (Gen.projections.krovak.C5 (α := α) : α)) * xr) * yr)) + ((Gen.projections.krovak.C6 (α := α) : α) * (xr2 - yr2))) + (((Gen.projections.krovak.C8 (α := α) : α) * xr) * (xr2 - ((3.0 : α) * yr2)))) + (((Gen.projections.krovak.C7 (α := α) : α) * yr) * (((3.0 : α) * xr2) - yr2))) - (((((4.0 : α) * (Gen.projections.krovak.C10 (α := α) : α)) * xr) * yr) * (xr2 - yr2))) + ((Gen.projections.krovak.C9 (α := α) : α) * ((xr4 + yr4) - (((6.0 : α) * xr2) * yr2))); (dx, dy))

@[nospecialize] def Gen.projections.krovak.S0 {α : Type} [Num α] : α :=
  (1.37008346281555 : α)

@[nospecialize] def Gen.projections.krovak.UQ {α : Type} [Num α] : α :=
  (1.04216856380474 : α)

@[nospecialize] def Gen.projections.krovak.KEYS {α : Type} [Num α] : (Array String) :=
  #["czech", "alpha"]

@[nospecialize] def Gen.projections.krovak.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "krovak" | "mod_krovak" => some (Gen.projections.krovak.KEYS (α := α) : (Array String)) | _ => none

end ProjModel
