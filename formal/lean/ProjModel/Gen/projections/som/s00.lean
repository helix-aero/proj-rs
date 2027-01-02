-- Written by formal/extract from src/projections/som.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.som.DEG {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

structure Gen.projections.som.Series (α : Type) where
  a2 : α
  a4 : α
  b : α
  c1 : α
  c3 : α
deriving Inhabited

structure Gen.projections.som.Som (α : Type) where
  a2 : α
  a4 : α
  b : α
  c1 : α
  c3 : α
  q : α
  t : α
  u : α
  w : α
  p22 : α
  sa : α
  ca : α
  xj : α
  rlm : α
  rlm2 : α
  one_es : α
  es : α
  rone_es : α
deriving Inhabited

@[nospecialize] def Gen.projections.som.TWOPI {α : Type} [Num α] : α :=
  (6.28318530717958647693 : α)

@[nospecialize] def Gen.projections.som.seraz0 {α : Type} [Num α] (series : (Gen.projections.som.Series α)) (lam_deg : α) (mult : α) (p22 : α) (sa : α) (ca : α) (t : α) (w : α) (q : α) (xj : α) : (Gen.projections.som.Series α) := Id.run do
  let mut series := series
  let lam := lam_deg * (Gen.projections.som.DEG (α := α) : α)
  let sd := Num.sin lam
  let sdsq := sd * sd
  let s := ((p22 * sa) * (Num.cos lam)) * (Num.sqrt (((1.0 : α) + (t * sdsq)) / (((1.0 : α) + (w * sdsq)) * ((1.0 : α) + (q * sdsq)))))
  let d_1 := (1.0 : α) + (q * sdsq)
  let h := (Num.sqrt (((1.0 : α) + (q * sdsq)) / ((1.0 : α) + (w * sdsq)))) * ((((1.0 : α) + (w * sdsq)) / (d_1 * d_1)) - (p22 * ca))
  let sq := Num.sqrt ((xj * xj) + (s * s))
  let mut fc := (mult * ((h * xj) - (s * s))) / sq
  series := ({ series with b := series.b + fc } : (Gen.projections.som.Series α))
  series := ({ series with a2 := series.a2 + (fc * (Num.cos (lam + lam))) } : (Gen.projections.som.Series α))
  series := ({ series with a4 := series.a4 + (fc * (Num.cos (lam * (4.0 : α)))) } : (Gen.projections.som.Series α))
  fc := ((mult * s) * (h + xj)) / sq
  series := ({ series with c1 := series.c1 + (fc * (Num.cos lam)) } : (Gen.projections.som.Series α))
  series := ({ series with c3 := series.c3 + (fc * (Num.cos (lam * (3.0 : α)))) } : (Gen.projections.som.Series α))
  return series

@[nospecialize] def Gen.projections.som.PI_HALFPI {α : Type} [Num α] : α :=
  (4.71238898038468985769 : α)

@[nospecialize] def Gen.projections.som.TOL {α : Type} [Num α] : α :=
  (1.0e-7 : α)

@[nospecialize] def Gen.projections.som.TWOPI_HALFPI {α : Type} [Num α] : α :=
  (7.85398163397448309616 : α)

@[nospecialize] def Gen.projections.som.SAME_POINT {α : Type} [Num α] : α :=
  (1.0e-5 : α)

@[nospecialize] def Gen.projections.som.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "som" =>
    t'1 := #["inc_angle", "ps_rev", "asc_lon"]
  | "misrsom" =>
    t'1 := #["path"]
  | "lsat" =>
    t'1 := #["lsat", "path"]
  | _ =>
    return none
  return some t'1

end ProjModel
