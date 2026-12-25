-- Written by formal/extract from src/projections/omerc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.omerc.s00
import ProjModel.Gen.projections.omerc.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.omerc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "omerc" then
    return none
  let t'1 ← Gen.engine.Params.switch (α := α) params "no_rot"
  let no_rot := t'1
  let has_alpha := Gen.engine.Params.flag (α := α) params "alpha"
  let has_gamma := Gen.engine.Params.flag (α := α) params "gamma"
  let t'2 ← Gen.engine.Params.radians (α := α) params "alpha"
  let alpha_c := t'2.getD (0.0 : α)
  let t'3 ← Gen.engine.Params.radians (α := α) params "gamma"
  let mut gamma := t'3.getD (0.0 : α)
  let mut t'4 : (α × α × α × α × α × Bool) := default
  if (has_alpha = true) ∨ (has_gamma = true) then
    let no_off := (Gen.engine.Params.flag (α := α) params "no_off") || (Gen.engine.Params.flag (α := α) params "no_uoff")
    let t'5 ← Gen.engine.Params.radians (α := α) params "lonc"
    t'4 := ((0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α), t'5.getD (0.0 : α), no_off)
  else
    let t'6 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi1 := t'6.getD (0.0 : α)
    let t'7 ← Gen.engine.Params.radians (α := α) params "lat_2"
    let phi2 := t'7.getD (0.0 : α)
    if (Num.abs phi1) > ((Rs.fracPi2 : α) - (Gen.projections.omerc.TOL (α := α) : α)) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be < 90°")
    if (Num.abs phi2) > ((Rs.fracPi2 : α) - (Gen.projections.omerc.TOL (α := α) : α)) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_2: |lat_2| should be < 90°")
    if (Num.abs (phi1 - phi2)) ≤ (Gen.projections.omerc.TOL (α := α) : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1/lat_2: lat_1 should be different from lat_2")
    if (Num.abs phi1) ≤ (Gen.projections.omerc.TOL (α := α) : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: lat_1 should be different from 0")
    if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) ≤ (Gen.projections.omerc.TOL (α := α) : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_0: |lat_0| should be < 90°")
    let t'8 ← Gen.engine.Params.radians (α := α) params "lon_1"
    let t'9 ← Gen.engine.Params.radians (α := α) params "lon_2"
    t'4 := (t'8.getD (0.0 : α), t'9.getD (0.0 : α), phi1, phi2, (0.0 : α), false)
  let (lam1, lam2, phi1, phi2, lamc, no_off) := t'4
  let mut lam2 := lam2
  let com := Num.sqrt (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
  let ecc := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth
  let mut t'10 : (α × α × α × α × α) := default
  if (Num.abs frame.phi0) > (Gen.projections.omerc.EPS (α := α) : α) then
    let sinph0 := Num.sin frame.phi0
    let cosph0 := Num.cos frame.phi0
    let con := (1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sinph0) * sinph0)
    let mut b_coef := cosph0 * cosph0
    b_coef := Num.sqrt ((1.0 : α) + ((((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * b_coef) * b_coef) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)))
    let a_coef := ((b_coef * frame.k0) * com) / con
    let d := (b_coef * com) / (cosph0 * (Num.sqrt con))
    let mut f_term := (d * d) - (1.0 : α)
    if f_term ≤ (0.0 : α) then
      f_term := (0.0 : α)
    else
      f_term := Num.sqrt f_term
      if frame.phi0 < (0.0 : α) then
        f_term := -f_term
    f_term := f_term + d
    let e_coef := f_term * (Num.powf ((Gen.projmath.tsfn (α := α)) frame.phi0 sinph0 ecc) b_coef)
    t'10 := (b_coef, a_coef, d, f_term, e_coef)
  else
    t'10 := ((1.0 : α) / com, frame.k0, (1.0 : α), (1.0 : α), (1.0 : α))
  let (b_coef, a_coef, d, f_term, e_coef) := t'10
  let mut f_term := f_term
  let mut t'11 : (α × α × α) := default
  if (has_alpha = true) ∨ (has_gamma = true) then
    let mut t'12 : α := default
    if has_alpha = true then
      let t'13 ← (Gen.projections.omerc.asin_arg (α := α)) ((Num.sin alpha_c) / d) "alpha"
      t'12 := t'13
    else
      t'12 := gamma
    let gamma0 := t'12
    let mut t'14 : α := default
    if has_alpha = true then
      t'14 := alpha_c
    else
      let t'15 ← Except.mapError (fun (() : Unit) => (Gen.engine.CreateError.illegal (α := α)) ("Invalid value for gamma: given lat_0 value, |gamma| should be <= " ++ (Num.fixed 6 (Rs.toDegrees (Num.asin ((1.0 : α) / d)))) ++ "°")) ((Gen.projmath.aasin (α := α)) (d * (Num.sin gamma0)))
      t'14 := t'15
    let alpha_for_offset := t'14
    if (has_alpha = true) ∧ (¬ (has_gamma = true)) then
      gamma := alpha_c
    if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) ≤ (Gen.projections.omerc.TOL (α := α) : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_0: |lat_0| should be < 90°")
    let t'16 ← (Gen.projections.omerc.asin_arg (α := α)) (((0.5 : α) * (f_term - ((1.0 : α) / f_term))) * (Num.tan gamma0)) "lonc"
    let lam0 := lamc - (t'16 / b_coef)
    t'11 := (gamma0, alpha_for_offset, lam0)
  else
    let h := Num.powf ((Gen.projmath.tsfn (α := α)) phi1 (Num.sin phi1) ecc) b_coef
    let l := Num.powf ((Gen.projmath.tsfn (α := α)) phi2 (Num.sin phi2) ecc) b_coef
    f_term := e_coef / h
    let p := (l - h) / (l + h)
    if Num.eq p (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")
    let mut j := e_coef * e_coef
    j := (j - (l * h)) / (j + (l * h))
    let span := lam1 - lam2
    if span < (-(Num.pi : α)) then
      lam2 := lam2 - ((2.0 : α) * (Num.pi : α))
    else
      if span > (Num.pi : α) then
        lam2 := lam2 + ((2.0 : α) * (Num.pi : α))
    let lam0 := (Gen.angle.adjlon (α := α)) (((0.5 : α) * (lam1 + lam2)) - ((Num.atan ((j * (Num.tan (((0.5 : α) * b_coef) * (lam1 - lam2)))) / p)) / b_coef))
    let denom := f_term - ((1.0 : α) / f_term)
    if Num.eq denom (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")
    let gamma0 := Num.atan (((2.0 : α) * (Num.sin (b_coef * ((Gen.angle.adjlon (α := α)) (lam1 - lam0))))) / denom)
    let t'17 ← (Gen.projections.omerc.asin_arg (α := α)) (d * (Num.sin gamma0)) "lat_1"
    let gamma_rot := t'17
    gamma := gamma_rot
    t'11 := (gamma0, gamma_rot, lam0)
  let (gamma0, alpha_c'18, lam0) := t'11
  let r_b := (1.0 : α) / b_coef
  let ar_b := a_coef * r_b
  let mut t'19 : α := default
  if no_off = true then
    t'19 := (0.0 : α)
  else
    let mut u_0 := Num.abs (ar_b * (Num.atan ((Num.sqrt ((d * d) - (1.0 : α))) / (Num.cos alpha_c'18))))
    if frame.phi0 < (0.0 : α) then
      u_0 := -u_0
    t'19 := u_0
  let u_0 := t'19
  let half := (0.5 : α) * gamma0
  let placed := ({ frame with lam0 := lam0 } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.omerc.Omerc.toKernel (α := α) ({ a := a_coef, b := b_coef, e_coef := e_coef, ar_b := ar_b, br_a := (1.0 : α) / ar_b, r_b := r_b, singam := Num.sin gamma0, cosgam := Num.cos gamma0, sinrot := Num.sin gamma, cosrot := Num.cos gamma, v_pole_n := ar_b * (Num.ln (Num.tan ((Rs.fracPi4 : α) - half))), v_pole_s := ar_b * (Num.ln (Num.tan ((Rs.fracPi4 : α) + half))), u_0 := u_0, no_rot := no_rot, ecc := ecc } : (Gen.projections.omerc.Omerc α))))

end ProjModel
