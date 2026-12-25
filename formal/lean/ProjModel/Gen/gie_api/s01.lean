-- Written by formal/extract from src/gie_api.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gie_api.check_factor_range {α : Type} [Num α] (lon : α) (lat : α) : (Except Gen.engine.TransformError Unit) := do
  if (((Num.abs lat) - (Rs.fracPi2 : α)) > (Gen.gie_api.FACTOR_EPS (α := α) : α)) ∨ ((Num.abs lon) > (10.0 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  return ()

@[nospecialize] def Gen.gie_api.factors_from_derivatives {α : Type} [Num α] (x_l : α) (y_p : α) (x_p : α) (y_l : α) (lat : α) (es : α) (one_es : α) : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) := do
  let cosphi := Num.cos lat
  let mut hs := Num.hypot x_p y_p
  let mut k := (Num.hypot x_l y_l) / cosphi
  let mut t'1 : α := default
  if Num.eq es (0.0 : α) then
    t'1 := (1.0 : α)
  else
    let mut t := Num.sin lat
    t := (1.0 : α) - ((es * t) * t)
    let n := Num.sqrt t
    hs := hs * ((t * n) / one_es)
    k := k * n
    t'1 := (t * t) / one_es
  let r := t'1
  let conv := -(Num.atan2 x_p y_p)
  let s := (((y_p * x_l) - (x_p * y_l)) * r) / cosphi
  let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) (s / (hs * k)))
  let thetap := t'2
  let mut t := (k * k) + (hs * hs)
  let a_axis := Num.sqrt (t + ((2.0 : α) * s))
  t := t - ((2.0 : α) * s)
  let t'3 := if t > (0.0 : α) then (Num.sqrt t) else (0.0 : α)
  let b := (0.5 : α) * (a_axis - t'3)
  let a_axis'4 := (0.5 : α) * (a_axis + t'3)
  let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) ((a_axis'4 - b) / (a_axis'4 + b)))
  let omega := (2.0 : α) * t'5
  return ({ meridional_scale := hs, parallel_scale := k, areal_scale := s, angular_distortion := omega, meridian_parallel_angle := thetap, meridian_convergence := conv, tissot_semimajor := a_axis'4, tissot_semiminor := b, dx_dlam := x_l, dx_dphi := x_p, dy_dlam := y_l, dy_dphi := y_p } : (Gen.gie_api.Factors α))

@[nospecialize] def Gen.gie_api.pj_deriv {α : Type} [Num α] (lam : α) (phi : α) (h : α) (forward : (α → α → (Except Gen.engine.TransformError (α × α)))) : (Except Gen.engine.TransformError (Array α)) := do
  let mut forward := forward
  let (lam'1, phi'2) := (lam + h, phi + h)
  if (Num.abs phi'2) > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let step := (2.0 : α) * h
  let t'3 ← forward lam'1 phi'2
  let (x, y) := t'3
  let (x_l, y_p, x_p, y_l) := (x, y, x, y)
  let mut x_l := x_l
  let mut y_p := y_p
  let mut x_p := x_p
  let mut y_l := y_l
  let phi'4 := phi'2 - step
  if (Num.abs phi'4) > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let t'5 ← forward lam'1 phi'4
  let (x'6, y'7) := t'5
  x_l := x_l + x'6
  y_p := y_p - y'7
  x_p := x_p - x'6
  y_l := y_l + y'7
  let lam'8 := lam'1 - step
  let t'9 ← forward lam'8 phi'4
  let (x'10, y'11) := t'9
  x_l := x_l - x'10
  y_p := y_p - y'11
  x_p := x_p - x'10
  y_l := y_l - y'11
  let phi'12 := phi'4 + step
  let t'13 ← forward lam'8 phi'12
  let (x'14, y'15) := t'13
  x_l := x_l - x'14
  y_p := y_p + y'15
  x_p := x_p + x'14
  y_l := y_l - y'15
  let divisor := (2.0 : α) * step
  return #[x_l / divisor, y_p / divisor, x_p / divisor, y_l / divisor]

@[nospecialize] def Gen.gie_api.unit_factors {α : Type} [Num α] (unit : (Gen.engine.UnitProjection α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) := do
  let t'1 ← (Gen.gie_api.check_factor_range (α := α)) lon lat
  let frame := unit.frame
  let lat'2 := if frame.geoc = true then ((Gen.engine.geocentric_to_geographic (α := α)) lat (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)) else lat
  let lat'3 := (Gen.gie_api.inside_pole (α := α)) lat'2 (Gen.gie_api.DEFAULT_STEP (α := α) : α)
  let mut lam := lon - unit.forward.lam0
  if ¬ (frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  let t'4 ← (Gen.gie_api.pj_deriv (α := α)) lam lat'3 (Gen.gie_api.DEFAULT_STEP (α := α) : α) (fun (l : α) (p : α) => unit.forward.unit_forward l p)
  let t'5 := t'4
  let x_l := Rs.idx t'5 0
  let y_p := Rs.idx t'5 1
  let x_p := Rs.idx t'5 2
  let y_l := Rs.idx t'5 3
  (Gen.gie_api.factors_from_derivatives (α := α)) x_l y_p x_p y_l lat'3 frame.factor_es frame.factor_one_es

inductive Gen.gie_api.BatchError where
  | Uniform (f0 : Gen.engine.TransformError)
  | Mixed
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gie_api.list_prime_meridians {α : Type} [Num α] : (Array (String × α)) :=
  (Gen.iso19111.projstring.PRIME_MERIDIANS (α := α) : (Array (String × α)))

@[nospecialize] def Gen.gie_api.xy_dist {α : Type} [Num α] (a : (Gen.engine.Coord α)) (b : (Gen.engine.Coord α)) : α :=
  Num.hypot (a.x - b.x) (a.y - b.y)

end ProjModel
