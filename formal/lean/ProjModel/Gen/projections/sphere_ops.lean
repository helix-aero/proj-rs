-- Written by formal/extract from src/projections/sphere_ops.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.sphere_ops.NO_KEYS {α : Type} [Num α] : (Array String) :=
  #[]

def Gen.projections.sphere_ops.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (name = "eqearth") ∨ (name = "bertin1953") then (some (Gen.projections.sphere_ops.NO_KEYS (α := α) : (Array String))) else none

def Gen.projections.sphere_ops.A1 {α : Type} [Num α] : α :=
  (1.340264 : α)

def Gen.projections.sphere_ops.A2 {α : Type} [Num α] : α :=
  (-0.081106 : α)

def Gen.projections.sphere_ops.A3 {α : Type} [Num α] : α :=
  (0.000893 : α)

def Gen.projections.sphere_ops.A4 {α : Type} [Num α] : α :=
  (0.003796 : α)

inductive Gen.projections.sphere_ops.Authalic (α : Type) where
  | Sphere
  | Ellipsoid (qp : α) (n : α) (e : α) (es : α) (one_es : α)
deriving Inhabited

structure Gen.projections.sphere_ops.Bertin1953 (α : Type) where
  cos_delta_phi : α
  sin_delta_phi : α
  cos_delta_gamma : α
  sin_delta_gamma : α
deriving Inhabited

def Gen.projections.sphere_ops.DELTA_LAMBDA {α : Type} [Num α] : α :=
  ((-16.5 : α) * (Num.pi : α)) / (180.0 : α)

def Gen.projections.sphere_ops.M_TWOPI {α : Type} [Num α] : α :=
  (6.28318530717958647693 : α)

def Gen.projections.sphere_ops.adjlon_proj {α : Type} [Num α] (longitude : α) : α := Id.run do
  let mut longitude := longitude
  if (Num.abs longitude) < ((Num.pi : α) + (1.0e-12 : α)) then
    return longitude
  longitude := longitude + (Num.pi : α)
  longitude := longitude - ((Gen.projections.sphere_ops.M_TWOPI (α := α) : α) * (Num.floor (longitude / (Gen.projections.sphere_ops.M_TWOPI (α := α) : α))))
  longitude := longitude - (Num.pi : α)
  return longitude

def Gen.projections.sphere_ops.Bertin1953.forward {α : Type} [Num α] (self : (Gen.projections.sphere_ops.Bertin1953 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let fu := (1.4 : α)
  let k := (12.0 : α)
  let w := (1.68 : α)
  let mut lam'1 := lam + (Gen.projections.sphere_ops.DELTA_LAMBDA (α := α) : α)
  let mut cosphi := Num.cos phi
  let x := (Num.cos lam'1) * cosphi
  let y := (Num.sin lam'1) * cosphi
  let z := Num.sin phi
  let mut z0 := (z * self.cos_delta_phi) + (x * self.sin_delta_phi)
  lam'1 := Num.atan2 ((y * self.cos_delta_gamma) - (z0 * self.sin_delta_gamma)) ((x * self.cos_delta_phi) - (z * self.sin_delta_phi))
  z0 := (z0 * self.cos_delta_gamma) + (y * self.sin_delta_gamma)
  let mut phi'2 := Num.asin z0
  lam'1 := (Gen.projections.sphere_ops.adjlon_proj (α := α)) lam'1
  if (lam'1 + phi'2) < (-fu) then
    let d := (((lam'1 - phi'2) + (1.6 : α)) * ((lam'1 + phi'2) + fu)) / (8.0 : α)
    lam'1 := lam'1 + d
    phi'2 := phi'2 - (((0.8 : α) * d) * (Num.sin (phi'2 + ((Num.pi : α) / (2.0 : α)))))
  cosphi := Num.cos phi'2
  let mut d := Num.sqrt ((2.0 : α) / ((1.0 : α) + (cosphi * (Num.cos (lam'1 / (2.0 : α))))))
  let mut xy_x := ((w * d) * cosphi) * (Num.sin (lam'1 / (2.0 : α)))
  let mut xy_y := d * (Num.sin phi'2)
  d := ((1.0 : α) - (Num.cos (lam'1 * phi'2))) / k
  if xy_y < (0.0 : α) then
    xy_x := xy_x * ((1.0 : α) + d)
  if xy_y > (0.0 : α) then
    xy_y := xy_y * ((1.0 : α) + (((d / (1.5 : α)) * xy_x) * xy_x))
  return (xy_x, xy_y)

def Gen.projections.sphere_ops.Bertin1953.inverse {α : Type} [Num α] (self : (Gen.projections.sphere_ops.Bertin1953 α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

def Gen.projections.sphere_ops.DELTA_PHI {α : Type} [Num α] : α :=
  ((-42.0 : α) * (Num.pi : α)) / (180.0 : α)

def Gen.projections.sphere_ops.EPS {α : Type} [Num α] : α :=
  (1.0e-11 : α)

structure Gen.projections.sphere_ops.EqEarth (α : Type) where
  rqda : α
  authalic : (Gen.projections.sphere_ops.Authalic α)
deriving Inhabited

def Gen.projections.sphere_ops.equal_earth_m {α : Type} [Num α] : α :=
  (Num.sqrt (3.0 : α)) / (2.0 : α)

def Gen.projections.sphere_ops.EqEarth.forward {α : Type} [Num α] (self : (Gen.projections.sphere_ops.EqEarth α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut sbeta := Num.sin phi
  match self.authalic with
  | Gen.projections.sphere_ops.Authalic.Ellipsoid qp _ e _ one_es =>
    sbeta := ((Gen.projmath.authalic_q (α := α)) sbeta e one_es) / qp
    if (Num.abs sbeta) > (1.0 : α) then
      sbeta := if sbeta > (0.0 : α) then (1.0 : α) else (-1.0 : α)
  | _ =>
    pure ()
  let m := Gen.projections.sphere_ops.equal_earth_m (α := α)
  let psi := Num.asin (m * sbeta)
  let psi2 := psi * psi
  let psi6 := (psi2 * psi2) * psi2
  let x := (lam * (Num.cos psi)) / (m * (((Gen.projections.sphere_ops.A1 (α := α) : α) + (((3.0 : α) * (Gen.projections.sphere_ops.A2 (α := α) : α)) * psi2)) + (psi6 * (((7.0 : α) * (Gen.projections.sphere_ops.A3 (α := α) : α)) + (((9.0 : α) * (Gen.projections.sphere_ops.A4 (α := α) : α)) * psi2)))))
  let y := psi * (((Gen.projections.sphere_ops.A1 (α := α) : α) + ((Gen.projections.sphere_ops.A2 (α := α) : α) * psi2)) + (psi6 * ((Gen.projections.sphere_ops.A3 (α := α) : α) + ((Gen.projections.sphere_ops.A4 (α := α) : α) * psi2))))
  return (x * self.rqda, y * self.rqda)

def Gen.projections.sphere_ops.MAX_ITER {α : Type} [Num α] : Int :=
  (12 : Int)

def Gen.projections.sphere_ops.MAX_Y {α : Type} [Num α] : α :=
  (1.3173627591574 : α)

def Gen.projections.sphere_ops.EqEarth.inverse {α : Type} [Num α] (self : (Gen.projections.sphere_ops.EqEarth α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  x := x / self.rqda
  y := y / self.rqda
  let mut t'1 : Bool := default
  if y > (Gen.projections.sphere_ops.MAX_Y (α := α) : α) then
    y := (Gen.projections.sphere_ops.MAX_Y (α := α) : α)
    t'1 := true
  else
    if y < (-(Gen.projections.sphere_ops.MAX_Y (α := α) : α)) then
      y := -(Gen.projections.sphere_ops.MAX_Y (α := α) : α)
      t'1 := true
    else
      t'1 := false
  let pole := t'1
  let mut yc := y
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (Gen.projections.sphere_ops.MAX_ITER (α := α) : Int) do
    let y2 := yc * yc
    let y6 := (y2 * y2) * y2
    let f := (yc * (((Gen.projections.sphere_ops.A1 (α := α) : α) + ((Gen.projections.sphere_ops.A2 (α := α) : α) * y2)) + (y6 * ((Gen.projections.sphere_ops.A3 (α := α) : α) + ((Gen.projections.sphere_ops.A4 (α := α) : α) * y2))))) - y
    let fder := ((Gen.projections.sphere_ops.A1 (α := α) : α) + (((3.0 : α) * (Gen.projections.sphere_ops.A2 (α := α) : α)) * y2)) + (y6 * (((7.0 : α) * (Gen.projections.sphere_ops.A3 (α := α) : α)) + (((9.0 : α) * (Gen.projections.sphere_ops.A4 (α := α) : α)) * y2)))
    let tol := f / fder
    yc := yc - tol
    if (Num.abs tol) < (Gen.projections.sphere_ops.EPS (α := α) : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let m := Gen.projections.sphere_ops.equal_earth_m (α := α)
  let y2 := yc * yc
  let y6 := (y2 * y2) * y2
  let lam := ((m * x) * (((Gen.projections.sphere_ops.A1 (α := α) : α) + (((3.0 : α) * (Gen.projections.sphere_ops.A2 (α := α) : α)) * y2)) + (y6 * (((7.0 : α) * (Gen.projections.sphere_ops.A3 (α := α) : α)) + (((9.0 : α) * (Gen.projections.sphere_ops.A4 (α := α) : α)) * y2))))) / (Num.cos yc)
  let mut phi := if pole = true then (if y < (0.0 : α) then ((-(Num.pi : α)) / (2.0 : α)) else ((Num.pi : α) / (2.0 : α))) else (Num.asin ((Num.sin yc) / m))
  match self.authalic with
  | Gen.projections.sphere_ops.Authalic.Ellipsoid qp n e es one_es =>
    phi := (Gen.projmath.authalic_inverse (α := α)) phi n e es one_es qp
  | _ =>
    pure ()
  return (lam, phi)

def Gen.projections.sphere_ops.bertin_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut placed := frame
  placed := ({ placed with lam0 := (0.0 : α) } : (Gen.engine.Frame α))
  placed := ({ placed with phi0 := (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α) } : (Gen.engine.Frame α))
  let t'1 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α))
  placed := ({ placed with earth := t'1 } : (Gen.engine.Frame α))
  placed := ({ placed with factor_es := (0.0 : α) } : (Gen.engine.Frame α))
  return Gen.engine.classic_step (α := α) placed (Gen.projections.sphere_ops.Bertin1953.forward (α := α) ({ cos_delta_phi := Num.cos (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), sin_delta_phi := Num.sin (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), cos_delta_gamma := (1.0 : α), sin_delta_gamma := (0.0 : α) } : (Gen.projections.sphere_ops.Bertin1953 α))) (Gen.projections.sphere_ops.Bertin1953.inverse (α := α) ({ cos_delta_phi := Num.cos (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), sin_delta_phi := Num.sin (Gen.projections.sphere_ops.DELTA_PHI (α := α) : α), cos_delta_gamma := (1.0 : α), sin_delta_gamma := (0.0 : α) } : (Gen.projections.sphere_ops.Bertin1953 α)))

def Gen.projections.sphere_ops.eqearth_kernel {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.projections.sphere_ops.EqEarth α) := Id.run do
  let earth := frame.earth
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then
    return ({ rqda := (1.0 : α), authalic := Gen.projections.sphere_ops.Authalic.Sphere } : (Gen.projections.sphere_ops.EqEarth α))
  let qp := (Gen.projmath.authalic_q (α := α)) (1.0 : α) (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)
  return ({ rqda := Num.sqrt ((0.5 : α) * qp), authalic := Gen.projections.sphere_ops.Authalic.Ellipsoid qp (Gen.ellipsoid.Ellipsoid.n' (α := α) earth) (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth) } : (Gen.projections.sphere_ops.EqEarth α))

def Gen.projections.sphere_ops.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "eqearth" =>
    return some (Gen.engine.classic_step (α := α) frame (Gen.projections.sphere_ops.EqEarth.forward (α := α) ((Gen.projections.sphere_ops.eqearth_kernel (α := α)) frame)) (Gen.projections.sphere_ops.EqEarth.inverse (α := α) ((Gen.projections.sphere_ops.eqearth_kernel (α := α)) frame)))
  | "bertin1953" =>
    let t'3 ← (Gen.projections.sphere_ops.bertin_step (α := α)) frame
    return some t'3
  | _ =>
    return none

end ProjModel
