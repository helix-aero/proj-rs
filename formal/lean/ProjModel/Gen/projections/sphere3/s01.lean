-- Written by formal/extract from src/projections/sphere3.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.sphere3.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere3.Aitoff.forward {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (x, y) := (Gen.projections.sphere3.aitoff_forward (α := α)) lam phi
  let mut x := x
  let mut y := y
  if self.wintri = true then
    x := (x + (lam * self.cosphi1)) * (0.5 : α)
    y := (y + phi) * (0.5 : α)
  return (x, y)

@[nospecialize] def Gen.projections.sphere3.Aitoff.inverse {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ¬ (self.wintri = true) then
    let half_x := (0.5 : α) * x
    let alpha := Num.hypot half_x y
    let sin_alpha := Num.sin alpha
    if (alpha > (Num.pi : α)) ∨ (sin_alpha < (0.0 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let phi := if Num.eq alpha (0.0 : α) then y else (Num.asin ((y / alpha) * sin_alpha))
    let lam := (2.0 : α) * (Num.atan2 (half_x * sin_alpha) (alpha * (Num.cos alpha)))
    return (lam, phi)
  let EPSILON : α := (1.0e-12 : α)
  if ((Num.abs x) < EPSILON) ∧ ((Num.abs y) < EPSILON) then
    return ((0.0 : α), (0.0 : α))
  let cosphi1 := self.cosphi1
  let mut phi := y
  let mut lam := x
  for u_round in Rs.rangeI (0 : Int) (21 : Int) do
    for u_iter in Rs.rangeI (0 : Int) (11 : Int) do
      let sl := Num.sin (lam * (0.5 : α))
      let cl := Num.cos (lam * (0.5 : α))
      let sp := Num.sin phi
      let cp := Num.cos phi
      let mut d := cp * cl
      let c := (1.0 : α) - (d * d)
      let denom := Num.powf c (1.5 : α)
      if Num.eq denom (0.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      d := (Num.acos d) / denom
      let mut f1 := ((((2.0 : α) * d) * c) * cp) * sl
      let mut f2 := (d * c) * sp
      let mut f1p := (2.0 : α) * (((((sl * cl) * sp) * cp) / c) - ((d * sp) * sl))
      let mut f1l := ((((cp * cp) * sl) * sl) / c) + ((((d * cp) * cl) * sp) * sp)
      let mut f2p := (((sp * sp) * cl) / c) + (((d * sl) * sl) * cp)
      let mut f2l := (0.5 : α) * ((((sp * cp) * sl) / c) - (((((d * sp) * cp) * cp) * sl) * cl))
      f1 := (0.5 : α) * (f1 + (lam * cosphi1))
      f2 := (0.5 : α) * (f2 + phi)
      f1p := f1p * (0.5 : α)
      f1l := (0.5 : α) * (f1l + cosphi1)
      f2p := (0.5 : α) * (f2p + (1.0 : α))
      f2l := f2l * (0.5 : α)
      f1 := f1 - x
      f2 := f2 - y
      let det := (f1p * f2l) - (f2p * f1l)
      let dl := Num.rem (((f2 * f1p) - (f1 * f2p)) / det) (Num.pi : α)
      let dp := ((f1 * f2l) - (f2 * f1l)) / det
      phi := phi - dp
      lam := lam - dl
      if ((Num.abs dp) ≤ EPSILON) ∧ ((Num.abs dl) ≤ EPSILON) then
        break
    if phi > (Rs.fracPi2 : α) then
      phi := phi - ((2.0 : α) * (phi - (Rs.fracPi2 : α)))
    if phi < (-(Rs.fracPi2 : α)) then
      phi := phi - ((2.0 : α) * (phi + (Rs.fracPi2 : α)))
    let (px, py) := (Gen.projections.sphere3.aitoff_forward (α := α)) lam phi
    let px'1 := (px + (lam * cosphi1)) * (0.5 : α)
    let py'2 := (py + phi) * (0.5 : α)
    if ((Num.abs (x - px'1)) ≤ EPSILON) ∧ ((Num.abs (y - py'2)) ≤ EPSILON) then
      break
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere3.Aitoff.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Aitoff.forward (α := α) self, inverse := Gen.projections.sphere3.Aitoff.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere3.tissot_radius {α : Type} [Num α] (n : α) (rho_c : α) (phi : α) : (Except Gen.engine.TransformError α) :=
  (let square := (rho_c - ((2.0 : α) * (Num.sin phi))) / n; if square ≥ (0.0 : α) then (.ok (Num.copysign (Num.sqrt square) n)) else (.error Gen.engine.TransformError.OutsideDomain))

@[nospecialize] def Gen.projections.sphere3.Sconic.forward {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let mut t'1 : α := default
  match self.kind with
  | Gen.projections.sphere3.ConicKind.Murd2 =>
    t'1 := self.rho_c + (Num.tan (self.sig - phi))
  | Gen.projections.sphere3.ConicKind.Pconic =>
    t'1 := self.c2 * (self.c1 - (Num.tan (phi - self.sig)))
  | Gen.projections.sphere3.ConicKind.Tissot =>
    let t'5 ← (Gen.projections.sphere3.tissot_radius (α := α)) self.n self.rho_c phi
    t'1 := t'5
  | _ =>
    t'1 := self.rho_c - phi
  let rho := t'1
  lam := lam * self.n
  return (rho * (Num.sin lam), self.rho_0 - (rho * (Num.cos lam)))

@[nospecialize] def Gen.projections.sphere3.Sconic.inverse {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := self.rho_0 - y
  let mut rho := Num.hypot x y
  if self.n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let lam := (Num.atan2 x y) / self.n
  let mut t'1 : α := default
  match self.kind with
  | Gen.projections.sphere3.ConicKind.Pconic =>
    t'1 := (Num.atan (self.c1 - (rho / self.c2))) + self.sig
  | Gen.projections.sphere3.ConicKind.Murd2 =>
    t'1 := self.sig - (Num.atan (rho - self.rho_c))
  | Gen.projections.sphere3.ConicKind.Tissot =>
    let sine := (0.5 : α) * (self.rho_c - ((self.n * rho) * rho))
    let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) sine)
    t'1 := t'5
  | _ =>
    t'1 := self.rho_c - rho
  let phi := t'1
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere3.Sconic.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Sconic.forward (α := α) self, inverse := Gen.projections.sphere3.Sconic.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere3.standard_parallels {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (α × α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let some lat1 := t'1
    | throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let some lat2 := t'2
    | throw (Gen.engine.CreateError.IllegalValue "lat_2")
  let del := (0.5 : α) * (lat2 - lat1)
  let sig := (0.5 : α) * (lat2 + lat1)
  if ((Num.abs del) < (1.0e-10 : α)) ∨ ((Num.abs sig) < (1.0e-10 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  return (del, sig)

@[nospecialize] def Gen.projections.sphere3.sconic {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (params : Gen.engine.Params) (kind : Gen.projections.sphere3.ConicKind) : (Except Gen.engine.CreateError (Gen.projections.sphere3.Sconic α)) := do
  let t'1 ← (Gen.projections.sphere3.standard_parallels (α := α)) params
  let (del, sig) := t'1
  let mut del := del
  let phi0 := frame.phi0
  let mut t'2 : (α × α × α × α × α) := default
  match kind with
  | Gen.projections.sphere3.ConicKind.Tissot =>
    let n := Num.sin sig
    let cs := Num.cos del
    let rho_c := (n / cs) + (cs / n)
    let t'4 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_0") ((Gen.projections.sphere3.tissot_radius (α := α)) n rho_c phi0)
    let rho_0 := t'4
    t'2 := (n, rho_c, rho_0, (0.0 : α), (0.0 : α))
  | Gen.projections.sphere3.ConicKind.Murd1 =>
    let rho_c := ((Num.sin del) / (del * (Num.tan sig))) + sig
    t'2 := (Num.sin sig, rho_c, rho_c - phi0, (0.0 : α), (0.0 : α))
  | Gen.projections.sphere3.ConicKind.Murd2 =>
    let cs := Num.sqrt (Num.cos del)
    let rho_c := cs / (Num.tan sig)
    t'2 := ((Num.sin sig) * cs, rho_c, rho_c + (Num.tan (sig - phi0)), (0.0 : α), (0.0 : α))
  | Gen.projections.sphere3.ConicKind.Murd3 =>
    let rho_c := (del / ((Num.tan sig) * (Num.tan del))) + sig
    let n := (((Num.sin sig) * (Num.sin del)) * (Num.tan del)) / (del * del)
    t'2 := (n, rho_c, rho_c - phi0, (0.0 : α), (0.0 : α))
  | Gen.projections.sphere3.ConicKind.Euler =>
    let n := ((Num.sin sig) * (Num.sin del)) / del
    del := del * (0.5 : α)
    let rho_c := (del / ((Num.tan del) * (Num.tan sig))) + sig
    t'2 := (n, rho_c, rho_c - phi0, (0.0 : α), (0.0 : α))
  | Gen.projections.sphere3.ConicKind.Pconic =>
    let n := Num.sin sig
    let c2 := Num.cos del
    let c1 := (1.0 : α) / (Num.tan sig)
    let del'10 := phi0 - sig
    if ((Num.abs del'10) - (1.0e-10 : α)) ≥ (Rs.fracPi2 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_0")
    t'2 := (n, (0.0 : α), c2 * (c1 - (Num.tan del'10)), c1, c2)
  | Gen.projections.sphere3.ConicKind.Vitk1 =>
    let cs := Num.tan del
    let n := (cs * (Num.sin sig)) / del
    let rho_c := (del / (cs * (Num.tan sig))) + sig
    t'2 := (n, rho_c, rho_c - phi0, (0.0 : α), (0.0 : α))
  let (n, rho_c, rho_0, c1, c2) := t'2
  return ({ n := n, rho_c := rho_c, rho_0 := rho_0, sig := sig, c1 := c1, c2 := c2, kind := kind } : (Gen.projections.sphere3.Sconic α))

end ProjModel
