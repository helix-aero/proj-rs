-- Written by formal/extract from src/projections/peirce.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.peirce.KEYS {α : Type} [Num α] : (Array String) :=
  #["shape", "scrollx", "scrolly"]

def Gen.projections.peirce.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "peirce_q" then (some (Gen.projections.peirce.KEYS (α := α) : (Array String))) else none

def Gen.projections.peirce.ELLIPTIC_SHIFT {α : Type} [Num α] : α :=
  (1.8540746773013719 : α)

def Gen.projections.peirce.ELL_C {α : Type} [Num α] : (Array α) :=
  #[(-8.58691003636495e-07 : α), (2.02692115653689e-07 : α), (3.12960480765314e-05 : α), (5.30394739921063e-05 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]

def Gen.projections.peirce.ELL_C0 {α : Type} [Num α] : α :=
  (2.19174570831038 : α)

def Gen.projections.peirce.M_2_PI {α : Type} [Num α] : α :=
  (0.63661977236758134308 : α)

def Gen.projections.peirce.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

inductive Gen.projections.peirce.Shape where
  | Square
  | Diamond
  | North
  | South
  | Horizontal
  | Vertical
deriving Inhabited, Repr, DecidableEq
def Gen.projections.peirce.Shape.toIdx : Gen.projections.peirce.Shape → Int
  | .Square => 0
  | .Diamond => 1
  | .North => 2
  | .South => 3
  | .Horizontal => 4
  | .Vertical => 5

structure Gen.projections.peirce.PeirceQ (α : Type) where
  shape : Gen.projections.peirce.Shape
  scrollx : α
  scrolly : α
deriving Inhabited

def Gen.projections.peirce.RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865475244008443620 : α)

def Gen.projections.peirce.PeirceQ.arrange {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (lam : α) (phi : α) (x : α) (y : α) : (α × α) := Id.run do
  let mut x := x
  let mut y := y
  let shd := (Gen.projections.peirce.ELLIPTIC_SHIFT (α := α) : α) * (2.0 : α)
  if ((match self.shape with | Gen.projections.peirce.Shape.Square | Gen.projections.peirce.Shape.Diamond => true | _ => false) = true) ∧ (phi < (0.0 : α)) then
    if lam < ((-0.75 : α) * (Num.pi : α)) then
      y := shd - y
    if (lam < ((-0.25 : α) * (Num.pi : α))) ∧ (lam ≥ ((-0.75 : α) * (Num.pi : α))) then
      x := (-shd) - x
    if (lam < ((0.25 : α) * (Num.pi : α))) ∧ (lam ≥ ((-0.25 : α) * (Num.pi : α))) then
      y := (-shd) - y
    if (lam < ((0.75 : α) * (Num.pi : α))) ∧ (lam ≥ ((0.25 : α) * (Num.pi : α))) then
      x := shd - x
    if lam ≥ ((0.75 : α) * (Num.pi : α)) then
      y := shd - y
  if self.shape = Gen.projections.peirce.Shape.Square then
    let temp := x
    x := (Gen.projections.peirce.RSQRT2 (α := α) : α) * (x - y)
    y := (Gen.projections.peirce.RSQRT2 (α := α) : α) * (temp + y)
  if self.shape = Gen.projections.peirce.Shape.Horizontal then
    if phi < (0.0 : α) then
      x := shd - x
    x := x - (shd / (2.0 : α))
  if self.shape = Gen.projections.peirce.Shape.Vertical then
    if phi < (0.0 : α) then
      y := shd - y
    y := y - (shd / (2.0 : α))
  if (¬ Num.eq self.scrollx (0.0 : α)) ∧ (self.shape = Gen.projections.peirce.Shape.Horizontal) then
    let xscale := (2.0 : α)
    let xthresh := shd / (2.0 : α)
    x := x + (self.scrollx * ((xthresh * (2.0 : α)) * xscale))
    if x ≥ (xthresh * xscale) then
      x := x - (shd * xscale)
    else
      if x < (-(xthresh * xscale)) then
        x := x + (shd * xscale)
  if (¬ Num.eq self.scrolly (0.0 : α)) ∧ (self.shape = Gen.projections.peirce.Shape.Vertical) then
    let yscale := (2.0 : α)
    let ythresh := shd / (2.0 : α)
    y := y + (self.scrolly * ((ythresh * (2.0 : α)) * yscale))
    if y ≥ (ythresh * yscale) then
      y := y - (shd * yscale)
    else
      if y < (-(ythresh * yscale)) then
        y := y + (shd * yscale)
  return (x, y)

def Gen.projections.peirce.aacos {α : Type} [Num α] (v : α) : (α × Bool) :=
  (let av := Num.abs v; if av ≥ (1.0 : α) then (let angle := if v < (0.0 : α) then (Num.pi : α) else (0.0 : α); (angle, decide (av > (Gen.projections.peirce.ONE_TOL (α := α) : α)))) else (Num.acos v, false))

def Gen.projections.peirce.aasin {α : Type} [Num α] (v : α) : (α × Bool) :=
  (let av := Num.abs v; if av ≥ (1.0 : α) then (let angle := if v < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α); (angle, decide (av > (Gen.projections.peirce.ONE_TOL (α := α) : α)))) else (Num.asin v, false))

def Gen.projections.peirce.cpp_max {α : Type} [Num α] (a : α) (b : α) : α :=
  if a < b then b else a

def Gen.projections.peirce.cpp_min {α : Type} [Num α] (a : α) (b : α) : α :=
  if b < a then b else a

def Gen.projections.peirce.ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
  let mut y := phi * (Gen.projections.peirce.M_2_PI (α := α) : α)
  y := (((2.0 : α) * y) * y) - (1.0 : α)
  let y2 := (2.0 : α) * y
  let mut d1 := (0.0 : α)
  let mut d2 := (0.0 : α)
  for coefficient in (Gen.projections.peirce.ELL_C (α := α) : (Array α)) do
    let temp := d1
    d1 := ((y2 * d1) - d2) + coefficient
    d2 := temp
  return phi * (((y * d1) - d2) + ((0.5 : α) * (Gen.projections.peirce.ELL_C0 (α := α) : α)))

def Gen.projections.peirce.conformal {α : Type} [Num α] (lam : α) (phi : α) : (α × α × Bool) := Id.run do
  let sl := Num.sin lam
  let cl := Num.cos lam
  let cp := Num.cos phi
  let (a, bad_a) := (Gen.projections.peirce.aacos (α := α)) ((cp * (sl + cl)) * (Gen.projections.peirce.RSQRT2 (α := α) : α))
  let (b, bad_b) := (Gen.projections.peirce.aacos (α := α)) ((cp * (sl - cl)) * (Gen.projections.peirce.RSQRT2 (α := α) : α))
  let sm := decide (sl < (0.0 : α))
  let sn := decide (cl > (0.0 : α))
  let (m, bad_m) := (Gen.projections.peirce.aasin (α := α)) (Num.sqrt ((1.0 : α) + ((Gen.projections.peirce.cpp_min (α := α)) (0.0 : α) (Num.cos (a + b)))))
  let mut m := m
  if sm = true then
    m := -m
  let (n, bad_n) := (Gen.projections.peirce.aasin (α := α)) (Num.sqrt (Num.abs ((1.0 : α) - ((Gen.projections.peirce.cpp_max (α := α)) (0.0 : α) (Num.cos (a - b))))))
  let mut n := n
  if sn = true then
    n := -n
  return ((Gen.projections.peirce.ell_int_5 (α := α)) m, (Gen.projections.peirce.ell_int_5 (α := α)) n, ((bad_a || bad_b) || bad_m) || bad_n)

def Gen.projections.peirce.PeirceQ.project {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (lam : α) (phi : α) : (α × α × Bool) :=
  (let (x, y, outside) := (Gen.projections.peirce.conformal (α := α)) lam phi; let (x'1, y'2) := Gen.projections.peirce.PeirceQ.arrange (α := α) self lam phi x y; (x'1, y'2, outside))

def Gen.projections.peirce.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

def Gen.projections.peirce.hemisphere_rejected {α : Type} [Num α] (shape : Gen.projections.peirce.Shape) (phi : α) : Bool :=
  match shape with | Gen.projections.peirce.Shape.North => decide (phi < (-(Gen.projections.peirce.TOL (α := α) : α))) | Gen.projections.peirce.Shape.South => decide (phi > (-(Gen.projections.peirce.TOL (α := α) : α))) | Gen.projections.peirce.Shape.Square | Gen.projections.peirce.Shape.Diamond | Gen.projections.peirce.Shape.Horizontal | Gen.projections.peirce.Shape.Vertical => false

def Gen.projections.peirce.PeirceQ.forward {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ((Gen.projections.peirce.hemisphere_rejected (α := α)) self.shape phi) = true then
    throw Gen.engine.TransformError.OutsideDomain
  let (x, y, outside) := Gen.projections.peirce.PeirceQ.project (α := α) self lam phi
  if outside = true then
    throw Gen.engine.TransformError.OutsideDomain
  else
    return (x, y)

inductive Gen.projections.peirce.Start (α : Type) where
  | Exact (f0 : α) (f1 : α)
  | Guess (f0 : α) (f1 : α)
deriving Inhabited

def Gen.projections.peirce.diamond_start {α : Type} [Num α] (x : α) (y : α) : (Gen.projections.peirce.Start α) := Id.run do
  let mut phi := (0.0 : α)
  let mut t'1 : α := default
  if (x ≥ (0.0 : α)) ∧ (y ≤ (0.0 : α)) then
    if (x > (0.0 : α)) ∧ (Num.eq y (0.0 : α)) then
      t'1 := (Num.pi : α) / (2.0 : α)
    else
      if (Num.eq x (0.0 : α)) ∧ (Num.eq y (0.0 : α)) then
        return Gen.projections.peirce.Start.Exact (0.0 : α) ((Num.pi : α) / (2.0 : α))
      else
        if (Num.eq x (0.0 : α)) ∧ (y < (0.0 : α)) then
          phi := (Num.pi : α) / (4.0 : α)
          t'1 := (0.0 : α)
        else
          t'1 := (Num.pi : α) / (4.0 : α)
  else
    if (x ≥ (0.0 : α)) ∧ (y ≥ (0.0 : α)) then
      t'1 := ((3.0 : α) * (Num.pi : α)) / (4.0 : α)
    else
      if (x ≤ (0.0 : α)) ∧ (y ≥ (0.0 : α)) then
        t'1 := ((-3.0 : α) * (Num.pi : α)) / (4.0 : α)
      else
        t'1 := (-(Num.pi : α)) / (4.0 : α)
  let lam := t'1
  if ((Num.abs x) > ((Gen.projections.peirce.ELLIPTIC_SHIFT (α := α) : α) + (1.0e-3 : α))) ∨ ((Num.abs y) > ((Gen.projections.peirce.ELLIPTIC_SHIFT (α := α) : α) + (1.0e-3 : α))) then
    phi := (-(Num.pi : α)) / (4.0 : α)
  return Gen.projections.peirce.Start.Guess lam phi

def Gen.projections.peirce.generic_inverse {α : Type} [Num α] (x : α) (y : α) (lam : α) (phi : α) (tolerance : α) (forward : (α → α → (α × α))) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let mut phi := phi
  let mut forward := forward
  let mut dlam_x := (0.0 : α)
  let mut dlam_y := (0.0 : α)
  let mut dphi_x := (0.0 : α)
  let mut dphi_y := (0.0 : α)
  for i in Rs.rangeI (0 : Int) (15 : Int) do
    let (approx_x, approx_y) := forward lam phi
    let dx := approx_x - x
    let dy := approx_y - y
    if ((Num.abs dx) < tolerance) ∧ ((Num.abs dy) < tolerance) then
      return (lam, phi)
    if ((i = (0 : Int)) ∨ ((Num.abs dx) > (1.0e-6 : α))) ∨ ((Num.abs dy) > (1.0e-6 : α)) then
      let step_lam := if lam > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let (x_lam, y_lam) := forward (lam + step_lam) phi
      let dx_lam := (x_lam - approx_x) / step_lam
      let dy_lam := (y_lam - approx_y) / step_lam
      let step_phi := if phi > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let (x_phi, y_phi) := forward lam (phi + step_phi)
      let dx_phi := (x_phi - approx_x) / step_phi
      let dy_phi := (y_phi - approx_y) / step_phi
      let det := (dx_lam * dy_phi) - (dx_phi * dy_lam)
      if ¬ Num.eq det (0.0 : α) then
        dlam_x := dy_phi / det
        dlam_y := (-dx_phi) / det
        dphi_x := (-dy_lam) / det
        dphi_y := dx_lam / det
    lam := lam - (Rs.clampF ((dx * dlam_x) + (dy * dlam_y)) (-0.3 : α) (0.3 : α))
    lam := Rs.clampF lam (-(Num.pi : α)) (Num.pi : α)
    phi := phi - (Rs.clampF ((dx * dphi_x) + (dy * dphi_y)) (-0.3 : α) (0.3 : α))
    phi := Rs.clampF phi (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α)
  throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.peirce.SQUARE_NEG_X {α : Type} [Num α] : α :=
  (2.622057574224 : α)

def Gen.projections.peirce.SQUARE_NEG_Y {α : Type} [Num α] : α :=
  (2.622057580396 : α)

def Gen.projections.peirce.square_start {α : Type} [Num α] (x : α) (y : α) : (Gen.projections.peirce.Start α) := Id.run do
  let mut phi := (0.0 : α)
  let mut t'1 : α := default
  if (Num.eq x (0.0 : α)) ∧ (y < (0.0 : α)) then
    if (Num.abs y) < (Gen.projections.peirce.SQUARE_NEG_Y (α := α) : α) then
      phi := (Num.pi : α) / (4.0 : α)
    t'1 := (-(Num.pi : α)) / (4.0 : α)
  else
    if (x > (0.0 : α)) ∧ ((Num.abs y) < (1.0e-7 : α)) then
      t'1 := (Num.pi : α) / (4.0 : α)
    else
      if (x < (0.0 : α)) ∧ ((Num.abs y) < (1.0e-7 : α)) then
        phi := ((((Num.pi : α) / (2.0 : α)) / (Gen.projections.peirce.SQUARE_NEG_X (α := α) : α)) * x) + ((Num.pi : α) / (2.0 : α))
        t'1 := ((-3.0 : α) * (Num.pi : α)) / (4.0 : α)
      else
        if ((Num.abs x) < (1.0e-7 : α)) ∧ (y > (0.0 : α)) then
          t'1 := ((3.0 : α) * (Num.pi : α)) / (4.0 : α)
        else
          if (x ≥ (0.0 : α)) ∧ (y ≤ (0.0 : α)) then
            if (Num.eq x (0.0 : α)) ∧ (Num.eq y (0.0 : α)) then
              return Gen.projections.peirce.Start.Exact (0.0 : α) ((Num.pi : α) / (2.0 : α))
            t'1 := (0.0 : α)
          else
            if (x ≥ (0.0 : α)) ∧ (y ≥ (0.0 : α)) then
              t'1 := (Num.pi : α) / (2.0 : α)
            else
              if (x ≤ (0.0 : α)) ∧ (y ≥ (0.0 : α)) then
                if (Num.abs x) < (Num.abs y) then
                  t'1 := (Num.pi : α) * (0.9 : α)
                else
                  t'1 := (-(Num.pi : α)) * (0.9 : α)
              else
                t'1 := (-(Num.pi : α)) / (2.0 : α)
  let lam := t'1
  return Gen.projections.peirce.Start.Guess lam phi

def Gen.projections.peirce.PeirceQ.inverse {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : (α × α) := default
  match self.shape with
  | Gen.projections.peirce.Shape.Square =>
    match (Gen.projections.peirce.square_start (α := α)) x y with
    | Gen.projections.peirce.Start.Exact lam phi =>
      return (lam, phi)
    | Gen.projections.peirce.Start.Guess lam phi =>
      t'1 := (lam, phi)
  | Gen.projections.peirce.Shape.Diamond =>
    match (Gen.projections.peirce.diamond_start (α := α)) x y with
    | Gen.projections.peirce.Start.Exact lam phi =>
      return (lam, phi)
    | Gen.projections.peirce.Start.Guess lam phi =>
      t'1 := (lam, phi)
  | Gen.projections.peirce.Shape.North | Gen.projections.peirce.Shape.South | Gen.projections.peirce.Shape.Horizontal | Gen.projections.peirce.Shape.Vertical =>
    throw Gen.engine.TransformError.NoInverse
  let (lam, phi) := t'1
  (Gen.projections.peirce.generic_inverse (α := α)) x y lam phi (1.0e-10 : α) (fun (lam'2 : α) (phi'3 : α) => (let (px, py, _) := Gen.projections.peirce.PeirceQ.project (α := α) self lam'2 phi'3; (px, py)))

def Gen.projections.peirce.scroll_shift {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return (0.0 : α)
  let t'1 ← Gen.engine.Params.number (α := α) params key
  let shift := t'1.getD (0.0 : α)
  if (shift > (1.0 : α)) ∨ (shift < (-1.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue key)
  else
    return shift

def Gen.projections.peirce.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "peirce_q" then
    return none
  if ((Gen.engine.Params.flag (α := α) params "shape") = true) ∧ ((Gen.engine.Params.text (α := α) params "shape").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "shape")
  let mut t'1 : Gen.projections.peirce.Shape := default
  match Gen.engine.Params.text (α := α) params "shape" with
  | .none =>
    t'1 := Gen.projections.peirce.Shape.Diamond
  | .some "square" =>
    t'1 := Gen.projections.peirce.Shape.Square
  | .some "diamond" =>
    t'1 := Gen.projections.peirce.Shape.Diamond
  | .some "nhemisphere" =>
    t'1 := Gen.projections.peirce.Shape.North
  | .some "shemisphere" =>
    t'1 := Gen.projections.peirce.Shape.South
  | .some "horizontal" =>
    t'1 := Gen.projections.peirce.Shape.Horizontal
  | .some "vertical" =>
    t'1 := Gen.projections.peirce.Shape.Vertical
  | .some _ =>
    throw (Gen.engine.CreateError.IllegalValue "shape")
  let shape := t'1
  let mut t'2 : α := default
  if shape = Gen.projections.peirce.Shape.Horizontal then
    let t'3 ← (Gen.projections.peirce.scroll_shift (α := α)) params "scrollx"
    t'2 := t'3
  else
    t'2 := (0.0 : α)
  let scrollx := t'2
  let mut t'4 : α := default
  if shape = Gen.projections.peirce.Shape.Vertical then
    let t'5 ← (Gen.projections.peirce.scroll_shift (α := α)) params "scrolly"
    t'4 := t'5
  else
    t'4 := (0.0 : α)
  let scrolly := t'4
  let mut frame'6 := frame
  let t'7 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame'6.earth) (0.0 : α))
  frame'6 := ({ frame'6 with earth := t'7 } : (Gen.engine.Frame α))
  frame'6 := ({ frame'6 with factor_es := (0.0 : α) } : (Gen.engine.Frame α))
  return some (Gen.engine.classic_step (α := α) frame'6 (Gen.projections.peirce.PeirceQ.forward (α := α) ({ shape := shape, scrollx := scrollx, scrolly := scrolly } : (Gen.projections.peirce.PeirceQ α))) (Gen.projections.peirce.PeirceQ.inverse (α := α) ({ shape := shape, scrollx := scrollx, scrolly := scrolly } : (Gen.projections.peirce.PeirceQ α))))

end ProjModel
