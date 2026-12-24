-- Written by formal/extract from src/projections/models/horner.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.horner.keys {α : Type} [Num α] : (Array String) :=
  #["deg", "range", "inv_tolerance", "tolerance", "fwd_origin", "inv_origin",
    "fwd_u", "fwd_v", "inv_u", "inv_v", "fwd_c", "inv_c",
    "uneg", "vneg"]

structure Gen.projections.models.horner.ComplexCoefficients (α : Type) where
  fwd_c : (Array α)
  inv_c : (Array α)
deriving Inhabited

structure Gen.projections.models.horner.RealCoefficients (α : Type) where
  fwd_u : (Array α)
  fwd_v : (Array α)
  inv_u : (Array α)
  inv_v : (Array α)
deriving Inhabited

structure Gen.projections.models.horner.Polynomials (α : Type) where
  order : Int
  range : α
  inverse_tolerance : α
  uneg : Bool
  vneg : Bool
  fwd_origin : (α × α)
  inv_origin : (α × α)
  real : (Option (Gen.projections.models.horner.RealCoefficients α))
  complex : (Option (Gen.projections.models.horner.ComplexCoefficients α))
  has_inv : Bool
deriving Inhabited

structure Gen.projections.models.horner.Horner (α : Type) where
  poly : (Gen.projections.models.horner.Polynomials α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.models.horner.Horner.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.models.horner.Polynomials.in_range {α : Type} [Num α] (self : (Gen.projections.models.horner.Polynomials α)) (n : α) (e : α) : (Except Gen.engine.TransformError Unit) :=
  if ((Num.abs n) > self.range) ∨ ((Num.abs e) > self.range) then (.error Gen.engine.TransformError.OutsideDomain) else (.ok ())

def Gen.projections.models.horner.index {α : Type} [Num α] (value : Int) : Int :=
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

def Gen.projections.models.horner.complex_count {α : Type} [Num α] (order : Int) : Int :=
  ((2 : Int) * ((Gen.projections.models.horner.index (α := α)) order)) + (2 : Int)

def Gen.projections.models.horner.complex_eval {α : Type} [Num α] (order : Int) (c : (Array α)) (e : α) (n : α) (order_offset : Int) : (α × α) := Id.run do
  let sz := (Gen.projections.models.horner.complex_count (α := α)) order
  let beg := ((Gen.projections.models.horner.index (α := α)) order_offset) * (2 : Int)
  let mut idx := sz
  idx := idx - (1 : Int)
  let mut big_e := Rs.idx c idx
  idx := idx - (1 : Int)
  let mut big_n := Rs.idx c idx
  for _ in [0:Rs.loopFuel] do
    if ¬ (idx > beg) then break
    idx := idx - (1 : Int)
    let w := ((n * big_e) + (e * big_n)) + (Rs.idx c idx)
    idx := idx - (1 : Int)
    big_n := ((n * big_n) - (e * big_e)) + (Rs.idx c idx)
    big_e := w
  return (big_e, big_n)

def Gen.projections.models.horner.real_count {α : Type} [Num α] (order : Int) : Int :=
  (let n := (Gen.projections.models.horner.index (α := α)) order; Int.tdiv ((n + (1 : Int)) * (n + (2 : Int))) (2 : Int))

def Gen.projections.models.horner.double_real_eval {α : Type} [Num α] (order : Int) (cx : (Array α)) (cy : (Array α)) (e : α) (n : α) (order_offset : Int) : (α × α) := Id.run do
  let sz := (Gen.projections.models.horner.real_count (α := α)) order
  let mut ix := sz
  let mut iy := sz
  iy := iy - (1 : Int)
  let mut big_n := Rs.idx cy iy
  ix := ix - (1 : Int)
  let mut big_e := Rs.idx cx ix
  let mut r := order
  for _ in [0:Rs.loopFuel] do
    if ¬ (r > order_offset) then break
    iy := iy - (1 : Int)
    let mut u := Rs.idx cy iy
    ix := ix - (1 : Int)
    let mut v := Rs.idx cx ix
    for u_c in (Rs.rangeI r (order + 1)).reverse do
      iy := iy - (1 : Int)
      u := (n * u) + (Rs.idx cy iy)
      ix := ix - (1 : Int)
      v := (e * v) + (Rs.idx cx ix)
    big_n := (e * big_n) + u
    big_e := (n * big_e) + v
    r := r - (1 : Int)
  return (big_e, big_n)

def Gen.projections.models.horner.Polynomials.direct {α : Type} [Num α] (self : (Gen.projections.models.horner.Polynomials α)) (forward : Bool) (u : α) (v : α) : (Except Gen.engine.TransformError (α × α)) := do
  let origin := if forward = true then self.fwd_origin else self.inv_origin
  let mut e := u - origin.1
  let mut n := v - origin.2
  match self.complex with
  | .some c =>
    if self.uneg = true then
      e := -e
    if self.vneg = true then
      n := -n
    let t'2 ← Gen.projections.models.horner.Polynomials.in_range (α := α) self n e
    let coefs := if forward = true then c.fwd_c else c.inv_c
    return (Gen.projections.models.horner.complex_eval (α := α)) self.order coefs e n (0 : Int)
  | _ =>
    pure ()
  let t'4 ← Gen.projections.models.horner.Polynomials.in_range (α := α) self n e
  let .some r := self.real
    | throw Gen.engine.TransformError.NoInverse
  let (cx, cy) := if forward = true then (r.fwd_u, r.fwd_v) else (r.inv_u, r.inv_v)
  return (Gen.projections.models.horner.double_real_eval (α := α)) self.order cx cy e n (0 : Int)

def Gen.projections.models.horner.Horner.forward {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true)) then
    throw Gen.engine.TransformError.NonFinite
  let t'1 ← Gen.projections.models.horner.Polynomials.direct (α := α) self.poly true coord.x coord.y
  let (x, y) := t'1
  return ({ x := x, y := y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.horner.Horner.input_kind {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.models.horner.cdiv {α : Type} [Num α] (a : (α × α)) (b : (α × α)) : (α × α) :=
  (let d := (b.1 * b.1) + (b.2 * b.2); (((a.1 * b.1) + (a.2 * b.2)) / d, ((a.2 * b.1) - (a.1 * b.2)) / d))

def Gen.projections.models.horner.Polynomials.iterative_complex {α : Type} [Num α] (self : (Gen.projections.models.horner.Polynomials α)) (u : α) (v : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Gen.projections.models.horner.Polynomials.in_range (α := α) self v u
  let t'2 ← Rs.okOr self.complex Gen.engine.TransformError.NoInverse
  let c := t'2
  let tol := self.inverse_tolerance
  let dz := (v - (Rs.idx c.fwd_c (0 : Int)), u - (Rs.idx c.fwd_c (1 : Int)))
  let mut w0 := ((0.0 : α), (0.0 : α))
  let mut loops := (32 : Int)
  let mut converged := false
  for _ in [0:Rs.loopFuel] do
    if ¬ ((loops > (0 : Int)) ∧ (¬ (converged = true))) then break
    loops := loops - (1 : Int)
    let (det_e, det_n) := (Gen.projections.models.horner.complex_eval (α := α)) self.order c.fwd_c w0.2 w0.1 (1 : Int)
    let w1 := (Gen.projections.models.horner.cdiv (α := α)) dz (det_n, det_e)
    converged := (decide ((Num.abs (w1.1 - w0.1)) < tol)) && (decide ((Num.abs (w1.2 - w0.2)) < tol))
    w0 := w1
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.InvalidCoord
  let mut big_e := w0.2
  let mut big_n := w0.1
  if self.uneg = true then
    big_e := -big_e
  if self.vneg = true then
    big_n := -big_n
  return (big_e + self.fwd_origin.1, big_n + self.fwd_origin.2)

def Gen.projections.models.horner.single_real_eval {α : Type} [Num α] (order : Int) (cx : (Array α)) (x : α) (order_offset : Int) : α := Id.run do
  let sz := ((Gen.projections.models.horner.index (α := α)) order) + (1 : Int)
  let mut ix := sz
  ix := ix - (1 : Int)
  let mut u := Rs.idx cx ix
  let mut r := order
  for _ in [0:Rs.loopFuel] do
    if ¬ (r > order_offset) then break
    ix := ix - (1 : Int)
    u := (x * u) + (Rs.idx cx ix)
    r := r - (1 : Int)
  return u

def Gen.projections.models.horner.Polynomials.iterative_real {α : Type} [Num α] (self : (Gen.projections.models.horner.Polynomials α)) (u : α) (v : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Gen.projections.models.horner.Polynomials.in_range (α := α) self v u
  let t'2 ← Rs.okOr self.real Gen.engine.TransformError.NoInverse
  let r := t'2
  let order := self.order
  let tol := self.inverse_tolerance
  let de := u - (Rs.idx r.fwd_u (0 : Int))
  let dn := v - (Rs.idx r.fwd_v (0 : Int))
  let (x0, y0) := ((0.0 : α), (0.0 : α))
  let mut x0 := x0
  let mut y0 := y0
  let mut loops := (32 : Int)
  let mut converged := false
  for _ in [0:Rs.loopFuel] do
    if ¬ ((loops > (0 : Int)) ∧ (¬ (converged = true))) then break
    loops := loops - (1 : Int)
    let (mb, mc) := (Gen.projections.models.horner.double_real_eval (α := α)) order r.fwd_u r.fwd_v x0 y0 (1 : Int)
    let ma := (Gen.projections.models.horner.single_real_eval (α := α)) order r.fwd_u x0 (1 : Int)
    let md := (Gen.projections.models.horner.single_real_eval (α := α)) order r.fwd_v y0 (1 : Int)
    let idet := (1.0 : α) / ((ma * md) - (mb * mc))
    let x := idet * ((md * de) - (mb * dn))
    let y := idet * ((ma * dn) - (mc * de))
    converged := (decide ((Num.abs (x - x0)) < tol)) && (decide ((Num.abs (y - y0)) < tol))
    x0 := x
    y0 := y
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.InvalidCoord
  return (x0 + self.fwd_origin.1, y0 + self.fwd_origin.2)

def Gen.projections.models.horner.Horner.inverse {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true)) then
    throw Gen.engine.TransformError.NonFinite
  let mut t'1 : (α × α) := default
  if self.poly.has_inv = true then
    let t'2 ← Gen.projections.models.horner.Polynomials.direct (α := α) self.poly false coord.x coord.y
    t'1 := t'2
  else
    if self.poly.complex.isSome = true then
      let t'3 ← Gen.projections.models.horner.Polynomials.iterative_complex (α := α) self.poly coord.x coord.y
      t'1 := t'3
    else
      let t'4 ← Gen.projections.models.horner.Polynomials.iterative_real (α := α) self.poly coord.x coord.y
      t'1 := t'4
  let (x, y) := t'1
  return ({ x := x, y := y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.horner.Horner.output_kind {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.models.horner.Horner.toStep {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : (Gen.engine.Step α) where
  forward := Gen.projections.models.horner.Horner.forward (α := α) self
  inverse := Gen.projections.models.horner.Horner.inverse (α := α) self
  input_kind := Gen.projections.models.horner.Horner.input_kind (α := α) self
  output_kind := Gen.projections.models.horner.Horner.output_kind (α := α) self

def Gen.projections.models.horner.coefficients {α : Type} [Num α] (params : Gen.engine.Params) (key : String) (count : Int) : (Except Gen.engine.CreateError (Option (Array α))) := do
  let .some text := Gen.engine.Params.text (α := α) params key
    | return none
  let mut values : (Array α) := #[]
  for part in Rs.slice (Rs.split text (Rs.pChar ',')) 0 count do
    let t'1 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "horner coefficient") (Rs.parseF (Rs.trim part) : Except Unit α)
    let value := t'1
    values := values.push value
  if (Int.ofNat values.size) ≠ count then
    throw (Gen.engine.CreateError.IllegalValue "horner coefficient count")
  return some values

def Gen.projections.models.horner.pair {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option (α × α))) := do
  let t'1 ← (Gen.projections.models.horner.coefficients (α := α)) params key (2 : Int)
  return Option.map (fun (v : (Array α)) => (Rs.idx v (0 : Int), Rs.idx v (1 : Int))) t'1

end ProjModel
