-- Written by formal/extract from src/projections/models/horner.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

@[nospecialize] def Gen.projections.models.horner.Horner.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.models.horner.index {α : Type} [Num α] (value : Int) : Int :=
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)

@[nospecialize] def Gen.projections.models.horner.complex_count {α : Type} [Num α] (order : Int) : Int :=
  ((2 : Int) * ((Gen.projections.models.horner.index (α := α)) order)) + (2 : Int)

@[nospecialize] def Gen.projections.models.horner.complex_eval {α : Type} [Num α] (order : Int) (c : (Array α)) (e : α) (n : α) (order_offset : Int) : (α × α) := Id.run do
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

@[nospecialize] def Gen.projections.models.horner.real_count {α : Type} [Num α] (order : Int) : Int :=
  (let n := (Gen.projections.models.horner.index (α := α)) order; Int.tdiv ((n + (1 : Int)) * (n + (2 : Int))) (2 : Int))

@[nospecialize] def Gen.projections.models.horner.double_real_eval {α : Type} [Num α] (order : Int) (cx : (Array α)) (cy : (Array α)) (e : α) (n : α) (order_offset : Int) : (α × α) := Id.run do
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

@[nospecialize] def Gen.projections.models.horner.cdiv {α : Type} [Num α] (a : (α × α)) (b : (α × α)) : (α × α) :=
  (let d := (b.1 * b.1) + (b.2 * b.2); (((a.1 * b.1) + (a.2 * b.2)) / d, ((a.2 * b.1) - (a.1 * b.2)) / d))

@[nospecialize] def Gen.projections.models.horner.single_real_eval {α : Type} [Num α] (order : Int) (cx : (Array α)) (x : α) (order_offset : Int) : α := Id.run do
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

@[nospecialize] def Gen.projections.models.horner.keys {α : Type} [Num α] : (Array String) :=
  #["deg", "range", "inv_tolerance", "tolerance", "fwd_origin", "inv_origin",
    "fwd_u", "fwd_v", "inv_u", "inv_v", "fwd_c", "inv_c",
    "uneg", "vneg"]

end ProjModel
