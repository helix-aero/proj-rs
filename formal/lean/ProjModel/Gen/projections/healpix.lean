-- Written by formal/extract from src/projections/healpix.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.healpix.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "healpix" => some #["rot_xy", "lat_1", "lat_2"] | "rhealpix" => some #["north_square", "south_square"] | _ => none

inductive Gen.projections.healpix.Region where
  | North
  | South
  | Equatorial
deriving Inhabited, Repr, DecidableEq
def Gen.projections.healpix.Region.toIdx : Gen.projections.healpix.Region → Int
  | .North => 0
  | .South => 1
  | .Equatorial => 2

structure Gen.projections.healpix.Cap (α : Type) where
  cn : Int
  x : α
  y : α
  region : Gen.projections.healpix.Region
deriving Inhabited

def Gen.projections.healpix.EPS {α : Type} [Num α] : α :=
  (1.0e-15 : α)

structure Gen.projections.healpix.Healpix (α : Type) where
  rhealpix : Bool
  north_square : Int
  south_square : Int
  rot : α
  ellipsoidal : Bool
  n : α
  e : α
  es : α
  one_es : α
  qp : α
deriving Inhabited

def Gen.projections.healpix.Healpix.auth_forward {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) (phi : α) : α :=
  if self.ellipsoidal = true then ((Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) self.n self.e self.one_es self.qp) else phi

def Gen.projections.healpix.Healpix.auth_inverse {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) (phi : α) : α :=
  if self.ellipsoidal = true then ((Gen.projmath.authalic_inverse (α := α)) phi self.n self.e self.es self.one_es self.qp) else phi

def Gen.projections.healpix.ROT {α : Type} [Num α] : (Array (Array (Array α))) :=
  #[#[#[(1.0 : α), (0.0 : α)], #[(0.0 : α), (1.0 : α)]], #[#[(0.0 : α), (-1.0 : α)], #[(1.0 : α), (0.0 : α)]], #[#[(-1.0 : α), (0.0 : α)], #[(0.0 : α), (-1.0 : α)]], #[#[(0.0 : α), (1.0 : α)], #[(-1.0 : α), (0.0 : α)]], #[#[(0.0 : α), (1.0 : α)], #[(-1.0 : α), (0.0 : α)]], #[#[(-1.0 : α), (0.0 : α)], #[(0.0 : α), (-1.0 : α)]], #[#[(0.0 : α), (-1.0 : α)], #[(1.0 : α), (0.0 : α)]]]

def Gen.projections.healpix.get_cap {α : Type} [Num α] (x : α) (y : α) (north_square : Int) (south_square : Int) (inverse : Bool) : (Gen.projections.healpix.Cap α) := Id.run do
  let mut x := x
  if ¬ (inverse = true) then
    let mut t'1 : (Gen.projections.healpix.Region × α) := default
    if y > (Rs.fracPi4 : α) then
      t'1 := (Gen.projections.healpix.Region.North, (Rs.fracPi2 : α))
    else
      if y < (-(Rs.fracPi4 : α)) then
        t'1 := (Gen.projections.healpix.Region.South, -(Rs.fracPi2 : α))
      else
        return ({ cn := (0 : Int), x := x, y := y, region := Gen.projections.healpix.Region.Equatorial } : (Gen.projections.healpix.Cap α))
    let (region, c) := t'1
    let (cn, tip_x) := if x < (-(Rs.fracPi2 : α)) then ((0 : Int), (-3.0 : α) * (Rs.fracPi4 : α)) else (if x < (0.0 : α) then ((1 : Int), -(Rs.fracPi4 : α)) else (if x < (Rs.fracPi2 : α) then ((2 : Int), (Rs.fracPi4 : α)) else ((3 : Int), (3.0 : α) * (Rs.fracPi4 : α))))
    return ({ cn := cn, x := tip_x, y := c, region := region } : (Gen.projections.healpix.Cap α))
  else
    if y > (Rs.fracPi4 : α) then
      let tip_x := ((-3.0 : α) * (Rs.fracPi4 : α)) + ((Num.ofInt north_square : α) * (Rs.fracPi2 : α))
      x := x - ((Num.ofInt north_square : α) * (Rs.fracPi2 : α))
      let cn := if (y ≥ (((-x) - (Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y < ((x + ((5.0 : α) * (Rs.fracPi4 : α))) - (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (north_square + (1 : Int)) (4 : Int)) else (if (y > (((-x) - (Rs.fracPi4 : α)) + (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y ≥ ((x + ((5.0 : α) * (Rs.fracPi4 : α))) - (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (north_square + (2 : Int)) (4 : Int)) else (if (y ≤ (((-x) - (Rs.fracPi4 : α)) + (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y > ((x + ((5.0 : α) * (Rs.fracPi4 : α))) + (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (north_square + (3 : Int)) (4 : Int)) else north_square))
      return ({ cn := cn, x := tip_x, y := (Rs.fracPi2 : α), region := Gen.projections.healpix.Region.North } : (Gen.projections.healpix.Cap α))
    else
      if y < (-(Rs.fracPi4 : α)) then
        let tip_x := ((-3.0 : α) * (Rs.fracPi4 : α)) + ((Num.ofInt south_square : α) * (Rs.fracPi2 : α))
        x := x - ((Num.ofInt south_square : α) * (Rs.fracPi2 : α))
        let cn := if (y ≤ ((x + (Rs.fracPi4 : α)) + (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y > (((-x) - ((5.0 : α) * (Rs.fracPi4 : α))) + (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (south_square + (1 : Int)) (4 : Int)) else (if (y < ((x + (Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y ≤ (((-x) - ((5.0 : α) * (Rs.fracPi4 : α))) + (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (south_square + (2 : Int)) (4 : Int)) else (if (y ≥ ((x + (Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α))) ∧ (y < (((-x) - ((5.0 : α) * (Rs.fracPi4 : α))) - (Gen.projections.healpix.EPS (α := α) : α))) then (Int.tmod (south_square + (3 : Int)) (4 : Int)) else south_square))
        return ({ cn := cn, x := tip_x, y := -(Rs.fracPi2 : α), region := Gen.projections.healpix.Region.South } : (Gen.projections.healpix.Cap α))
      else
        return ({ cn := (0 : Int), x := x, y := y, region := Gen.projections.healpix.Region.Equatorial } : (Gen.projections.healpix.Cap α))

def Gen.projections.healpix.rotate_index {α : Type} [Num α] (index : Int) : Int :=
  match index with | 0 => (0 : Int) | 1 => (1 : Int) | 2 => (2 : Int) | 3 => (3 : Int) | -1 => (4 : Int) | -2 => (5 : Int) | -3 => (6 : Int) | _ => (0 : Int)

def Gen.projections.healpix.combine_caps {α : Type} [Num α] (x : α) (y : α) (north_square : Int) (south_square : Int) (inverse : Bool) : (α × α) := Id.run do
  let cap := (Gen.projections.healpix.get_cap (α := α)) x y north_square south_square inverse
  if cap.region = Gen.projections.healpix.Region.Equatorial then
    return (cap.x, cap.y)
  let pole := if cap.region = Gen.projections.healpix.Region.North then north_square else south_square
  let index := if inverse = true then (if cap.region = Gen.projections.healpix.Region.North then ((Gen.projections.healpix.rotate_index (α := α)) (-(cap.cn - pole))) else ((Gen.projections.healpix.rotate_index (α := α)) (cap.cn - pole))) else (if cap.region = Gen.projections.healpix.Region.North then ((Gen.projections.healpix.rotate_index (α := α)) (cap.cn - pole)) else ((Gen.projections.healpix.rotate_index (α := α)) (-(cap.cn - pole))))
  let rot := Rs.idx (Gen.projections.healpix.ROT (α := α) : (Array (Array (Array α)))) index
  let dx := x - cap.x
  let dy := y - cap.y
  let rx := ((Rs.idx (Rs.idx rot (0 : Int)) (0 : Int)) * dx) + ((Rs.idx (Rs.idx rot (0 : Int)) (1 : Int)) * dy)
  let ry := ((Rs.idx (Rs.idx rot (1 : Int)) (0 : Int)) * dx) + ((Rs.idx (Rs.idx rot (1 : Int)) (1 : Int)) * dy)
  let dest := if inverse = true then cap.cn else pole
  let ax := ((-3.0 : α) * (Rs.fracPi4 : α)) + ((Num.ofInt dest : α) * (Rs.fracPi2 : α))
  let ay := if cap.region = Gen.projections.healpix.Region.North then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
  return (rx + ax, ry + ay)

def Gen.projections.healpix.sign {α : Type} [Num α] (v : α) : α :=
  if v > (0.0 : α) then (1.0 : α) else (if v < (0.0 : α) then (-1.0 : α) else (0.0 : α))

def Gen.projections.healpix.healpix_sphere {α : Type} [Num α] (lam : α) (phi : α) : (α × α) := Id.run do
  let phi0 := Num.asin ((2.0 : α) / (3.0 : α))
  if (Num.abs phi) ≤ phi0 then
    return (lam, (((3.0 : α) * (Num.pi : α)) / (8.0 : α)) * (Num.sin phi))
  else
    let sigma := Num.sqrt ((3.0 : α) * ((1.0 : α) - (Num.abs (Num.sin phi))))
    let mut cn := Num.floor ((((2.0 : α) * lam) / (Num.pi : α)) + (2.0 : α))
    if cn ≥ (4.0 : α) then
      cn := (3.0 : α)
    let lamc := ((-3.0 : α) * (Rs.fracPi4 : α)) + ((Rs.fracPi2 : α) * cn)
    return (lamc + ((lam - lamc) * sigma), (((Gen.projections.healpix.sign (α := α)) phi) * (Rs.fracPi4 : α)) * ((2.0 : α) - sigma))

def Gen.projections.healpix.rotate {α : Type} [Num α] (x : α) (y : α) (angle : α) : (α × α) :=
  (let (c, s) := (Num.cos angle, Num.sin angle); ((x * c) - (y * s), (y * c) + (x * s)))

def Gen.projections.healpix.Healpix.forward {α : Type} [Num α] (self : (Gen.projections.healpix.Healpix α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi'1 := Gen.projections.healpix.Healpix.auth_forward (α := α) self phi; let (x, y) := (Gen.projections.healpix.healpix_sphere (α := α)) lam phi'1; let (x'2, y'3) := if self.rhealpix = true then ((Gen.projections.healpix.combine_caps (α := α)) x y self.north_square self.south_square false) else ((Gen.projections.healpix.rotate (α := α)) x y (-self.rot)); .ok (x'2, y'3))

def Gen.projections.healpix.healpix_inverse_sphere {α : Type} [Num α] (x : α) (y : α) : (α × α) := Id.run do
  if (Num.abs y) ≤ (Rs.fracPi4 : α) then
    return (x, Num.asin (((8.0 : α) * y) / ((3.0 : α) * (Num.pi : α))))
  else
    if (Num.abs y) < (Rs.fracPi2 : α) then
      let mut cn := Num.floor ((((2.0 : α) * x) / (Num.pi : α)) + (2.0 : α))
      if cn ≥ (4.0 : α) then
        cn := (3.0 : α)
      let xc := ((-3.0 : α) * (Rs.fracPi4 : α)) + ((Rs.fracPi2 : α) * cn)
      let tau := (2.0 : α) - (((4.0 : α) * (Num.abs y)) / (Num.pi : α))
      return (xc + ((x - xc) / tau), ((Gen.projections.healpix.sign (α := α)) y) * (Num.asin ((1.0 : α) - ((Num.powi tau (2 : Int)) / (3.0 : α)))))
    else
      return (-(Num.pi : α), ((Gen.projections.healpix.sign (α := α)) y) * (Rs.fracPi2 : α))

def Gen.projections.healpix.pnpoly {α : Type} [Num α] (vert : (Array (Array α))) (testx : α) (testy : α) : Bool := Id.run do
  let nvert := Int.ofNat vert.size
  for corner in vert do
    if (Num.eq testx (Rs.idx corner (0 : Int))) ∧ (Num.eq testy (Rs.idx corner (1 : Int))) then
      return true
  let mut counter := (0 : Int)
  let mut p1 := Rs.idx vert (0 : Int)
  for i in Rs.rangeI (1 : Int) nvert do
    let p2 := Rs.idx vert (Int.tmod i nvert)
    if (((testy > (Num.min (Rs.idx p1 (1 : Int)) (Rs.idx p2 (1 : Int)))) ∧ (testy ≤ (Num.max (Rs.idx p1 (1 : Int)) (Rs.idx p2 (1 : Int))))) ∧ (testx ≤ (Num.max (Rs.idx p1 (0 : Int)) (Rs.idx p2 (0 : Int))))) ∧ (¬ Num.eq (Rs.idx p1 (1 : Int)) (Rs.idx p2 (1 : Int))) then
      let xinters := (((testy - (Rs.idx p1 (1 : Int))) * ((Rs.idx p2 (0 : Int)) - (Rs.idx p1 (0 : Int)))) / ((Rs.idx p2 (1 : Int)) - (Rs.idx p1 (1 : Int)))) + (Rs.idx p1 (0 : Int))
      if (Num.eq (Rs.idx p1 (0 : Int)) (Rs.idx p2 (0 : Int))) ∨ (testx ≤ xinters) then
        counter := counter + (1 : Int)
    p1 := p2
  return decide ((Int.tmod counter (2 : Int)) = (1 : Int))

def Gen.projections.healpix.in_image {α : Type} [Num α] (x : α) (y : α) (rhealpix : Bool) (north_square : Int) (south_square : Int) : Bool :=
  if ¬ (rhealpix = true) then (let v := #[#[(-(Num.pi : α)) - (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α)], #[(-3.0 : α) * (Rs.fracPi4 : α), (Rs.fracPi2 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[-(Rs.fracPi2 : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[-(Rs.fracPi4 : α), (Rs.fracPi2 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[(0.0 : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[(Rs.fracPi4 : α), (Rs.fracPi2 : α) + (Gen.projections.healpix.EPS (α := α) : α)],
    #[(Rs.fracPi2 : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[(3.0 : α) * (Rs.fracPi4 : α), (Rs.fracPi2 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[(Num.pi : α) + (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α)], #[(Num.pi : α) + (Gen.projections.healpix.EPS (α := α) : α), -(Rs.fracPi4 : α)], #[(3.0 : α) * (Rs.fracPi4 : α), (-(Rs.fracPi2 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[(Rs.fracPi2 : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)],
    #[(Rs.fracPi4 : α), (-(Rs.fracPi2 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[(0.0 : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[-(Rs.fracPi4 : α), (-(Rs.fracPi2 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[-(Rs.fracPi2 : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[(-3.0 : α) * (Rs.fracPi4 : α), (-(Rs.fracPi2 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[(-(Num.pi : α)) - (Gen.projections.healpix.EPS (α := α) : α), -(Rs.fracPi4 : α)],
    #[(-(Num.pi : α)) - (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α)]]; (Gen.projections.healpix.pnpoly (α := α)) v x y) else (let north := (Num.ofInt north_square : α); let south := (Num.ofInt south_square : α); let v := #[#[(-(Num.pi : α)) - (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + (north * (Rs.fracPi2 : α))) - (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + (north * (Rs.fracPi2 : α))) - (Gen.projections.healpix.EPS (α := α) : α), ((3.0 : α) * (Rs.fracPi4 : α)) + (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + ((north + (1.0 : α)) * (Rs.fracPi2 : α))) + (Gen.projections.healpix.EPS (α := α) : α), ((3.0 : α) * (Rs.fracPi4 : α)) + (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + ((north + (1.0 : α)) * (Rs.fracPi2 : α))) + (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)], #[(Num.pi : α) + (Gen.projections.healpix.EPS (α := α) : α), (Rs.fracPi4 : α) + (Gen.projections.healpix.EPS (α := α) : α)],
    #[(Num.pi : α) + (Gen.projections.healpix.EPS (α := α) : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + ((south + (1.0 : α)) * (Rs.fracPi2 : α))) + (Gen.projections.healpix.EPS (α := α) : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + ((south + (1.0 : α)) * (Rs.fracPi2 : α))) + (Gen.projections.healpix.EPS (α := α) : α), ((-3.0 : α) * (Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + (south * (Rs.fracPi2 : α))) - (Gen.projections.healpix.EPS (α := α) : α), ((-3.0 : α) * (Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[((-(Num.pi : α)) + (south * (Rs.fracPi2 : α))) - (Gen.projections.healpix.EPS (α := α) : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)], #[(-(Num.pi : α)) - (Gen.projections.healpix.EPS (α := α) : α), (-(Rs.fracPi4 : α)) - (Gen.projections.healpix.EPS (α := α) : α)]]; (Gen.projections.healpix.pnpoly (α := α)) v x y)

def Gen.projections.healpix.square {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError Int) := do
  let t'1 ← Gen.engine.Params.integer (α := α) params key
  let value := t'1.getD (0 : Int)
  if (decide ((0 : Int) ≤ value) && decide (value ≤ (3 : Int))) = true then
    return value
  else
    throw (Gen.engine.CreateError.IllegalValue key)

end ProjModel
