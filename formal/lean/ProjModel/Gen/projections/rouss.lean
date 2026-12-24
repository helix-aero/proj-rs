-- Written by formal/extract from src/projections/rouss.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.rouss.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "rouss" then (some #[]) else none

structure Gen.projections.rouss.Mdist (α : Type) where
  es : α
  big_e : α
  coeff : (Array α)
deriving Inhabited

def Gen.projections.rouss.Mdist.forward {α : Type} [Num α] (self : (Gen.projections.rouss.Mdist α)) (phi : α) : α := Id.run do
  let sine := Num.sin phi
  let cosine := Num.cos phi
  let product := sine * cosine
  let sine2 := sine * sine
  let direct := (phi * self.big_e) - ((self.es * product) / (Num.sqrt ((1.0 : α) - (self.es * sine2))))
  let mut index := (Int.ofNat self.coeff.size) - (1 : Int)
  let mut sum := Rs.idx self.coeff index
  for _ in [0:Rs.loopFuel] do
    if ¬ (index > (0 : Int)) then break
    index := index - (1 : Int)
    sum := (Rs.idx self.coeff index) + (sine2 * sum)
  return direct + (product * sum)

def Gen.projections.rouss.Mdist.inverse {α : Type} [Num α] (self : (Gen.projections.rouss.Mdist α)) (distance : α) : (Except Gen.engine.TransformError α) := do
  let scale := (1.0 : α) / ((1.0 : α) - self.es)
  let mut phi := distance
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let sine := Num.sin phi
    let t := (1.0 : α) - ((self.es * sine) * sine)
    let delta := (((Gen.projections.rouss.Mdist.forward (α := α) self phi) - distance) * (t * (Num.sqrt t))) * scale
    phi := phi - delta
    if (Num.abs delta) < (1.0e-14 : α) then
      return phi
  throw Gen.engine.TransformError.OutsideDomain

def Gen.projections.rouss.Mdist.new {α : Type} [Num α] (es : α) : (Gen.projections.rouss.Mdist α) := Id.run do
  let MAX : Int := (20 : Int)
  let mut series := Array.replicate (Int.toNat MAX) (0.0 : α)
  series := Rs.setIdx series (0 : Int) (1.0 : α)
  let mut ens := es
  let mut numf := (1.0 : α)
  let mut twon1 := (1.0 : α)
  let mut denfi := (1.0 : α)
  let mut denf := (1.0 : α)
  let mut twon := (4.0 : α)
  let mut accumulated := (1.0 : α)
  let mut previous := (1.0 : α)
  let mut terms := (1 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (terms < MAX) then break
    numf := numf * (twon1 * twon1)
    let denominator := ((twon * denf) * denf) * twon1
    series := Rs.setIdx series terms ((numf / denominator) * ens)
    accumulated := accumulated - (Rs.idx series terms)
    ens := ens * es
    twon := twon * (4.0 : α)
    denfi := denfi + (1.0 : α)
    denf := denf * denfi
    twon1 := twon1 + (2.0 : α)
    if Num.eq accumulated previous then
      break
    previous := accumulated
    terms := terms + (1 : Int)
  let mut coeff := Array.replicate (Int.toNat terms) (0.0 : α)
  let mut running := (1.0 : α) - accumulated
  coeff := Rs.setIdx coeff (0 : Int) running
  let mut num := (1.0 : α)
  let mut den := (1.0 : α)
  let mut num_step := (2.0 : α)
  let mut den_step := (3.0 : α)
  for index in Rs.rangeI (1 : Int) terms do
    running := running - (Rs.idx series index)
    num := num * num_step
    den := den * den_step
    coeff := Rs.setIdx coeff index ((running * num) / den)
    num_step := num_step + (2.0 : α)
    den_step := den_step + (2.0 : α)
  return ({ es := es, big_e := accumulated, coeff := coeff } : (Gen.projections.rouss.Mdist α))

structure Gen.projections.rouss.Rouss (α : Type) where
  s0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  b1 : α
  b2 : α
  b3 : α
  b4 : α
  b5 : α
  b6 : α
  b7 : α
  b8 : α
  c1 : α
  c2 : α
  c3 : α
  c4 : α
  c5 : α
  c6 : α
  c7 : α
  c8 : α
  d1 : α
  d2 : α
  d3 : α
  d4 : α
  d5 : α
  d6 : α
  d7 : α
  d8 : α
  d9 : α
  d10 : α
  d11 : α
  es : α
  k0 : α
  meridian : (Gen.projections.rouss.Mdist α)
deriving Inhabited

def Gen.projections.rouss.Rouss.forward {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (cp, sp) := (Num.cos phi, Num.sin phi); let s := (Gen.projections.rouss.Mdist.forward (α := α) self.meridian phi) - self.s0; let s2 := s * s; let al := (lam * cp) / (Num.sqrt ((1.0 : α) - ((self.es * sp) * sp))); let al2 := al * al; let x := (self.k0 * al) * (((1.0 : α) + (s2 * (self.a1 + (s2 * self.a4)))) - (al2 * (((self.a2 + (s * self.a3)) + (s2 * self.a5)) + (al2 * self.a6)))); let y := self.k0 * ((al2 * (self.b1 + (al2 * self.b4))) + (s * ((((1.0 : α) + (al2 * (self.b3 - (al2 * self.b6)))) + (s2 * (self.b2 + (s2 * self.b8)))) + ((s * al2) * (self.b5 + (s * self.b7)))))); .ok (x, y))

def Gen.projections.rouss.Rouss.inverse {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.k0
  let y'2 := y / self.k0
  let x2 := x'1 * x'1
  let y2 := y'2 * y'2
  let al := x'1 * ((((1.0 : α) - (self.c1 * y2)) + (x2 * ((((self.c2 + (self.c3 * y'2)) - (self.c4 * x2)) + (self.c5 * y2)) - ((self.c7 * x2) * y'2)))) + (y2 * ((self.c6 * y2) - ((self.c8 * x2) * y'2))))
  let s := (self.s0 + (y'2 * ((1.0 : α) + (y2 * ((-self.d2) + (self.d8 * y2)))))) + (x2 * (((-self.d1) + (y'2 * ((-self.d3) + (y'2 * ((-self.d5) + (y'2 * ((-self.d7) + (y'2 * self.d11)))))))) + (x2 * ((self.d4 + (y'2 * (self.d6 + (y'2 * self.d10)))) - (x2 * self.d9)))))
  let t'3 ← Gen.projections.rouss.Mdist.inverse (α := α) self.meridian s
  let phi := t'3
  let sin_phi := Num.sin phi
  let lam := (al * (Num.sqrt ((1.0 : α) - ((self.es * sin_phi) * sin_phi)))) / (Num.cos phi)
  return (lam, phi)

def Gen.projections.rouss.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "rouss" then
    return none
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let meridian := (Gen.projections.rouss.Mdist.new (α := α)) es
  let sin0 := Num.sin frame.phi0
  let s0 := Gen.projections.rouss.Mdist.forward (α := α) meridian frame.phi0
  let es2 := (es * sin0) * sin0
  let t := (1.0 : α) - es2
  let n0 := (1.0 : α) / (Num.sqrt t)
  let r2 := (t * t) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
  let r4 := r2 * r2
  let tan0 := Num.tan frame.phi0
  let t2 := tan0 * tan0
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.rouss.Rouss.forward (α := α) ({ s0 := s0, a1 := r2 / (4.0 : α), a2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), a3 := ((r2 * tan0) * ((1.0 : α) + ((4.0 : α) * t2))) / ((12.0 : α) * n0), a4 := r4 / (24.0 : α), a5 := (r4 * ((-1.0 : α) + (t2 * ((11.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), a6 := (r4 * ((-2.0 : α) + (t2 * ((11.0 : α) - ((2.0 : α) * t2))))) / (240.0 : α), b1 := tan0 / ((2.0 : α) * n0), b2 := r2 / (12.0 : α), b3 := (r2 * (((1.0 : α) + ((2.0 : α) * t2)) - ((2.0 : α) * es2))) / (4.0 : α), b4 := ((r2 * tan0) * ((2.0 : α) - t2)) / ((24.0 : α) * n0), b5 := ((r2 * tan0) * ((5.0 : α) + ((4.0 : α) * t2))) / ((8.0 : α) * n0), b6 := (r4 * ((-2.0 : α) + (t2 * ((-5.0 : α) + ((6.0 : α) * t2))))) / (48.0 : α), b7 := (r4 * ((5.0 : α) + (t2 * ((19.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), b8 := r4 / (120.0 : α), c1 := r2 / (4.0 : α), c2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), c3 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((3.0 : α) * n0), c4 := (r4 * ((-3.0 : α) + (t2 * ((34.0 : α) + ((22.0 : α) * t2))))) / (240.0 : α), c5 := (r4 * ((4.0 : α) + (t2 * ((13.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), c6 := r4 / (16.0 : α), c7 := ((r4 * tan0) * ((11.0 : α) + (t2 * ((33.0 : α) + (t2 * (16.0 : α)))))) / ((48.0 : α) * n0), c8 := ((r4 * tan0) * ((1.0 : α) + (t2 * (4.0 : α)))) / ((36.0 : α) * n0), d1 := tan0 / ((2.0 : α) * n0), d2 := r2 / (12.0 : α), d3 := (r2 * ((((2.0 : α) * t2) + (1.0 : α)) - ((2.0 : α) * es2))) / (4.0 : α), d4 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((8.0 : α) * n0), d5 := ((r2 * tan0) * ((1.0 : α) + (t2 * (2.0 : α)))) / ((4.0 : α) * n0), d6 := (r4 * ((1.0 : α) + (t2 * ((6.0 : α) + (t2 * (6.0 : α)))))) / (16.0 : α), d7 := ((r4 * t2) * ((3.0 : α) + (t2 * (4.0 : α)))) / (8.0 : α), d8 := r4 / (80.0 : α), d9 := ((r4 * tan0) * ((-21.0 : α) + (t2 * ((178.0 : α) - (t2 * (26.0 : α)))))) / (720.0 : α), d10 := ((r4 * tan0) * ((29.0 : α) + (t2 * ((86.0 : α) + (t2 * (48.0 : α)))))) / ((96.0 : α) * n0), d11 := ((r4 * tan0) * ((37.0 : α) + (t2 * (44.0 : α)))) / ((96.0 : α) * n0), es := es, k0 := frame.k0, meridian := meridian } : (Gen.projections.rouss.Rouss α))) (Gen.projections.rouss.Rouss.inverse (α := α) ({ s0 := s0, a1 := r2 / (4.0 : α), a2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), a3 := ((r2 * tan0) * ((1.0 : α) + ((4.0 : α) * t2))) / ((12.0 : α) * n0), a4 := r4 / (24.0 : α), a5 := (r4 * ((-1.0 : α) + (t2 * ((11.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), a6 := (r4 * ((-2.0 : α) + (t2 * ((11.0 : α) - ((2.0 : α) * t2))))) / (240.0 : α), b1 := tan0 / ((2.0 : α) * n0), b2 := r2 / (12.0 : α), b3 := (r2 * (((1.0 : α) + ((2.0 : α) * t2)) - ((2.0 : α) * es2))) / (4.0 : α), b4 := ((r2 * tan0) * ((2.0 : α) - t2)) / ((24.0 : α) * n0), b5 := ((r2 * tan0) * ((5.0 : α) + ((4.0 : α) * t2))) / ((8.0 : α) * n0), b6 := (r4 * ((-2.0 : α) + (t2 * ((-5.0 : α) + ((6.0 : α) * t2))))) / (48.0 : α), b7 := (r4 * ((5.0 : α) + (t2 * ((19.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), b8 := r4 / (120.0 : α), c1 := r2 / (4.0 : α), c2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), c3 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((3.0 : α) * n0), c4 := (r4 * ((-3.0 : α) + (t2 * ((34.0 : α) + ((22.0 : α) * t2))))) / (240.0 : α), c5 := (r4 * ((4.0 : α) + (t2 * ((13.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), c6 := r4 / (16.0 : α), c7 := ((r4 * tan0) * ((11.0 : α) + (t2 * ((33.0 : α) + (t2 * (16.0 : α)))))) / ((48.0 : α) * n0), c8 := ((r4 * tan0) * ((1.0 : α) + (t2 * (4.0 : α)))) / ((36.0 : α) * n0), d1 := tan0 / ((2.0 : α) * n0), d2 := r2 / (12.0 : α), d3 := (r2 * ((((2.0 : α) * t2) + (1.0 : α)) - ((2.0 : α) * es2))) / (4.0 : α), d4 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((8.0 : α) * n0), d5 := ((r2 * tan0) * ((1.0 : α) + (t2 * (2.0 : α)))) / ((4.0 : α) * n0), d6 := (r4 * ((1.0 : α) + (t2 * ((6.0 : α) + (t2 * (6.0 : α)))))) / (16.0 : α), d7 := ((r4 * t2) * ((3.0 : α) + (t2 * (4.0 : α)))) / (8.0 : α), d8 := r4 / (80.0 : α), d9 := ((r4 * tan0) * ((-21.0 : α) + (t2 * ((178.0 : α) - (t2 * (26.0 : α)))))) / (720.0 : α), d10 := ((r4 * tan0) * ((29.0 : α) + (t2 * ((86.0 : α) + (t2 * (48.0 : α)))))) / ((96.0 : α) * n0), d11 := ((r4 * tan0) * ((37.0 : α) + (t2 * (44.0 : α)))) / ((96.0 : α) * n0), es := es, k0 := frame.k0, meridian := meridian } : (Gen.projections.rouss.Rouss α))))

end ProjModel
