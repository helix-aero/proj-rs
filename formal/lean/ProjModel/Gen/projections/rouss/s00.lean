-- Written by formal/extract from src/projections/rouss.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.rouss.Mdist (α : Type) where
  es : α
  big_e : α
  coeff : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.rouss.Mdist.forward {α : Type} [Num α] (self : (Gen.projections.rouss.Mdist α)) (phi : α) : α := Id.run do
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

@[nospecialize] def Gen.projections.rouss.Mdist.new {α : Type} [Num α] (es : α) : (Gen.projections.rouss.Mdist α) := Id.run do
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

@[nospecialize] def Gen.projections.rouss.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "rouss" then (some #[]) else none

end ProjModel
