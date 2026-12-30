-- Written by formal/extract from src/tmerc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.simd.s02
import ProjModel.Gen.tmerc.batch.s01
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.Tmerc.forward_batch {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lon_deg : (Array α)) (lat_deg : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let n := Int.ofNat lon_deg.size
  if (Gen.simd.has_lanes (α := α)) = true then
    let kernel := Gen.tmerc.batch.Forward.mk self
    for slot in Rs.rangeI (0 : Int) (Int.ofNat lon_deg.size) do
      let (first, second) := Gen.tmerc.batch.Forward.point (α := α) kernel (Rs.idx lon_deg slot) (Rs.idx lat_deg slot)
      east := Rs.setIdx east slot first
      north := Rs.setIdx north slot second
    return (east, north)
  let (t'2, t'3) := Gen.tmerc.Tmerc.forward_batch_portable (α := α) self lon_deg lat_deg east north
  east := t'2
  north := t'3
  return (east, north)

end ProjModel
