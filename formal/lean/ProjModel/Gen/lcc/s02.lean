-- Written by formal/extract from src/lcc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.lcc.batch.s01
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.lcc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.Lcc.toKernel {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.lcc.Lcc.Kernel_forward (α := α) self, inverse := Gen.lcc.Lcc.Kernel_inverse (α := α) self, gpu_kernel := Gen.lcc.Lcc.gpu_kernel (α := α) self }
  base

@[nospecialize] def Gen.lcc.Lcc.forward_batch {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (lon_deg : (Array α)) (lat_deg : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let kernel := Gen.lcc.batch.Forward.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat lon_deg.size) do
    let (first, second) := Gen.lcc.batch.Forward.point (α := α) kernel (Rs.idx lon_deg slot) (Rs.idx lat_deg slot)
    east := Rs.setIdx east slot first
    north := Rs.setIdx north slot second
  return (east, north)

@[nospecialize] def Gen.lcc.Lcc.inverse_batch {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let kernel := Gen.lcc.batch.Inverse.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat east.size) do
    let (first, second) := Gen.lcc.batch.Inverse.point (α := α) kernel (Rs.idx east slot) (Rs.idx north slot)
    lon_deg := Rs.setIdx lon_deg slot first
    lat_deg := Rs.setIdx lat_deg slot second
  return (lon_deg, lat_deg)

end ProjModel
