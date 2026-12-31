-- Written by formal/extract from src/tmerc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.tmerc.batch.s01
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.Tmerc.toKernel {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.tmerc.Tmerc.Kernel_forward (α := α) self, inverse := Gen.tmerc.Tmerc.Kernel_inverse (α := α) self, gpu_kernel := Gen.tmerc.Tmerc.gpu_kernel (α := α) self }
  base

@[nospecialize] def Gen.tmerc.Tmerc.inverse_batch {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let kernel := Gen.tmerc.batch.Inverse.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat east.size) do
    let (first, second) := Gen.tmerc.batch.Inverse.point (α := α) kernel (Rs.idx east slot) (Rs.idx north slot)
    lon_deg := Rs.setIdx lon_deg slot first
    lat_deg := Rs.setIdx lat_deg slot second
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.tmerc.Tmerc.forward_rad_batch {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let kernel := Gen.tmerc.batch.ForwardRad.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat lon_rad.size) do
    let (first, second) := Gen.tmerc.batch.ForwardRad.point (α := α) kernel (Rs.idx lon_rad slot) (Rs.idx lat_rad slot)
    east := Rs.setIdx east slot first
    north := Rs.setIdx north slot second
  return (east, north)

end ProjModel
