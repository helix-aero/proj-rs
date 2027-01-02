-- Written by formal/extract from src/merc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.merc.batch.s01
import ProjModel.Gen.merc.s00
import ProjModel.Gen.merc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.Mercator.toKernel {α : Type} [Num α] (self : (Gen.merc.Mercator α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.merc.Mercator.Kernel_forward (α := α) self, inverse := Gen.merc.Mercator.Kernel_inverse (α := α) self, gpu_kernel := Gen.merc.Mercator.gpu_kernel (α := α) self }
  base

@[nospecialize] def Gen.merc.Mercator.forward_batch {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lon_deg : (Array α)) (lat_deg : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let kernel := Gen.merc.batch.Forward.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat lon_deg.size) do
    let (first, second) := Gen.merc.batch.Forward.point (α := α) kernel (Rs.idx lon_deg slot) (Rs.idx lat_deg slot)
    east := Rs.setIdx east slot first
    north := Rs.setIdx north slot second
  return (east, north)

@[nospecialize] def Gen.merc.Mercator.inverse_batch {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let kernel := Gen.merc.batch.Inverse.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat east.size) do
    let (first, second) := Gen.merc.batch.Inverse.point (α := α) kernel (Rs.idx east slot) (Rs.idx north slot)
    lon_deg := Rs.setIdx lon_deg slot first
    lat_deg := Rs.setIdx lat_deg slot second
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.merc.Mercator.forward_rad_batch {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let kernel := Gen.merc.batch.ForwardRad.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat lon_rad.size) do
    let (first, second) := Gen.merc.batch.ForwardRad.point (α := α) kernel (Rs.idx lon_rad slot) (Rs.idx lat_rad slot)
    east := Rs.setIdx east slot first
    north := Rs.setIdx north slot second
  return (east, north)

@[nospecialize] def Gen.merc.Mercator.inverse_unit_batch {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (x : (Array α)) (y : (Array α)) (lam : (Array α)) (phi : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lam := lam
  let mut phi := phi
  let kernel := Gen.merc.batch.InverseUnit.mk self
  for slot in Rs.rangeI (0 : Int) (Int.ofNat x.size) do
    let (first, second) := Gen.merc.batch.InverseUnit.point (α := α) kernel (Rs.idx x slot) (Rs.idx y slot)
    lam := Rs.setIdx lam slot first
    phi := Rs.setIdx phi slot second
  return (lam, phi)

end ProjModel
