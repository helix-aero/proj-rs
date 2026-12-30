-- Written by formal/extract from src/projections/unit_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.unit_batch.s01
import ProjModel.Gen.projections.unit_batch.s02
import ProjModel.Gen.simd.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.unit_batch.UnitBatch.forward {α : Type} [Num α] (self : (Gen.projections.unit_batch.UnitBatch α)) (lon_rad : (Array α)) (lat_rad : (Array α)) (east : (Array α)) (north : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut east := east
  let mut north := north
  let (t'2, t'3) := Gen.simd.run (α := α) (Gen.projections.unit_batch.Forward.toLanes (α := α) (Gen.projections.unit_batch.Forward.mk self.f0 self.f1)) lon_rad lat_rad east north
  east := t'2
  north := t'3
  return (east, north)

@[nospecialize] def Gen.projections.unit_batch.UnitBatch.inverse {α : Type} [Num α] (self : (Gen.projections.unit_batch.UnitBatch α)) (east : (Array α)) (north : (Array α)) (lon_deg : (Array α)) (lat_deg : (Array α)) : ((Array α) × (Array α)) := Id.run do
  let mut lon_deg := lon_deg
  let mut lat_deg := lat_deg
  let (t'2, t'3) := Gen.simd.run (α := α) (Gen.projections.unit_batch.Inverse.toLanes (α := α) (Gen.projections.unit_batch.Inverse.mk self.f0 self.f1)) east north lon_deg lat_deg
  lon_deg := t'2
  lat_deg := t'3
  return (lon_deg, lat_deg)

@[nospecialize] def Gen.projections.unit_batch.UnitBatch.toProjectedBatch {α : Type} [Num α] (self : (Gen.projections.unit_batch.UnitBatch α)) : (Gen.engine.ProjectedBatch α) :=
  let base : (Gen.engine.ProjectedBatch α) := { (default : (Gen.engine.ProjectedBatch α)) with forward := Gen.projections.unit_batch.UnitBatch.forward (α := α) self, inverse := Gen.projections.unit_batch.UnitBatch.inverse (α := α) self }
  base

end ProjModel
