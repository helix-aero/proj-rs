-- Written by formal/extract from src/projections/helmert_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.helmert_batch.s00
import ProjModel.Gen.engine.datum_ops.s00
import ProjModel.Gen.engine.datum_ops.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.Fixed.new {α : Type} [Num α] (shift : (Gen.engine.datum_ops.EpochShift α)) : (Option (Gen.engine.datum_ops.helmert_batch.Fixed α)) := Id.run do
  let Gen.engine.datum_ops.Law.Spatial angles convention ppm dppm rx ry rz drx dry drz px py pz := shift.law
    | return none
  let rates := #[shift.dtx, shift.dty, shift.dtz, dppm, drx, dry, drz]
  if ((rates.any (fun (rate : α) => decide (¬ Num.eq rate (0.0 : α)))) = true) ∨ (¬ ((Num.isFinite shift.t_epoch) = true)) then
    return none
  return some ({ matrix := (Gen.engine.datum_ops.rotation_matrix (α := α)) rx ry rz angles convention, factor := (1.0 : α) + (ppm * (1.0e-6 : α)), translation := #[shift.tx, shift.ty, shift.tz], reference := #[px, py, pz] } : (Gen.engine.datum_ops.helmert_batch.Fixed α))

end ProjModel
