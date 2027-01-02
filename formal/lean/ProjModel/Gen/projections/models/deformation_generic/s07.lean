-- Written by formal/extract from src/projections/models/deformation_generic.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.public'.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation_generic.velocity_bands {α : Type} [Num α] (grid : (Gen.projections.gridshift.public'.Grid α)) : (Except Gen.engine.TransformError (Int × Int × Int)) := do
  let (east, north, up) := ((0 : Int), (1 : Int), (2 : Int))
  let mut east := east
  let mut north := north
  let mut up := up
  for sample in Rs.rangeI (0 : Int) (Gen.projections.gridshift.public'.Grid.samples_per_pixel (α := α) grid) do
    match Gen.projections.gridshift.public'.Grid.description (α := α) grid sample with
    | "east_velocity" =>
      east := sample
    | "north_velocity" =>
      north := sample
    | "up_velocity" =>
      up := sample
    | _ =>
      pure ()
  let unit := Gen.projections.gridshift.public'.Grid.unit (α := α) grid east
  if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "millimetres per year") then
    throw Gen.engine.TransformError.OutsideDomain
  return (east, north, up)

end ProjModel
