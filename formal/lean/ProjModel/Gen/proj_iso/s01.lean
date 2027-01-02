-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.height_axis
import ProjModel.Gen.proj_iso.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_iso.Side.in_pipeline_order {α : Type} [Num α] (self : Gen.proj_iso.Side) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  (let z := Gen.height_axis.HeightAxis.apply (α := α) self.height coord.z; match self.lead with | Gen.proj_iso.Lead.LatOrNorthing => ({ x := coord.y, y := coord.x, z := z, t := coord.t } : (Gen.engine.Coord α)) | Gen.proj_iso.Lead.LonOrEasting => ({ coord with z := z } : (Gen.engine.Coord α)))

end ProjModel
