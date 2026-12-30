-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.crs.s18
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.CrsPipeline.create {α : Type} [Num α] (source : String) (target : String) : (Except Gen.engine.CreateError (Gen.engine.CrsPipeline α)) := do
  let t'1 ← (Gen.crs.epsg_pipeline (α := α)) source target
  let (definition, lat_or_northing_first) := t'1
  let t'2 ← (Gen.engine.Operation.create (α := α)) definition
  let operation := t'2
  return ({ operation := operation, lat_or_northing_first := lat_or_northing_first } : (Gen.engine.CrsPipeline α))

end ProjModel
