-- Written by formal/extract from src/projections/ccon.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.ccon.s00
import ProjModel.Gen.projections.ccon.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ccon.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ccon" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  if (Num.abs phi1) < (Gen.projections.ccon.EPS10 (α := α) : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let sin_phi1 := Num.sin phi1
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.ccon.Ccon.toKernel (α := α) ({ phi1 := phi1, cot_phi1 := (Num.cos phi1) / sin_phi1, sin_phi1 := sin_phi1 } : (Gen.projections.ccon.Ccon α))))

end ProjModel
