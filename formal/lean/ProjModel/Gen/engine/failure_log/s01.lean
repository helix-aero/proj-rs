-- Written by formal/extract from src/projections/failure_log.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.failure_log.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.failure_log.gate {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : Gen.engine.failure_log.Gate := Id.run do
  if (Num.abs coord.y) > (Rs.fracPi2 : α) then
    if (Num.eq coord.x (Num.infinity : α)) ∨ (Num.eq coord.y (Num.infinity : α)) then
      return Gen.engine.failure_log.Gate.Silent
    let beyond := if coord.y > (0.0 : α) then (decide ((coord.y - (Rs.fracPi2 : α)) > (Gen.engine.EPS_LAT (α := α) : α))) else (decide ((coord.y - (Rs.fracPi2 : α)) < (-(Gen.engine.EPS_LAT (α := α) : α))))
    if beyond = true then
      return Gen.engine.failure_log.Gate.Logged "Invalid latitude"
  if ((Num.abs coord.x) > (Num.pi : α)) ∧ ((Num.abs coord.x) > (10.0 : α)) then
    return Gen.engine.failure_log.Gate.Logged "Invalid longitude"
  if Num.eq coord.z (Num.infinity : α) then
    return Gen.engine.failure_log.Gate.Silent
  return Gen.engine.failure_log.Gate.Pass

end ProjModel
