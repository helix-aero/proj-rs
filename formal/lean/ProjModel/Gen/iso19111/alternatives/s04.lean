-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.alternatives.log_failure {α : Type} [Num α] (operation : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Array Gen.iso19111.alternatives.LogLine) := Id.run do
  let mut log := log
  match Gen.engine.Operation.failure_message (α := α) operation coord way with
  | some text =>
    log := log.push ((Gen.iso19111.alternatives.LogLine.error (α := α)) text)
  | _ =>
    pure ()
  return log

end ProjModel
