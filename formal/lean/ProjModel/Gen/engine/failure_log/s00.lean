-- Written by formal/extract from src/projections/failure_log.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.engine.failure_log.Gate where
  | Pass
  | Logged (f0 : String)
  | Silent
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.engine.failure_log.skips_prepare {α : Type} [Num α] (name : String) : Bool :=
  match name with | "unitconvert" | "axisswap" | "pipeline" => true | _ => false

end ProjModel
