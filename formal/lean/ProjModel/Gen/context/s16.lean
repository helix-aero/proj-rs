-- Written by formal/extract from src/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.context.s04
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.context.Context.create_from_user_input {α : Type} [Num α] (self : Gen.context.Context) (text : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Gen.context.Context.database (α := α) self
  let db := t'1
  (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) text db self.settings.init_rules

end ProjModel
