-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.only_best_default {α : Type} [Num α] : Gen.iso19111.select.OnlyBest :=
  match (Gen.network.GridContext.load (α := α)).only_best_default with | some true => Gen.iso19111.select.OnlyBest.On | some false => Gen.iso19111.select.OnlyBest.Discard | none => Gen.iso19111.select.OnlyBest.Unset

end ProjModel
