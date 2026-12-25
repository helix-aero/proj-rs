-- Written by formal/extract from src/network.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network.fetch_missing {α : Type} [Num α] (name : String) : (Option (Array Int)) := do
  let t'1 ← (Gen.network.decide_download (α := α)) name
  let download := t'1
  let t'2 ← Gen.network.GridContext.reading_callbacks (α := α) (Gen.network.context (α := α))
  (Gen.network.fetch_with_callbacks (α := α)) t'2 download.url

end ProjModel
