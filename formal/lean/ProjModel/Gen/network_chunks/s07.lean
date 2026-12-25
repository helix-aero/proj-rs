-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s06
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_chunks.callback_file {α : Type} [Num α] (name : String) : (Option (Gen.network_chunks.RemoteFile α)) := do
  let t'1 ← Gen.network.GridContext.reading_callbacks (α := α) (Gen.network.context (α := α))
  let callbacks := t'1
  let t'2 ← (Gen.network.decide_download (α := α)) name
  let download := t'2
  some ((Gen.network_chunks.RemoteFile.new (α := α)) download.url callbacks)

end ProjModel
