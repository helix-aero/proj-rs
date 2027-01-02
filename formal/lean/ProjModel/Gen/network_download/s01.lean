-- Written by formal/extract from src/network_download.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network_download.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_download.chunk_size {α : Type} [Num α] : Int :=
  ((((Gen.outside.var (α := α)) "PROJ_FULL_FILE_CHUNK_SIZE").toOption.bind (fun (value : String) => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption)).filter (fun (size : Int) => decide (size > (0 : Int)))).getD (Gen.network_download.FULL_FILE_CHUNK_SIZE (α := α) : Int)

end ProjModel
