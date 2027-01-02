-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_cache.s00
import ProjModel.Gen.network_chunks.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.network_chunks.Validators.from_FileProperties {α : Type} [Num α] (props : Gen.network_cache.FileProperties) : Gen.network_chunks.Validators :=
  ({ size := props.size, last_modified := props.last_modified, etag := props.etag } : Gen.network_chunks.Validators)

@[nospecialize] def Gen.network_chunks.short_reply {α : Type} [Num α] (url : String) (offset : Int) : Gen.network.NetworkError :=
  Gen.network.NetworkError.ReadRange (url ++ ": short range reply at offset " ++ (toString offset))

end ProjModel
