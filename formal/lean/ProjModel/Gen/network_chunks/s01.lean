-- Written by formal/extract from src/network_chunks.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.network_chunks.short_reply {α : Type} [Num α] (url : String) (offset : Int) : Gen.network.NetworkError :=
  Gen.network.NetworkError.ReadRange (url ++ ": short range reply at offset " ++ (toString offset))

end ProjModel
