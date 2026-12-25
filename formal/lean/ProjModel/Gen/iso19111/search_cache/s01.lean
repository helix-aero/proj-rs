-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[noinline, nospecialize] def Gen.iso19111.search_cache.size_of_rows.hit {α : Type} [Num α] (a0 : (Array (Array (Gen.iso19111.factory.Cell α)))) : Int :=
  dbgTrace "opaque iso19111::search_cache::size_of_rows" fun _ => default
@[implemented_by Gen.iso19111.search_cache.size_of_rows.hit] opaque Gen.iso19111.search_cache.size_of_rows {α : Type} [Num α] (a0 : (Array (Array (Gen.iso19111.factory.Cell α)))) : Int

end ProjModel
