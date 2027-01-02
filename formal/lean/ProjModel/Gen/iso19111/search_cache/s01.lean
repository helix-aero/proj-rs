-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.search_cache.size_of_rows {α : Type} [Num α] (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) : Int := Id.run do
  let mut total := (0 : Int)
  for row in rows do
    total := total + (24 : Int)
    for cell in row do
      total := total + ((24 : Int) + (match cell with | Gen.iso19111.factory.Cell.Text text => Rs.slen text | _ => (0 : Int)))
  return total

end ProjModel
