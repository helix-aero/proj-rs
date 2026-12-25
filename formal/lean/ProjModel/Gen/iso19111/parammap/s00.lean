-- Written by formal/extract from src/iso19111/parammap.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.parammap.canonical_name {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '{') ∨ (ch = '}'))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

end ProjModel
