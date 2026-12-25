-- Written by formal/extract from src/iso19111/projfam.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.projfam.Pole where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.projfam.Pole.toIdx : Gen.iso19111.projfam.Pole → Int
  | .North => 0
  | .South => 1

@[nospecialize] def Gen.iso19111.projfam.spherical_method_code {α : Type} [Num α] (proj : String) (inverse_flattening : α) : (Option Int) :=
  (let sphere := decide (Num.eq inverse_flattening (0.0 : α)); match (proj, sphere) with | ("laea", true) => some (1027 : Int) | ("eqc", true) => some (1029 : Int) | _ => none)

end ProjModel
