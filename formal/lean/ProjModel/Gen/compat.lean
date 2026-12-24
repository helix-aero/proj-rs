-- Written by formal/extract from src/compat.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.compat.next_up {α : Type} [Num α] (a0 : α) : α

def Gen.compat.next_down {α : Type} [Num α] (x : α) : α :=
  -((Gen.compat.next_up (α := α)) (-x))

end ProjModel
