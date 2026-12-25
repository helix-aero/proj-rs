-- Written by formal/extract from src/projections/misc.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.misc.August where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Boggs where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Denoy where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Larr where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Lask where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Nell where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Putp2 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.misc.Wag7 where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.misc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "august" | "boggs" | "denoy" | "larr" | "lask" | "nell" | "putp2" | "wag7" => some #[] | _ => none

end ProjModel
