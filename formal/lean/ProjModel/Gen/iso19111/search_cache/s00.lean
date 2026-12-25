-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.search_cache.OFF {α : Type} [Num α] : Bool :=
  false

structure Gen.iso19111.search_cache.Ticket where
  f0 : (Option Int)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.search_cache.CRS_CAPACITY {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.iso19111.search_cache.MAX_ROWS {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.iso19111.search_cache.ROW_BUDGET {α : Type} [Num α] : Int :=
  Rs.shl (512 : Int) (10 : Int)

end ProjModel
