-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.search_cache

def CRS_CAPACITY {α : Type} [Num α] : Int :=
  (64 : Int)

def MAX_ROWS {α : Type} [Num α] : Int :=
  (64 : Int)

def ROW_BUDGET {α : Type} [Num α] : Int :=
  Rs.shl (512 : Int) (10 : Int)

structure Ticket where
  f0 : (Option Int)
deriving Inhabited, Repr, DecidableEq

end Gen.iso19111.search_cache

end ProjModel
