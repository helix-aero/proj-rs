-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.search_cache.CRS_CAPACITY {α : Type} [Num α] : Int :=
  (64 : Int)

def Gen.iso19111.search_cache.MAX_ROWS {α : Type} [Num α] : Int :=
  (64 : Int)

def Gen.iso19111.search_cache.ROW_BUDGET {α : Type} [Num α] : Int :=
  Rs.shl (512 : Int) (10 : Int)

structure Gen.iso19111.search_cache.State (α : Type) where
  crs : (Array ((String × String) × (Gen.iso19111.model.Crs α)))
  rows : (Array (String × (Array ((Array String) × (Array (Array (Gen.iso19111.factory.Cell α)))))))
  row_bytes : Int
deriving Inhabited

structure Gen.iso19111.search_cache.Ticket where
  f0 : (Option Int)
deriving Inhabited, Repr, DecidableEq

end ProjModel
