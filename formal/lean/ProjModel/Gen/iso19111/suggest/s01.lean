-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.alternatives.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.suggest.Prepared (α : Type) where
  index : Int
  bounds : (Gen.iso19111.alternatives.Bounds α)
  pseudo_area : α
  accuracy : α
  offshore : Bool
  unknown_area : Bool
  priority : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.suggest.inside {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (x : α) (y : α) : Bool :=
  (((decide (x ≥ bounds.min_x)) && (decide (x ≤ bounds.max_x))) && (decide (y ≥ bounds.min_y))) && (decide (y ≤ bounds.max_y))

end ProjModel
