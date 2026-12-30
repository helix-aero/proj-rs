-- Written by formal/extract from src/proj/convert_iter.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.proj.convert_iter.ConvertIter (α : Type) where
  proj : (Gen.proj.Proj α)
  points : (Array (α × α))
  block : (Array (α × α))
  originals : (Array (α × α))
  out : (Array (Except Gen.proj.ProjError (α × α)))
  small : (Array (Option (α × α)))
  small_next : Int
  small_len : Int
deriving Inhabited

@[nospecialize] def Gen.proj.convert_iter.convert_iter {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (points : (Array (α × α))) : (Gen.proj.convert_iter.ConvertIter α) :=
  ({ proj := proj, points := points, block := #[], originals := #[], out := #[], small := Array.replicate (Int.toNat (Gen.proj.SMALL_BATCH (α := α) : Int)) none, small_next := (0 : Int), small_len := (0 : Int) } : (Gen.proj.convert_iter.ConvertIter α))

end ProjModel
