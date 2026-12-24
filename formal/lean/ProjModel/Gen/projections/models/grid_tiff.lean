-- Written by formal/extract from src/projections/models/grid_tiff.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.grid_tiff.Entry where
  tag : Int
  kind : Int
  n : Int
  raw : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.grid_tiff.Placed (α : Type) where
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
  geographic : Bool
  bottom_up : Bool
deriving Inhabited

def Gen.projections.models.grid_tiff.attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

def Gen.projections.models.grid_tiff.find {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (tag : Int) : (Option Gen.projections.models.grid_tiff.Entry) :=
  entries.find? (fun (entry : Gen.projections.models.grid_tiff.Entry) => decide (entry.tag = tag))

def Gen.projections.models.grid_tiff.entry_u16 {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (tag : Int) : (Option Int) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  if (entry.kind = (3 : Int)) ∧ (entry.n = (1 : Int)) then
    (if 0 ≤ (Rs.bitAnd entry.raw (65535 : Int)) ∧ (Rs.bitAnd entry.raw (65535 : Int)) ≤ (2 ^ 16 - 1) then Except.ok (Rs.bitAnd entry.raw (65535 : Int)) else Except.error ()).toOption
  else
    if (entry.kind = (4 : Int)) ∧ (entry.n = (1 : Int)) then
      (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 16 - 1) then Except.ok entry.raw else Except.error ()).toOption
    else
      none

end ProjModel
