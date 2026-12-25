-- Written by formal/extract from src/projections/tiff_codec/packbits.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tiff_codec.packbits.decode {α : Type} [Num α] (input : (Array Int)) (expected : Int) : (Except Unit (Array Int)) := do
  let mut out : (Array Int) := #[]
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Int.ofNat out.size) < expected) then break
    let t'1 ← Rs.okOr (Rs.getO input index) ()
    let header := t'1
    index := index + (1 : Int)
    let room := expected - (Int.ofNat out.size)
    let t'2 := header
    let part__3 := t'2
    if ((0 : Int) ≤ part__3 ∧ part__3 ≤ (127 : Int)) then
      let count := header + (1 : Int)
      let t'4 ← Rs.okOr (if index ≤ (index + count) ∧ (index + count) ≤ Int.ofNat input.size then some (Rs.slice input index (index + count)) else none) ()
      let literal := t'4
      out := out ++ (Rs.slice literal (0 : Int) (Rs.imin count room))
      index := index + count
    else
      match t'2 with
      | 128 =>
        pure ()
      | _ =>
        let count := (257 : Int) - header
        let t'7 ← Rs.okOr (Rs.getO input index) ()
        let byte := t'7
        index := index + (1 : Int)
        out := Rs.slice out 0 ((Int.ofNat out.size) + (Rs.imin count room)) ++ Array.replicate (((Int.ofNat out.size) + (Rs.imin count room)).toNat - out.size) byte
  return out

end ProjModel
