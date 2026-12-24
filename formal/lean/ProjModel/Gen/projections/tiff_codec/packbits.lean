-- Written by formal/extract from src/projections/tiff_codec/packbits.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.tiff_codec.packbits

def decode {α : Type} [Num α] (input : (Array Int)) (expected : Int) : (Except Unit (Array Int)) := do
  let mut out := #[]
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Int.ofNat out.size) < expected) then break
    let t'1 ← Rs.okOr (Rs.getO input index) ()
    let header := t'1
    index := index + (1 : Int)
    let room := expected - (Int.ofNat out.size)
    let t'2 := header
    if (0 : Int) ≤ t'2 ∧ t'2 ≤ (127 : Int) then
      let count := header + (1 : Int)
      let t'3 ← Rs.okOr (if index ≤ (index + count) ∧ (index + count) ≤ Int.ofNat input.size then some (Rs.slice input index (index + count)) else none) ()
      let literal := t'3
      out := out ++ (Rs.slice literal (0 : Int) (Rs.imin count room))
      index := index + count
    else
      if t'2 = (128 : Int) then
        pure ()
      else
        let count := (257 : Int) - header
        let t'4 ← Rs.okOr (Rs.getO input index) ()
        let byte := t'4
        index := index + (1 : Int)
        out := Rs.slice out 0 ((Int.ofNat out.size) + (Rs.imin count room)) ++ Array.replicate (((Int.ofNat out.size) + (Rs.imin count room)).toNat - out.size) byte
  return out

end Gen.projections.tiff_codec.packbits

end ProjModel
