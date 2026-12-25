-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.stored_accuracy {α : Type} [Num α] (accuracy : α) : α :=
  (let fifteen := Num.expo 14 accuracy; let text := if (Rs.contains fifteen (Rs.pStr "9999999999")) = true then (Num.expo 13 accuracy) else fifteen; (Rs.parseF text : Except Unit α).toOption.getD accuracy)

@[nospecialize] def Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

@[nospecialize] def Gen.iso19111.compound.improves {α : Type} [Num α] (accuracy : α) (steps : Int) (best : (α × Int)) : Bool :=
  (decide (accuracy ≥ (0.0 : α))) && (((decide (best.1 < (0.0 : α))) || (decide (accuracy < best.1))) || ((decide (Num.eq accuracy best.1)) && (decide (steps < best.2))))

@[nospecialize] def Gen.iso19111.compound.BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

inductive Gen.iso19111.compound.EndOfStep where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.compound.EndOfStep.toIdx : Gen.iso19111.compound.EndOfStep → Int
  | .Source => 0
  | .Target => 1

@[nospecialize] def Gen.iso19111.compound.normalize_2d_3d_in_name {α : Type} [Num α] (name : String) : String :=
  #[" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"].foldl (fun (out : String) (pattern : String) => Rs.replace out (Rs.pStr pattern) "") name

@[nospecialize] def Gen.iso19111.compound.vertical_metre_name {α : Type} [Num α] (name : String) : String := Id.run do
  if name.isEmpty = true then
    return "unnamed"
  let mut ret := name
  let mut have_original_unit := false
  if (Rs.endsWith ret (Rs.pChar ')')) = true then
    match Rs.rfind ret (Rs.pStr " (") with
    | some pos =>
      have_original_unit := true
      ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    | _ =>
      pure ()
  match Rs.rfind ret (Rs.pStr " depth") with
  | some pos =>
    ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    ret := ret ++ " height"
  | _ =>
    pure ()
  if ¬ (have_original_unit = true) then
    ret := ret ++ " (metre)"
  return ret

end ProjModel
