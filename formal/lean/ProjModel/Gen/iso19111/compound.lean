-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.compound

def BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

inductive EndOfStep where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def EndOfStep.toIdx : EndOfStep → Int
  | .Source => 0
  | .Target => 1

def NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

def ballpark_scale {α : Type} [Num α] (src : (Gen.iso19111.model.Axis α)) (dst : (Option (Gen.iso19111.model.Axis α))) : (Option α) := Id.run do
  let conv_src := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src)
  let conv_dst := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) dst).getD (1.0 : α)
  if Num.eq conv_dst (0.0 : α) then
    return none
  let dst_up := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) dst).getD true
  let dst_down := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "down")) dst).getD false
  let src_up := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "up")
  let src_down := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "down")
  let reversal := (src_up && dst_down) || (src_down && dst_up)
  let factor := conv_src / conv_dst
  return some (if reversal = true then (-factor) else factor)

def improves {α : Type} [Num α] (accuracy : α) (steps : Int) (best : (α × Int)) : Bool :=
  (decide (accuracy ≥ (0.0 : α))) && (((decide (best.1 < (0.0 : α))) || (decide (accuracy < best.1))) || ((decide (Num.eq accuracy best.1)) && (decide (steps < best.2))))

def normalize_2d_3d_in_name {α : Type} [Num α] (name : String) : String :=
  #[" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"].foldl (fun (out : String) (pattern : String) => Rs.replace out (Rs.pStr pattern) "") name

def stored_accuracy {α : Type} [Num α] (accuracy : α) : α :=
  (let fifteen := "{accuracy:.14e}"; let text := if (Rs.contains fifteen (Rs.pStr "9999999999")) = true then "{accuracy:.13e}" else fifteen; (Rs.parseF text : Except Unit α).toOption.getD accuracy)

def vertical_metre_name {α : Type} [Num α] (name : String) : String := Id.run do
  if name.isEmpty = true then
    return "unnamed"
  let mut ret := name
  let mut have_original_unit := false
  if ((Rs.endsWith ret (Rs.pChar ')')) = true) then
    match Rs.rfind ret (Rs.pStr " (") with
    | .some pos =>
      have_original_unit := true
      ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    | _ =>
      pure ()
  match Rs.rfind ret (Rs.pStr " depth") with
  | .some pos =>
    ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    ret := ret ++ " height"
  | _ =>
    pure ()
  if ¬ (have_original_unit = true) then
    ret := ret ++ " (metre)"
  return ret

end Gen.iso19111.compound

end ProjModel
