-- Written by formal/extract from src/height_axis.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.height_axis.HeightAxis where
  | Up
  | Down
deriving Inhabited, Repr, DecidableEq
def Gen.height_axis.HeightAxis.toIdx : Gen.height_axis.HeightAxis → Int
  | .Up => 0
  | .Down => 1

@[nospecialize] def Gen.height_axis.HeightAxis.split {α : Type} [Num α] (definition : String) : (Gen.height_axis.HeightAxis × String) := Id.run do
  let bare := fun (word : String) => Rs.trimStartMatches word (Rs.pChar '+')
  let words := Rs.split definition (Rs.pChar ' ')
  let is_a_step := fun (word : String) => match bare word with | "step" | "proj=axisswap" => true | _ => false
  let is_down := fun (word : String) => (Option.map (fun (axis : String) => (decide ((Rs.slen axis) = (3 : Int))) && (Rs.endsWith axis (Rs.pChar 'd'))) (Rs.stripPrefix (bare word) (Rs.pStr "axis="))).getD false
  if ((¬ ((words.any (fun (word : String) => Rs.startsWith (bare word) (Rs.pStr "proj="))) = true)) ∨ ((words.any (fun (word : String) => is_a_step word)) = true)) ∨ (¬ ((words.any (fun (word : String) => is_down word)) = true)) then
    return (Gen.height_axis.HeightAxis.Up, definition)
  let up := Rs.join (words.map (fun (word : String) => if (is_down word) = true then ((Rs.sliceStr word 0 ((Rs.slen word) - (1 : Int))) ++ "u") else word)) " "
  return (Gen.height_axis.HeightAxis.Down, up)

@[nospecialize] def Gen.height_axis.HeightAxis.apply {α : Type} [Num α] (self : Gen.height_axis.HeightAxis) (z : α) : α :=
  match self with | Gen.height_axis.HeightAxis.Up => z | Gen.height_axis.HeightAxis.Down => (0.0 : α) - z

end ProjModel
