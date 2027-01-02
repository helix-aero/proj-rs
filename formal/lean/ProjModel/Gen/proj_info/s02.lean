-- Written by formal/extract from src/proj_info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj_info.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_info.apply_datum {α : Type} [Num α] (items : (Array String)) : (Except Gen.proj.ProjError (Array String)) := do
  let mut items := items
  let datum := Option.map (fun (x__ : String) => x__) (items.findSome? (fun (item : String) => Rs.stripPrefix item (Rs.pStr "datum=")))
  let some name := datum
    | return items
  let t'1 ← Rs.okOr ((Gen.proj_info.PROJ_DATUMS (α := α) : (Array (String × String × String))).find? (fun ((id', _, _) : (String × String × String)) => decide (id' = name))) Gen.proj.ProjError.Definition
  let (_, parameters, ellipsoid) := t'1
  if ¬ (((Gen.ellipsoid.PJ_ELLPS (α := α) : (Array (String × String × α × α × Bool))).any (fun ((id', _, _, _, _) : (String × String × α × α × Bool)) => decide (id' = ellipsoid))) = true) then
    throw Gen.proj.ProjError.Definition
  items := items.push ("ellps=" ++ ellipsoid)
  items := items.push parameters
  return items

@[nospecialize] def Gen.proj_info.raw_tokens {α : Type} [Num α] (items : (Array String)) : (Except Gen.proj.ProjError String) := do
  let mut items := items
  let t'2 ← Gen.proj_info.apply_datum (α := α) items
  items := t'2
  if (¬ (((Gen.proj_info.has_no_defs (α := α)) items) = true)) ∧ (¬ (((Gen.proj_info.has_shape (α := α)) items) = true)) then
    items := items.push "ellps=GRS80"
  return Rs.join items " "

@[nospecialize] def Gen.proj_info.pipeline_definition {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjError String) := do
  let tokens := (Rs.words text).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)
  if (Option.map (fun (x__ : String) => x__) (Rs.getO tokens 0)) ≠ (some "proj=pipeline") then
    throw Gen.proj.ProjError.Definition
  let has_global := (Rs.getO (Rs.takeWhileA (fun (token : String) => decide (token ≠ "step")) (Rs.slice tokens (1 : Int) (Int.ofNat tokens.size))) 0).isSome
  let steps := (Gen.proj_info.split_steps (α := α)) tokens
  let t'1 := steps
  let part__2 := t'1
  if ((part__2.size = 1)) ∧ (let only := Rs.idx part__2 0; ((¬ (has_global = true)) ∧ (¬ (((Gen.proj_info.keeps_pipeline (α := α)) only) = true)))) then
    let only := Rs.idx part__2 0
    (Gen.proj_info.raw_tokens (α := α)) (only.filter (fun (item : String) => decide (item ≠ "type=crs")))
  else
    let part__3 := t'1
    if ((part__3.size = 0)) then
      throw Gen.proj.ProjError.Definition
    else
      match t'1 with
      | _ =>
        return Rs.join tokens " "

@[nospecialize] def Gen.proj_info.raw_parameters {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjError String) :=
  (Gen.proj_info.raw_tokens (α := α)) ((Gen.proj_info.bare_tokens (α := α)) text)

@[nospecialize] def Gen.proj_info.parameters_of_operation {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjError String) :=
  if ((Gen.proj_info.proj_kind (α := α)) text) = (some "pipeline") then ((Gen.proj_info.pipeline_definition (α := α)) text) else ((Gen.proj_info.raw_parameters (α := α)) text)

end ProjModel
