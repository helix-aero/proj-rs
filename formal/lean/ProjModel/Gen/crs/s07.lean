-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s06
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.dictionary_section {α : Type} [Num α] (spec : String) : (Except Gen.engine.CreateError (Array String)) := do
  let t'1 ← Rs.okOr (Rs.splitOnce spec (Rs.pChar ':')) (Gen.engine.CreateError.IllegalValue "init")
  let (file, section') := t'1
  let t'2 ← Rs.okOr ((Gen.network.find_file (α := α)) file) (Gen.engine.CreateError.IllegalValue "init")
  let path := t'2
  let t'3 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.engine.CreateError.IllegalValue "init") ((Gen.network.read_file (α := α)) path)
  let text := t'3
  let t'4 ← (Gen.crs.init_section_from_text (α := α)) (Rs.fromUtf8Lossy text) section'
  let section''5 := t'4
  return ((Rs.words section''5).filter (fun (word : String) => !(Rs.startsWith ((Gen.crs.bare (α := α)) word) (Rs.pStr "init=")))).map (fun (x__ : String) => x__)

@[nospecialize] def Gen.crs.expand_dictionary_init {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Option String)) := do
  let words := Rs.words definition
  if ¬ ((words.any (fun (word : String) => ((Gen.crs.dictionary_spec (α := α)) word).isSome)) = true) then
    return none
  let groups := (Gen.crs.split_steps (α := α)) words
  let in_pipeline := (Rs.idx groups (0 : Int)).any (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) = "proj=pipeline"))
  let header := (Rs.idx groups (0 : Int)).filter (fun (word : String) => !(match (Gen.crs.bare (α := α)) word with | "proj=pipeline" | "inv" => true | _ => false))
  let mut out : (Array String) := #[]
  for (index, group) in groups.mapIdx fun k x => ((k : Int), x) do
    let some spec := group.findSome? (fun (word : String) => (Gen.crs.dictionary_spec (α := α)) word)
      | if index > (0 : Int) then
          out := out.push "+step"
        out := out ++ (group.map (fun (word : String) => word))
        continue
    let t'1 ← (Gen.crs.dictionary_section (α := α)) spec
    let section' := t'1
    let own := group.filter (fun (word : String) => ((Gen.crs.dictionary_spec (α := α)) word).isNone)
    if (section'.any (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) = "proj=pipeline"))) = true then
      if (index > (0 : Int)) ∧ (in_pipeline = true) then
        out := out ++ ((Gen.crs.inlined_steps (α := α)) section' own header)
        continue
      if (own.any (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) = "inv"))) = true then
        out := out.push "+proj=pipeline"
        out := out ++ ((Gen.crs.inlined_steps (α := α)) section' own #[])
        continue
    if index > (0 : Int) then
      out := out.push "+step"
    out := out ++ section'
    out := out ++ (own.map (fun (x__ : String) => x__))
  return some (Rs.join out " ")

end ProjModel
