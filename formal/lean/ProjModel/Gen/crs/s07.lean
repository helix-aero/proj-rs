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

@[nospecialize] def Gen.crs.dictionary_section {α : Type} [Num α] (spec : String) : (Except Gen.engine.CreateError String) := do
  let t'1 ← Rs.okOr (Rs.splitOnce spec (Rs.pChar ':')) (Gen.engine.CreateError.IllegalValue "init")
  let (file, section') := t'1
  let t'2 ← Rs.okOr ((Gen.network.find_file (α := α)) file) (Gen.engine.CreateError.IllegalValue "init")
  let path := t'2
  let t'3 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.engine.CreateError.IllegalValue "init") ((Gen.network.read_file (α := α)) path)
  let text := t'3
  (Gen.crs.init_section_from_text (α := α)) (Rs.fromUtf8Lossy text) section'

@[nospecialize] def Gen.crs.expand_dictionary_init {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Option String)) := do
  let mut changed := false
  let mut tokens : (Array String) := #[]
  for token in Rs.words definition do
    let spec := Rs.stripPrefix ((Rs.stripPrefix token (Rs.pChar '+')).getD token) (Rs.pStr "init=")
    let t'1 := spec
    match t'1 with
    | some spec'2 =>
      if (((Gen.crs.is_dictionary_spec (α := α)) spec'2) = true) then
        let t'4 ← (Gen.crs.dictionary_section (α := α)) spec'2
        tokens := tokens.push t'4
        changed := true
      else
        match t'1 with
        | _ =>
          tokens := tokens.push token
    | _ =>
      match t'1 with
      | _ =>
        tokens := tokens.push token
  return if changed then some (Rs.join tokens " ") else none

end ProjModel
