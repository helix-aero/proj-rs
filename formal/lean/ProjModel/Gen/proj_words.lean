-- Written by formal/extract from src/proj_words.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj_words.split {α : Type} [Num α] (text : String) : (Array String) := Id.run do
  let mut words : (Array String) := #[]
  let mut current : String := ""
  let mut in_string := false
  let mut chars := Rs.chars text
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO chars 0
    chars := Rs.slice chars 1 (Int.ofNat chars.size)
    let .some ch := t'1
      | break
    if in_string = true then
      current := current.push ch
      if ch = '"' then
        if (Rs.getO chars 0) = (some '"') then
          current := current.push '"'
          let t'2 := Rs.getO chars 0
          chars := Rs.slice chars 1 (Int.ofNat chars.size)
        else
          in_string := false
    else
      if (ch = '=') ∧ ((Rs.getO chars 0) = (some '"')) then
        current := current.push '='
        current := current.push '"'
        let t'3 := Rs.getO chars 0
        chars := Rs.slice chars 1 (Int.ofNat chars.size)
        in_string := true
      else
        if (Rs.isWs ch) = true then
          if ¬ (current.isEmpty = true) then
            let t'4 := current
            current := default
            words := words.push t'4
        else
          current := current.push ch
  if ¬ (current.isEmpty = true) then
    words := words.push current
  return words

def Gen.proj_words.unquote {α : Type} [Num α] (word : String) : String := Id.run do
  let .some equal := Rs.find word (Rs.pStr "=\"")
    | return word
  if (equal = (0 : Int)) ∨ (¬ ((Rs.endsWith word (Rs.pChar '"')) = true)) then
    return word
  let mut out : String := ""
  out := out ++ (Rs.sliceStr word 0 (equal + 1))
  let mut chars := Rs.chars (Rs.sliceStr word (equal + (2 : Int)) (Rs.slen word))
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO chars 0
    chars := Rs.slice chars 1 (Int.ofNat chars.size)
    let .some ch := t'1
      | break
    if ch = '"' then
      if (Rs.getO chars 0) = (some '"') then
        let t'2 := Rs.getO chars 0
        chars := Rs.slice chars 1 (Int.ofNat chars.size)
      else
        break
    out := out.push ch
  return out

end ProjModel
