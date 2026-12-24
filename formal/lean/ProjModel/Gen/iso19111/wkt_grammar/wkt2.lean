-- Written by formal/extract from src/iso19111/wkt_grammar/wkt2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.wkt_grammar
import ProjModel.Gen.iso19111.wkt_grammar.wkt2_tables

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "”"

def Gen.iso19111.wkt_grammar.wkt2.EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

def Gen.iso19111.wkt_grammar.wkt2.START_PRINTED_QUOTE {α : Type} [Num α] : (Array Int) :=
  Rs.bytes "“"

def Gen.iso19111.wkt_grammar.wkt2.lex {α : Type} [Num α] (context : Gen.iso19111.wkt_grammar.Context) : (Int × Gen.iso19111.wkt_grammar.Context) := Id.run do
  let mut context := context
  let mut start := context.next
  for _ in [0:Rs.loopFuel] do
    if ¬ ((decide (((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (32 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (9 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (10 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (13 : Int)))) = true) then break
    start := start + (1 : Int)
  context := ({ context with last_success := start } : Gen.iso19111.wkt_grammar.Context)
  let first := Gen.iso19111.wkt_grammar.Context.at' (α := α) context start
  if first = (0 : Int) then
    context := ({ context with next := start } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt2.EOF (α := α) : Int), context)
  let (t'1, t'2) := Gen.iso19111.wkt_grammar.Context.keyword (α := α) context start (Gen.iso19111.wkt_grammar.wkt2_tables.KEYWORDS (α := α) : (Array (String × Int)))
  context := t'2
  match t'1 with
  | some code =>
    return (code, context)
  | _ =>
    pure ()
  if (Rs.isDigit first) = true then
    if ((decide ((first = (49 : Int)) ∨ (first = (50 : Int)) ∨ (first = (51 : Int)))) = true) ∧ (¬ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context (start + (1 : Int)))) = true)) then
      context := ({ context with next := start + (1 : Int) } : Gen.iso19111.wkt_grammar.Context)
      return (first, context)
    let mut end' := start + (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end')) = true) then break
      end' := end' + (1 : Int)
    context := ({ context with next := end' } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt2_tables.T_UNSIGNED_INTEGER_DIFFERENT_ONE_TWO_THREE (α := α) : Int), context)
  if first = (34 : Int) then
    let mut end' := start + (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') ≠ (0 : Int)) then break
      if (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (34 : Int) then
        if (Gen.iso19111.wkt_grammar.Context.at' (α := α) context (end' + (1 : Int))) = (34 : Int) then
          end' := end' + (1 : Int)
        else
          break
      end' := end' + (1 : Int)
    if (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (0 : Int) then
      context := ({ context with next := end' } : Gen.iso19111.wkt_grammar.Context)
      return ((Gen.iso19111.wkt_grammar.wkt2.EOF (α := α) : Int), context)
    context := ({ context with next := end' + (1 : Int) } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt2_tables.T_STRING (α := α) : Int), context)
  if ((Gen.iso19111.wkt_grammar.wkt2.START_PRINTED_QUOTE (α := α) : (Array Int)).toList.isPrefixOf (Rs.slice context.input start (Int.ofNat context.input.size)).toList) = true then
    let rest := Rs.slice context.input start (Int.ofNat context.input.size)
    let some offset := ((Rs.windowsA rest (Int.ofNat (Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE (α := α) : (Array Int)).size)).findIdx? (fun (window : (Array Int)) => decide (window = (Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE (α := α) : (Array Int))))).map Int.ofNat
      | context := ({ context with next := Int.ofNat context.input.size } : Gen.iso19111.wkt_grammar.Context)
        return ((Gen.iso19111.wkt_grammar.wkt2.EOF (α := α) : Int), context)
    context := ({ context with next := (start + offset) + (Int.ofNat (Gen.iso19111.wkt_grammar.wkt2.END_PRINTED_QUOTE (α := α) : (Array Int)).size) } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt2_tables.T_STRING (α := α) : Int), context)
  let (t'3, t'4) := Gen.iso19111.wkt_grammar.Context.single_char (α := α) context start
  context := t'4
  return (t'3, context)

end ProjModel
