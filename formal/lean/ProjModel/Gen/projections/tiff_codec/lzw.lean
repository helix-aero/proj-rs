-- Written by formal/extract from src/projections/tiff_codec/lzw.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tiff_codec.lzw.CLEAR {α : Type} [Num α] : Int :=
  (256 : Int)

structure Gen.projections.tiff_codec.lzw.Codes where
  bytes : (Array Int)
  bit : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.tiff_codec.lzw.Codes.read {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Codes) (width : Int) : ((Option Int) × Gen.projections.tiff_codec.lzw.Codes) := Id.run do
  let mut self := self
  let some t'1 := (if 0 ≤ width ∧ width ≤ (2 ^ 64 - 1) then Except.ok width else Except.error ()).toOption
    | return (none, self)
  let end' := self.bit + t'1
  if end' > ((Int.ofNat self.bytes.size) * (8 : Int)) then
    return (none, self)
  let mut value := (0 : Int)
  for _ in Rs.rangeI (0 : Int) width do
    let byte := Rs.idx self.bytes (Int.tdiv self.bit (8 : Int))
    let bit := Rs.bitAnd (Rs.shr byte ((7 : Int) - (Int.tmod self.bit (8 : Int)))) (1 : Int)
    value := Rs.bitOr (Rs.shl value (1 : Int)) bit
    self := ({ self with bit := self.bit + (1 : Int) } : Gen.projections.tiff_codec.lzw.Codes)
  return (some value, self)

@[nospecialize] def Gen.projections.tiff_codec.lzw.END {α : Type} [Num α] : Int :=
  (257 : Int)

@[nospecialize] def Gen.projections.tiff_codec.lzw.FIRST {α : Type} [Num α] : Int :=
  (258 : Int)

@[nospecialize] def Gen.projections.tiff_codec.lzw.TABLE {α : Type} [Num α] : Int :=
  (4096 : Int)

structure Gen.projections.tiff_codec.lzw.Table where
  prefix' : (Array Int)
  last : (Array Int)
  first : (Array Int)
  len : (Array Int)
  next : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.tiff_codec.lzw.Table.add {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Table) (prefix' : Int) (byte : Int) : Gen.projections.tiff_codec.lzw.Table := Id.run do
  let mut self := self
  let index := self.next
  let before := prefix'
  self := ({ self with prefix' := Rs.setIdx self.prefix' index prefix' } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with last := Rs.setIdx self.last index byte } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with first := Rs.setIdx self.first index (Rs.idx self.first before) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with len := Rs.setIdx self.len index ((Rs.idx self.len before) + (1 : Int)) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with next := self.next + (1 : Int) } : Gen.projections.tiff_codec.lzw.Table)
  return self

@[nospecialize] def Gen.projections.tiff_codec.lzw.Table.emit {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Table) (code : Int) (out : (Array Int)) : (Array Int) := Id.run do
  let mut out := out
  let len := Rs.idx self.len code
  let start := Int.ofNat out.size
  out := Rs.slice out 0 (start + len) ++ Array.replicate ((start + len).toNat - out.size) (0 : Int)
  let mut current := code
  for back in Rs.rangeI (0 : Int) len do
    out := Rs.setIdx out (((start + len) - (1 : Int)) - back) (Rs.idx self.last current)
    current := Rs.idx self.prefix' current
  return out

@[nospecialize] def Gen.projections.tiff_codec.lzw.Table.new {α : Type} [Num α] : Gen.projections.tiff_codec.lzw.Table :=
  (let last := (Rs.rangeI (0 : Int) (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)).map (fun (index : Int) => (if 0 ≤ (Int.tmod index (256 : Int)) ∧ (Int.tmod index (256 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Int.tmod index (256 : Int)) else Except.error ()).toOption.getD default); ({ prefix' := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (0 : Int), first := last, last := last, len := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (1 : Int), next := (Gen.projections.tiff_codec.lzw.FIRST (α := α) : Int) } : Gen.projections.tiff_codec.lzw.Table))

@[nospecialize] def Gen.projections.tiff_codec.lzw.decode {α : Type} [Num α] (input : (Array Int)) (expected : Int) : (Except Unit (Array Int)) := do
  let mut codes := ({ bytes := input, bit := (0 : Int) } : Gen.projections.tiff_codec.lzw.Codes)
  let mut table := Gen.projections.tiff_codec.lzw.Table.new (α := α)
  let mut out : (Array Int) := #[]
  let mut width := (9 : Int)
  let mut previous : (Option Int) := none
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.projections.tiff_codec.lzw.Codes.read (α := α) codes width
    codes := t'2
    let some code := t'1
      | break
    if code = (Gen.projections.tiff_codec.lzw.CLEAR (α := α) : Int) then
      table := ({ table with next := (Gen.projections.tiff_codec.lzw.FIRST (α := α) : Int) } : Gen.projections.tiff_codec.lzw.Table)
      width := (9 : Int)
      previous := none
      continue
    if code = (Gen.projections.tiff_codec.lzw.END (α := α) : Int) then
      break
    let some prev := previous
      | let t'3 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ code ∧ code ≤ (2 ^ 8 - 1) then Except.ok code else Except.error ())
        let byte := t'3
        out := out.push byte
        previous := some code
        continue
    let known := decide (code < table.next)
    if (¬ (known = true)) ∧ ((code ≠ table.next) ∨ (table.next ≥ (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int))) then
      throw ()
    let first := Rs.idx table.first (if known = true then code else prev)
    if table.next < (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int) then
      let t'6 := Gen.projections.tiff_codec.lzw.Table.add (α := α) table prev first
      table := t'6
      if ((table.next + (1 : Int)) ≥ (Rs.shl (1 : Int) width)) ∧ (width < (12 : Int)) then
        width := width + (1 : Int)
    let t'8 := Gen.projections.tiff_codec.lzw.Table.emit (α := α) table code out
    out := t'8
    if (Int.ofNat out.size) > expected then
      throw ()
    previous := some code
  if (Int.ofNat out.size) = expected then
    return out
  else
    throw ()

end ProjModel
