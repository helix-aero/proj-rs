-- Written by formal/extract from src/projections/tiff_codec/lzw.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.tiff_codec.lzw.CLEAR {α : Type} [Num α] : Int :=
  (256 : Int)

structure Gen.projections.tiff_codec.lzw.Codes where
  bytes : (Array Int)
  bit : Int
deriving Inhabited, Repr, DecidableEq

def Gen.projections.tiff_codec.lzw.Codes.read {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Codes) (width : Int) : ((Option Int) × Gen.projections.tiff_codec.lzw.Codes) := Id.run do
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

def Gen.projections.tiff_codec.lzw.END {α : Type} [Num α] : Int :=
  (257 : Int)

def Gen.projections.tiff_codec.lzw.FIRST {α : Type} [Num α] : Int :=
  (258 : Int)

def Gen.projections.tiff_codec.lzw.TABLE {α : Type} [Num α] : Int :=
  (4096 : Int)

structure Gen.projections.tiff_codec.lzw.Table where
  prefix' : (Array Int)
  last : (Array Int)
  first : (Array Int)
  len : (Array Int)
  next : Int
deriving Inhabited, Repr, DecidableEq

def Gen.projections.tiff_codec.lzw.Table.add {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Table) (prefix' : Int) (byte : Int) : Gen.projections.tiff_codec.lzw.Table := Id.run do
  let mut self := self
  let index := self.next
  let before := prefix'
  self := ({ self with prefix' := Rs.setIdx self.prefix' index prefix' } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with last := Rs.setIdx self.last index byte } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with first := Rs.setIdx self.first index (Rs.idx self.first before) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with len := Rs.setIdx self.len index ((Rs.idx self.len before) + (1 : Int)) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with next := self.next + (1 : Int) } : Gen.projections.tiff_codec.lzw.Table)
  return self

def Gen.projections.tiff_codec.lzw.Table.new {α : Type} [Num α] : Gen.projections.tiff_codec.lzw.Table :=
  (let last := (Rs.rangeI (0 : Int) (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)).map (fun (index : Int) => (if 0 ≤ (Int.tmod index (256 : Int)) ∧ (Int.tmod index (256 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Int.tmod index (256 : Int)) else Except.error ()).toOption.getD default); ({ prefix' := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (0 : Int), first := last, last := last, len := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (1 : Int), next := (Gen.projections.tiff_codec.lzw.FIRST (α := α) : Int) } : Gen.projections.tiff_codec.lzw.Table))

end ProjModel
