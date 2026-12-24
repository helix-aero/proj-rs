-- Written by formal/extract from src/projections/tiff_codec/lzw.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.tiff_codec.lzw

def CLEAR {α : Type} [Num α] : Int :=
  (256 : Int)

structure Codes where
  bytes : (Array Int)
  bit : Int
deriving Inhabited, Repr, DecidableEq

def END {α : Type} [Num α] : Int :=
  (257 : Int)

def FIRST {α : Type} [Num α] : Int :=
  (258 : Int)

def TABLE {α : Type} [Num α] : Int :=
  (4096 : Int)

structure Table where
  prefix' : (Array Int)
  last : (Array Int)
  first : (Array Int)
  len : (Array Int)
  next : Int
deriving Inhabited, Repr, DecidableEq

def Table.add {α : Type} [Num α] (self : Gen.projections.tiff_codec.lzw.Table) (prefix' : Int) (byte : Int) : Gen.projections.tiff_codec.lzw.Table := Id.run do
  let mut self := self
  let index := self.next
  let before := prefix'
  self := ({ self with prefix' := Rs.setIdx self.prefix' index prefix' } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with last := Rs.setIdx self.last index byte } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with first := Rs.setIdx self.first index (Rs.idx self.first before) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with len := Rs.setIdx self.len index ((Rs.idx self.len before) + (1 : Int)) } : Gen.projections.tiff_codec.lzw.Table)
  self := ({ self with next := self.next + (1 : Int) } : Gen.projections.tiff_codec.lzw.Table)
  return self

def Table.new {α : Type} [Num α] : Gen.projections.tiff_codec.lzw.Table :=
  (let last := (Rs.rangeI (0 : Int) (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)).map (fun (index : Int) => (if 0 ≤ (Int.tmod index (256 : Int)) ∧ (Int.tmod index (256 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Int.tmod index (256 : Int)) else Except.error ()).toOption.getD default); ({ prefix' := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (0 : Int), first := last, last := last, len := Array.replicate (Int.toNat (Gen.projections.tiff_codec.lzw.TABLE (α := α) : Int)) (1 : Int), next := (Gen.projections.tiff_codec.lzw.FIRST (α := α) : Int) } : Gen.projections.tiff_codec.lzw.Table))

end Gen.projections.tiff_codec.lzw

end ProjModel
