-- Written by formal/extract from src/dms.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.dms.DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

inductive Gen.dms.DmsWidth where
  | Trimmed
  | Fixed
deriving Inhabited, Repr, DecidableEq
def Gen.dms.DmsWidth.toIdx : Gen.dms.DmsWidth → Int
  | .Trimmed => 0
  | .Fixed => 1

structure Gen.dms.DmsFormat where
  decimals : Int
  width : Gen.dms.DmsWidth
deriving Inhabited, Repr, DecidableEq

def Gen.dms.DmsFormat.decimals' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Int :=
  self.decimals

def Gen.dms.DmsFormat.default' {α : Type} [Num α] : Gen.dms.DmsFormat :=
  ({ decimals := (3 : Int), width := Gen.dms.DmsWidth.Trimmed } : Gen.dms.DmsFormat)

def Gen.dms.DmsFormat.new {α : Type} [Num α] (decimals : Int) (width : Gen.dms.DmsWidth) : (Option Gen.dms.DmsFormat) :=
  if (decide (decimals < (9 : Int))) then some ({ decimals := decimals, width := width } : Gen.dms.DmsFormat) else none

def Gen.dms.DmsFormat.set {α : Type} [Num α] (self : Gen.dms.DmsFormat) (decimals : Int) (width : Gen.dms.DmsWidth) : Gen.dms.DmsFormat := Id.run do
  let mut self := self
  match (Gen.dms.DmsFormat.new (α := α)) decimals width with
  | .some format =>
    self := format
  | _ =>
    pure ()
  return self

def Gen.dms.DmsFormat.width' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Gen.dms.DmsWidth :=
  self.width

inductive Gen.dms.DmsSign where
  | Hemisphere (positive : Char) (negative : Char)
  | Minus
deriving Inhabited, Repr, DecidableEq

def Gen.dms.MAX_WORK {α : Type} [Num α] : Int :=
  (64 : Int)

def Gen.dms.SYMBOLS {α : Type} [Num α] : (Array Int) :=
  #[(78 : Int), (110 : Int), (69 : Int), (101 : Int), (83 : Int), (115 : Int), (87 : Int), (119 : Int)]

def Gen.dms.VM {α : Type} [Num α] : (Array α) :=
  #[(Gen.dms.DEG_TO_RAD (α := α) : α), (0.0002908882086657216 : α), (0.00000484813681109536 : α)]

def Gen.dms.c_fixed {α : Type} [Num α] (value : α) (decimals : Int) : String :=
  if (Num.isNan value) = true then (let text := if (Num.isSignNegative value) = true then "-nan" else "nan"; text) else (Num.fixed (Int.toNat decimals) value)

def Gen.dms.c_int {α : Type} [Num α] (value : α) : Int :=
  (let whole := Num.trunc value; if (decide ((-2147483648.0 : α) ≤ whole) && decide (whole ≤ (2147483647.0 : α))) = true then (Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) whole) else ((-(2 ^ 31)) : Int))

def Gen.dms.cut {α : Type} [Num α] (text : String) (room : Int) : (Array Int) := Id.run do
  let mut bytes := Rs.bytes text
  bytes := Rs.slice bytes 0 room
  return bytes

def Gen.dms.letter_of {α : Type} [Num α] (letter : Char) : (Option Char) :=
  if (decide (letter ≠ '\x00')) then some letter else none

def Gen.dms.trim_seconds {α : Type} [Num α] (bytes : (Array Int)) (suffix_len : Int) : (Array Int) := Id.run do
  let mut bytes := bytes
  let len := Int.ofNat bytes.size
  if suffix_len > len then
    return bytes
  let mut q := len - suffix_len
  let mut p := q
  for _ in [0:Rs.loopFuel] do
    if ¬ ((p > (0 : Int)) ∧ ((Rs.idx bytes p) = (48 : Int))) then break
    p := p - (1 : Int)
  if (Rs.idx bytes p) ≠ (46 : Int) then
    p := p + (1 : Int)
  q := q + (1 : Int)
  if q ≠ p then
    let tail := Rs.slice bytes q (Int.ofNat bytes.size)
    bytes := Rs.slice bytes 0 p
    bytes := bytes ++ tail
  return bytes

end ProjModel
