-- Written by formal/extract from src/dms.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.dms

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

inductive DmsWidth where
  | Trimmed
  | Fixed
deriving Inhabited, Repr, DecidableEq
def DmsWidth.toIdx : DmsWidth → Int
  | .Trimmed => 0
  | .Fixed => 1

structure DmsFormat where
  decimals : Int
  width : Gen.dms.DmsWidth
deriving Inhabited, Repr, DecidableEq

def DmsFormat.decimals' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Int :=
  self.decimals

def DmsFormat.default' {α : Type} [Num α] : Gen.dms.DmsFormat :=
  ({ decimals := (3 : Int), width := Gen.dms.DmsWidth.Trimmed } : Gen.dms.DmsFormat)

def DmsFormat.new {α : Type} [Num α] (decimals : Int) (width : Gen.dms.DmsWidth) : (Option Gen.dms.DmsFormat) :=
  if (decide (decimals < (9 : Int))) then some ({ decimals := decimals, width := width } : Gen.dms.DmsFormat) else none

def DmsFormat.set {α : Type} [Num α] (self : Gen.dms.DmsFormat) (decimals : Int) (width : Gen.dms.DmsWidth) : Gen.dms.DmsFormat := Id.run do
  let mut self := self
  match (Gen.dms.DmsFormat.new (α := α)) decimals width with
  | .some format =>
    self := format
  | _ =>
    pure ()
  return self

def DmsFormat.width' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Gen.dms.DmsWidth :=
  self.width

inductive DmsSign where
  | Hemisphere (positive : Char) (negative : Char)
  | Minus
deriving Inhabited, Repr, DecidableEq

def MAX_WORK {α : Type} [Num α] : Int :=
  (64 : Int)

def VM {α : Type} [Num α] : (Array α) :=
  #[(Gen.dms.DEG_TO_RAD (α := α) : α), (0.0002908882086657216 : α), (0.00000484813681109536 : α)]

def c_fixed {α : Type} [Num α] (value : α) (decimals : Int) : String :=
  if (Num.isNan value) = true then (let text := if (Num.isSignNegative value) = true then "-nan" else "nan"; text) else "{value:.decimals$}"

def letter_of {α : Type} [Num α] (letter : Char) : (Option Char) :=
  if (decide (letter ≠ '\x00')) then some letter else none

end Gen.dms

end ProjModel
