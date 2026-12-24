-- Written by formal/extract from src/crs_text.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.crs_text

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

structure JsonParser where
  bytes : (Array Int)
  index : Int
deriving Inhabited, Repr, DecidableEq

inductive Quantity where
  | Angle
  | Length
  | Scale
deriving Inhabited, Repr, DecidableEq
def Quantity.toIdx : Quantity → Int
  | .Angle => 0
  | .Length => 1
  | .Scale => 2

structure Shape (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

def Shape.clause {α : Type} [Num α] (self : (Gen.crs_text.Shape α)) : String := Id.run do
  match self.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with
  | .some rf =>
    return "+a={} +rf={}"
  | _ =>
    match self.b with
    | .some b =>
      return "+a={} +b={}"
    | _ =>
      return "+a={} +b={}"

def Shape.new {α : Type} [Num α] (a : α) (rf : (Option α)) (b : (Option α)) : (Option (Gen.crs_text.Shape α)) := Id.run do
  if (¬ ((Num.isFinite a) = true)) ∨ (a ≤ (0.0 : α)) then
    return none
  if (rf.isNone = true) ∧ (b.isNone = true) then
    return none
  return some ({ a := a, rf := rf, b := b } : (Gen.crs_text.Shape α))

structure WktParser where
  text : String
  index : Int
deriving Inhabited, Repr, DecidableEq

def scale_quantity {α : Type} [Num α] (value : α) (quantity : Gen.crs_text.Quantity) (factor : α) : (Except String α) := do
  if (¬ ((Num.isFinite factor) = true)) ∨ (Num.eq factor (0.0 : α)) then
    throw "parameter unit is not built"
  let scaled := match quantity with | Gen.crs_text.Quantity.Angle => (value * factor) / (Gen.crs_text.DEG_TO_RAD (α := α) : α) | Gen.crs_text.Quantity.Length | Gen.crs_text.Quantity.Scale => value * factor
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw "parameter value is not finite"

end Gen.crs_text

end ProjModel
