-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.gridshift

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.public'

structure ExtentAndRes (α : Type) where
  is_geographic : Bool
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
deriving Inhabited

def ExtentAndRes.beq {α : Type} [Num α] (a b : (Gen.projections.gridshift.public'.ExtentAndRes α)) : Bool :=
  (decide (a.is_geographic = b.is_geographic)) && (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north)) && (decide (Num.eq a.res_x b.res_x)) && (decide (Num.eq a.res_y b.res_y))

def ExtentAndRes.from_Extent {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  ({ is_geographic := extent.geographic, west := extent.west, south := extent.south, east := extent.east, north := extent.north, res_x := extent.res_x, res_y := extent.res_y } : (Gen.projections.gridshift.public'.ExtentAndRes α))

inductive GridError where
  | NotFound (name : String)
  | Invalid (name : String)
deriving Inhabited, Repr, DecidableEq

def GridError.fmt {α : Type} [Num α] (self : Gen.projections.gridshift.public'.GridError) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.projections.gridshift.public'.GridError.NotFound name =>
    let t'1 := f
    f := f ++ ("grid not found: " ++ name)
    .ok ()
    return f
  | Gen.projections.gridshift.public'.GridError.Invalid name =>
    let t'2 := f
    f := f ++ ("invalid grid: " ++ name)
    .ok ()
    return f

inductive Kind where
  | Horizontal
  | Vertical
  | Generic
deriving Inhabited, Repr, DecidableEq
def Kind.toIdx : Kind → Int
  | .Horizontal => 0
  | .Vertical => 1
  | .Generic => 2

def NULL_EXTENT {α : Type} [Num α] : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  ({ is_geographic := true, west := -(Num.pi : α), south := -(Rs.fracPi2 : α), east := (Num.pi : α), north := (Rs.fracPi2 : α), res_x := (Num.pi : α), res_y := (Rs.fracPi2 : α) } : (Gen.projections.gridshift.public'.ExtentAndRes α))

inductive Nodata where
  | Absent
  | Found
deriving Inhabited, Repr, DecidableEq
def Nodata.toIdx : Nodata → Int
  | .Absent => 0
  | .Found => 1

inductive NtConvention where
  | Plain
  | Compensated
deriving Inhabited, Repr, DecidableEq
def NtConvention.toIdx : NtConvention → Int
  | .Plain => 0
  | .Compensated => 1

end Gen.projections.gridshift.public'

end ProjModel
