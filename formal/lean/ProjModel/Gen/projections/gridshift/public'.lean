-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.Base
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

def ExtentAndRes.from_Extent {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  ({ is_geographic := extent.geographic, west := extent.west, south := extent.south, east := extent.east, north := extent.north, res_x := extent.res_x, res_y := extent.res_y } : (Gen.projections.gridshift.public'.ExtentAndRes α))

inductive GridError where
  | NotFound (name : String)
  | Invalid (name : String)
deriving Inhabited, Repr, DecidableEq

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
