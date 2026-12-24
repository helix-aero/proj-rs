-- Written by formal/extract from src/iso19111/convmethod.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.convmethod

def EASTING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8826 : Int)

def FALSE_EASTING {α : Type} [Num α] : Int :=
  (8806 : Int)

def FALSE_NORTHING {α : Type} [Num α] : Int :=
  (8807 : Int)

def LATITUDE_1ST_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8823 : Int)

def LATITUDE_2ND_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8824 : Int)

def LATITUDE_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8821 : Int)

def LATITUDE_NATURAL_ORIGIN {α : Type} [Num α] : Int :=
  (8801 : Int)

def LCC_1SP {α : Type} [Num α] : Int :=
  (9801 : Int)

def LCC_2SP {α : Type} [Num α] : Int :=
  (9802 : Int)

def LONGITUDE_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8822 : Int)

def LONGITUDE_NATURAL_ORIGIN {α : Type} [Num α] : Int :=
  (8802 : Int)

def MERCATOR_A {α : Type} [Num α] : Int :=
  (9804 : Int)

def MERCATOR_B {α : Type} [Num α] : Int :=
  (9805 : Int)

def NORTHING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8827 : Int)

inductive Parallel where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Parallel.toIdx : Parallel → Int
  | .North => 0
  | .South => 1

def SCALE_FACTOR {α : Type} [Num α] : Int :=
  (8805 : Int)

def degree {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.degree (α := α)

def angle_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.degree (α := α) } : (Gen.iso19111.model.Measure α))

def deg_to_rad {α : Type} [Num α] (x : α) : α :=
  (x / (180.0 : α)) * (Num.pi : α)

def lcc_1sp_to_2sp_f {α : Type} [Num α] (sinphi : α) (big_k : α) (ec : α) (n : α) : α :=
  (let x := sinphi; let ecx := ec * x; (((1.0 : α) - (x * x)) / ((1.0 : α) - (ecx * ecx))) - ((big_k * big_k) * (Num.powf ((((1.0 : α) - x) / ((1.0 : α) + x)) * (Num.powf (((1.0 : α) + ecx) / ((1.0 : α) - ecx)) ec)) n)))

def find_zero_lcc_1sp_to_2sp {α : Type} [Num α] (sinphi0 : α) (parallel : Gen.iso19111.convmethod.Parallel) (big_k : α) (ec : α) : α := Id.run do
  let (a, b, f_a) := match parallel with | Gen.iso19111.convmethod.Parallel.North => (sinphi0, (1.0 : α), (1.0 : α)) | Gen.iso19111.convmethod.Parallel.South => ((-1.0 : α), sinphi0, (-1.0 : α))
  let mut a := a
  let mut b := b
  let mut f_a := f_a
  for _ in Rs.rangeI (0 : Int) (100 : Int) do
    let c := (a + b) / (2.0 : α)
    let f_c := (Gen.iso19111.convmethod.lcc_1sp_to_2sp_f (α := α)) c big_k ec sinphi0
    if (Num.eq f_c (0.0 : α)) ∨ ((b - a) < (1.0e-18 : α)) then
      return c
    if ((f_c > (0.0 : α)) ∧ (f_a > (0.0 : α))) ∨ ((f_c < (0.0 : α)) ∧ (f_a < (0.0 : α))) then
      a := c
      f_a := f_c
    else
      b := c
  return (a + b) / (2.0 : α)

def metre {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.metre (α := α)

def length_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.metre (α := α) } : (Gen.iso19111.model.Measure α))

def passthrough {α : Type} [Num α] (measure : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure measure

def rad_to_deg {α : Type} [Num α] (x : α) : α :=
  (x / (Num.pi : α)) * (180.0 : α)

def round_thousandth_if_close {α : Type} [Num α] (deg : α) : α :=
  (let scaled := deg * (1000.0 : α); if (Num.abs (scaled - (Num.floor (scaled + (0.5 : α))))) < (1.0e-8 : α) then ((Num.floor (scaled + (0.5 : α))) / (1000.0 : α)) else deg)

end Gen.iso19111.convmethod

end ProjModel
