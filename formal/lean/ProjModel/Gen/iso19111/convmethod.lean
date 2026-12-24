-- Written by formal/extract from src/iso19111/convmethod.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.convmethod.EASTING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8826 : Int)

def Gen.iso19111.convmethod.FALSE_EASTING {α : Type} [Num α] : Int :=
  (8806 : Int)

def Gen.iso19111.convmethod.FALSE_NORTHING {α : Type} [Num α] : Int :=
  (8807 : Int)

def Gen.iso19111.convmethod.LATITUDE_1ST_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8823 : Int)

def Gen.iso19111.convmethod.LATITUDE_2ND_STD_PARALLEL {α : Type} [Num α] : Int :=
  (8824 : Int)

def Gen.iso19111.convmethod.LATITUDE_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8821 : Int)

def Gen.iso19111.convmethod.LATITUDE_NATURAL_ORIGIN {α : Type} [Num α] : Int :=
  (8801 : Int)

def Gen.iso19111.convmethod.LCC_1SP {α : Type} [Num α] : Int :=
  (9801 : Int)

def Gen.iso19111.convmethod.LCC_2SP {α : Type} [Num α] : Int :=
  (9802 : Int)

def Gen.iso19111.convmethod.LONGITUDE_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8822 : Int)

def Gen.iso19111.convmethod.LONGITUDE_NATURAL_ORIGIN {α : Type} [Num α] : Int :=
  (8802 : Int)

def Gen.iso19111.convmethod.MERCATOR_A {α : Type} [Num α] : Int :=
  (9804 : Int)

def Gen.iso19111.convmethod.MERCATOR_B {α : Type} [Num α] : Int :=
  (9805 : Int)

def Gen.iso19111.convmethod.NORTHING_FALSE_ORIGIN {α : Type} [Num α] : Int :=
  (8827 : Int)

inductive Gen.iso19111.convmethod.Parallel where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.convmethod.Parallel.toIdx : Gen.iso19111.convmethod.Parallel → Int
  | .North => 0
  | .South => 1

def Gen.iso19111.convmethod.SCALE_FACTOR {α : Type} [Num α] : Int :=
  (8805 : Int)

def Gen.iso19111.convmethod.degree {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.degree (α := α)

def Gen.iso19111.convmethod.angle_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.degree (α := α) } : (Gen.iso19111.model.Measure α))

def Gen.iso19111.convmethod.build {α : Type} [Num α] (code : Int) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Option (Gen.iso19111.model.Conversion α)) :=
  ((Gen.iso19111.model.Conversion.from_code (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) code values).toOption

def Gen.iso19111.convmethod.deg_to_rad {α : Type} [Num α] (x : α) : α :=
  (x / (180.0 : α)) * (Num.pi : α)

def Gen.iso19111.convmethod.lcc_1sp_to_2sp_f {α : Type} [Num α] (sinphi : α) (big_k : α) (ec : α) (n : α) : α :=
  (let x := sinphi; let ecx := ec * x; (((1.0 : α) - (x * x)) / ((1.0 : α) - (ecx * ecx))) - ((big_k * big_k) * (Num.powf ((((1.0 : α) - x) / ((1.0 : α) + x)) * (Num.powf (((1.0 : α) + ecx) / ((1.0 : α) - ecx)) ec)) n)))

def Gen.iso19111.convmethod.find_zero_lcc_1sp_to_2sp {α : Type} [Num α] (sinphi0 : α) (parallel : Gen.iso19111.convmethod.Parallel) (big_k : α) (ec : α) : α := Id.run do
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

def Gen.iso19111.convmethod.metre {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.metre (α := α)

def Gen.iso19111.convmethod.length_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.metre (α := α) } : (Gen.iso19111.model.Measure α))

def Gen.iso19111.convmethod.method_code {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Option Int) :=
  (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) conversion.method.code).toOption

def Gen.iso19111.convmethod.passthrough {α : Type} [Num α] (measure : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure measure

def Gen.iso19111.convmethod.rad_to_deg {α : Type} [Num α] (x : α) : α :=
  (x / (Num.pi : α)) * (180.0 : α)

def Gen.iso19111.convmethod.round_thousandth_if_close {α : Type} [Num α] (deg : α) : α :=
  (let scaled := deg * (1000.0 : α); if (Num.abs (scaled - (Num.floor (scaled + (0.5 : α))))) < (1.0e-8 : α) then ((Num.floor (scaled + (0.5 : α))) / (1000.0 : α)) else deg)

end ProjModel
