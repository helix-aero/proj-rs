-- Written by formal/extract from src/iso19111/buildop.rs, src/iso19111/equiv.rs, src/iso19111/metadata.rs, src/iso19111/model.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.model

inductive UnitKind where
  | Linear
  | Angular
  | Scale
  | Time
  | Parametric
  | None
  | Unknown
deriving Inhabited, Repr, DecidableEq
def UnitKind.toIdx : UnitKind → Int
  | .Linear => 0
  | .Angular => 1
  | .Scale => 2
  | .Time => 3
  | .Parametric => 4
  | .None => 5
  | .Unknown => 6

structure UnitOfMeasure (α : Type) where
  name : String
  factor : α
  kind : Gen.iso19111.model.UnitKind
  code_space : String
  code : String
deriving Inhabited

structure Measure (α : Type) where
  value : α
  unit : (Gen.iso19111.model.UnitOfMeasure α)
deriving Inhabited

structure Meridian (α : Type) where
  longitude : (Gen.iso19111.model.Measure α)
deriving Inhabited

structure Axis (α : Type) where
  name : String
  abbreviation : String
  direction : String
  unit : (Gen.iso19111.model.UnitOfMeasure α)
  meridian : (Option (Gen.iso19111.model.Meridian α))
  minimum : (Option α)
  maximum : (Option α)
  range_meaning : (Option String)
deriving Inhabited

def Axis.new {α : Type} [Num α] (name : String) (abbreviation : String) (direction : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) :=
  ({ name := name, abbreviation := abbreviation, direction := direction, unit := unit, meridian := none, minimum := none, maximum := none, range_meaning := none } : (Gen.iso19111.model.Axis α))

inductive FactoryError where
  | NotFound (object : String) (authority : String) (code : String)
  | Factory (object : String) (authority : String) (code : String) (detail : String)
  | Sql (f0 : String)
  | Format (f0 : String)
  | Invalid (f0 : String)
  | Unsupported (f0 : String)
deriving Inhabited, Repr, DecidableEq

def UnitOfMeasure.degree {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "degree", factor := (Num.pi : α) / (180.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9122" } : (Gen.iso19111.model.UnitOfMeasure α))

def UnitOfMeasure.new {α : Type} [Num α] (name : String) (factor : α) (kind : Gen.iso19111.model.UnitKind) : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := name, factor := factor, kind := kind, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

def UnitOfMeasure.metre {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "metre", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9001" } : (Gen.iso19111.model.UnitOfMeasure α))

end Gen.iso19111.model

namespace Gen.iso19111.buildop

inductive AxisOrderReversal where
  | TwoD
  | Geographic3d
deriving Inhabited, Repr, DecidableEq
def AxisOrderReversal.toIdx : AxisOrderReversal → Int
  | .TwoD => 0
  | .Geographic3d => 1

def EQUIVALENT_PARAMETERS {α : Type} [Num α] : (Array (Array String)) :=
  #[#["latitude_of_point_1", "Latitude_Of_1st_Point"], #["longitude_of_point_1", "Longitude_Of_1st_Point"], #["latitude_of_point_2", "Latitude_Of_2nd_Point"], #["longitude_of_point_2", "Longitude_Of_2nd_Point"], #["satellite_height", "height"], #["False easting", "Easting at false origin", "Easting at projection centre"],
    #["False northing", "Northing at false origin", "Northing at projection centre"], #["Scale factor at natural origin", "scale_factor", "Scale factor on initial line", "Scale factor at projection centre", "Scale factor on pseudo standard parallel"], #["latitude_of_origin", "latitude_of_center", "Latitude of natural origin", "Latitude of false origin", "Latitude of projection centre", "Central_Parallel"], #["central_meridian", "longitude_of_center", "Longitude of natural origin", "Longitude of false origin", "Longitude of projection centre", "Longitude of origin"], #["Azimuth at projection centre", "Azimuth of initial line"], #["pseudo_standard_parallel_1", "standard_parallel_1"]]

structure OpProps where
  name : (Option String)
  code_space : (Option String)
  code : (Option String)
  remarks : String
deriving Inhabited, Repr, DecidableEq

def OpProps.identifier {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (code_space : String) (code : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with code_space := some code_space } : Gen.iso19111.buildop.OpProps)
  self := ({ self with code := some code } : Gen.iso19111.buildop.OpProps)
  return self

def OpProps.name' {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (name : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with name := some name } : Gen.iso19111.buildop.OpProps)
  return self

def OpProps.new {α : Type} [Num α] : Gen.iso19111.buildop.OpProps :=
  (default : Gen.iso19111.buildop.OpProps)

def OpProps.remarks' {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (remarks : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with remarks := remarks } : Gen.iso19111.buildop.OpProps)
  return self

inductive ProjBasedDirection where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def ProjBasedDirection.toIdx : ProjBasedDirection → Int
  | .Forward => 0
  | .Inverse => 1

def US_GTX_METHOD {α : Type} [Num α] : Int :=
  (9665 : Int)

inductive UtmHemisphere where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def UtmHemisphere.toIdx : UtmHemisphere → Int
  | .North => 0
  | .South => 1

end Gen.iso19111.buildop

namespace Gen.iso19111.model

inductive ParameterValue (α : Type) where
  | Measure (f0 : (Gen.iso19111.model.Measure α))
  | String (f0 : _root_.String)
  | Integer (f0 : Int)
  | Filename (f0 : _root_.String)
  | Boolean (f0 : Bool)
deriving Inhabited

def Measure.angle {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α))

def ParameterValue.angle {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.angle (α := α)) value)

def Measure.length {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α))

def ParameterValue.length {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.length (α := α)) value)

end Gen.iso19111.model

namespace Gen.iso19111.buildop

def angles_lengths {α : Type} [Num α] (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

end Gen.iso19111.buildop

namespace Gen.iso19111.model

def UnitOfMeasure.unity {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "unity", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

def Measure.scale {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.unity (α := α) } : (Gen.iso19111.model.Measure α))

def ParameterValue.scale {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.scale (α := α)) value)

end Gen.iso19111.model

namespace Gen.iso19111.buildop

def angles_scale_lengths {α : Type} [Num α] (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

def inverse_code_space {α : Type} [Num α] (code_space : String) : String :=
  match (Rs.stripPrefix code_space (Rs.pStr "INVERSE(")).bind (fun (rest : String) => (Rs.stripSuffix rest (Rs.pChar ')'))) with | .some authority => authority | .none => "INVERSE(" ++ code_space ++ ")"

end Gen.iso19111.buildop

namespace Gen.iso19111.model

def UnitOfMeasure.conversion_to_si {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : α :=
  self.factor

def UnitOfMeasure.kind' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : Gen.iso19111.model.UnitKind :=
  self.kind

end Gen.iso19111.model

namespace Gen.iso19111.buildop

def is_degree {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit) = Gen.iso19111.model.UnitKind.Angular)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))))) < (1.0e-10 : α)))

def is_metre {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit) = Gen.iso19111.model.UnitKind.Linear)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) - (1.0 : α))) < (1.0e-10 : α)))

def long_lengths {α : Type} [Num α] (longitude : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

def measure_ref {α : Type} [Num α] (value : (Gen.iso19111.model.ParameterValue α)) : (Option (Gen.iso19111.model.Measure α)) :=
  match value with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none

end Gen.iso19111.buildop

namespace Gen.iso19111.equiv

inductive Equivalence where
  | Strict
  | Equivalent
  | ExceptAxisOrder
deriving Inhabited, Repr, DecidableEq
def Equivalence.toIdx : Equivalence → Int
  | .Strict => 0
  | .Equivalent => 1
  | .ExceptAxisOrder => 2

end Gen.iso19111.equiv

namespace Gen.iso19111.model

def Measure.si_value {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : α :=
  self.value * self.unit.factor

def Measure.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

def Measure.value' {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : α :=
  self.value

def UnitOfMeasure.name' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.name

end Gen.iso19111.model

namespace Gen.iso19111.buildop

def measures_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Measure α)) (right : (Gen.iso19111.model.Measure α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left) (Gen.iso19111.model.Measure.value' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right))))
  let left_si := Gen.iso19111.model.Measure.si_value (α := α) left
  let right_si := Gen.iso19111.model.Measure.si_value (α := α) right
  if ((Num.isInfinite left_si) = true) ∧ ((Num.isInfinite right_si) = true) then
    return decide ((!(Num.isSignNegative left_si)) = (!(Num.isSignNegative right_si)))
  let difference := left_si - right_si
  if (Num.abs difference) ≤ ((2.0e-10 : α) * (Num.abs left_si)) then
    return true
  if (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = Gen.iso19111.model.UnitKind.Angular then
    let turns := Num.round (difference / (Rs.tau : α))
    let residual := difference - (turns * (Rs.tau : α))
    return decide ((Num.abs residual) ≤ ((2.0e-10 : α) * (Num.max (Num.abs left_si) (Num.abs right_si))))
  return false

end Gen.iso19111.buildop

namespace Gen.iso19111.model

structure Parameter (α : Type) where
  name : String
  code_space : String
  code : String
  value : (Gen.iso19111.model.ParameterValue α)
deriving Inhabited

end Gen.iso19111.model

namespace Gen.iso19111.buildop

def neutral_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool := Id.run do
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return false
  if (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) measure)) = Gen.iso19111.model.UnitKind.Scale then
    return decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (1.0 : α))
  else
    return decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (0.0 : α))

def pipeline_requires_input_time {α : Type} [Num α] (text : String) : Bool := Id.run do
  for step in Rs.split text (Rs.pStr " +step ") do
    let words := Rs.words step
    let has := fun (word : String) => words.any (fun (candidate : String) => Rs.startsWith candidate (Rs.pStr word))
    let inverted := words.contains "+inv"
    if ((words.contains "+proj=set") = true) ∧ (¬ (inverted = true)) then
      if (has "+v_4=") = true then
        return false
    else
      if ((words.contains "+proj=helmert") = true) ∨ ((words.contains "+proj=deformation") = true) then
        if (has "+t_epoch=") = true then
          return true
      else
        if (words.contains "+proj=defmodel") = true then
          return true
  return false

def point_motion_name {α : Type} [Num α] (name : String) (source : (Option α)) (target : (Option α)) : String := Id.run do
  let (.some source, .some target) := (source, target)
    | return name
  let base := (Option.map (fun ((base, _) : (String × String)) => base) (Rs.splitOnce name (Rs.pStr " from epoch "))).getD name
  return "{base} from epoch {} to epoch {}"

def push_aux {α : Type} [Num α] (parts : (Array String)) (aux : String) : (Array String) := Id.run do
  let mut parts := parts
  match Rs.splitOnce aux (Rs.pChar '=') with
  | .some (key, value) =>
    parts := parts.push ("+" ++ key ++ "=" ++ value)
  | _ =>
    parts := parts.push ("+" ++ aux)
  return parts

def reject_nested_pipeline {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let mut pipelines := (0 : Int)
  let mut saw_step := false
  for token in Rs.words text do
    let token := Rs.trimStartMatches token (Rs.pChar '+')
    if token = "step" then
      saw_step := true
    if token = "proj=pipeline" then
      pipelines := pipelines + (1 : Int)
      if (pipelines > (1 : Int)) ∧ (saw_step = true) then
        throw (Gen.iso19111.model.FactoryError.Unsupported "PROJBasedOperation::create() failed: nested pipeline")
  return ()

end Gen.iso19111.buildop

namespace Gen.iso19111.model

structure TemporalExtent where
  start : String
  stop : String
deriving Inhabited, Repr, DecidableEq

structure VerticalExtent (α : Type) where
  minimum : α
  maximum : α
  unit : (Gen.iso19111.model.UnitOfMeasure α)
deriving Inhabited

structure ObjectDomain (α : Type) where
  scope : (Option String)
  area : (Option String)
  south : (Option α)
  west : (Option α)
  north : (Option α)
  east : (Option α)
  vertical : (Option (Gen.iso19111.model.VerticalExtent α))
  temporal : (Option Gen.iso19111.model.TemporalExtent)
deriving Inhabited

def Axis.direction' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.direction

def Axis.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

def Measure.convert_to {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) (target : (Gen.iso19111.model.UnitOfMeasure α)) : α := Id.run do
  if Num.eq target.factor (0.0 : α) then
    return self.value
  return (Gen.iso19111.model.Measure.si_value (α := α) self) / target.factor

def ParameterValue.measure {α : Type} [Num α] (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α))

end Gen.iso19111.model

namespace Gen.iso19111.equiv

def CLARKE_1880_MOD {α : Type} [Num α] : String :=
  "Clarke 1880 mod."

inductive IdentifyAxisOrder where
  | Exact
  | Implicit
deriving Inhabited, Repr, DecidableEq
def IdentifyAxisOrder.toIdx : IdentifyAxisOrder → Int
  | .Exact => 0
  | .Implicit => 1

inductive NameComparison where
  | Exact
  | BiggerDifferences
deriving Inhabited, Repr, DecidableEq
def NameComparison.toIdx : NameComparison → Int
  | .Exact => 0
  | .BiggerDifferences => 1

def accent_ascii {α : Type} [Num α] (ch : Char) : (Option Char) := Id.run do
  let mut t'1 : Char := default
  match ch with
  | 'á' | 'ä' =>
    t'1 := 'a'
  | 'ě' | 'è' | 'é' | 'ë' =>
    t'1 := 'e'
  | 'í' =>
    t'1 := 'i'
  | 'ô' | 'ö' =>
    t'1 := 'o'
  | 'ç' =>
    t'1 := 'c'
  | _ =>
    return none
  return some t'1

end Gen.iso19111.equiv

namespace Gen.iso19111.model

def Axis.meridian' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option (Gen.iso19111.model.Meridian α)) :=
  self.meridian

def Meridian.longitude' {α : Type} [Num α] (self : (Gen.iso19111.model.Meridian α)) : (Gen.iso19111.model.Measure α) :=
  self.longitude

end Gen.iso19111.model

namespace Gen.iso19111.equiv

def meridian_value {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Option α) :=
  Option.map (fun (meridian : (Gen.iso19111.model.Meridian α)) => Gen.iso19111.model.Measure.value' (α := α) (Gen.iso19111.model.Meridian.longitude' (α := α) meridian)) (Gen.iso19111.model.Axis.meridian' (α := α) axis)

def axis_direction_unit {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  ((((decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide (Num.eq (Gen.iso19111.model.Axis.unit' (α := α) left).factor (Gen.iso19111.model.Axis.unit' (α := α) right).factor))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((match ((Gen.iso19111.equiv.meridian_value (α := α)) left), ((Gen.iso19111.equiv.meridian_value (α := α)) right) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))

def same_name {α : Type} [Num α] (left : String) (right : String) : Bool :=
  Rs.eqIgnoreCase left right

end Gen.iso19111.equiv

namespace Gen.iso19111.model

def Axis.abbreviation' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.abbreviation

def Axis.name' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.name

end Gen.iso19111.model

namespace Gen.iso19111.equiv

def axis_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  (((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.Axis.name' (α := α) left) (Gen.iso19111.model.Axis.name' (α := α) right)) && (decide ((Gen.iso19111.model.Axis.abbreviation' (α := α) left) = (Gen.iso19111.model.Axis.abbreviation' (α := α) right)))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((match ((Gen.iso19111.equiv.meridian_value (α := α)) left), ((Gen.iso19111.equiv.meridian_value (α := α)) right) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))

def close_si {α : Type} [Num α] (left : α) (right : α) (max_relative_error : α) : Bool := Id.run do
  if ((Num.isInfinite left) = true) ∧ ((Num.isInfinite right) = true) then
    return decide ((left * right) > (0.0 : α))
  return decide ((Num.abs (left - right)) ≤ (max_relative_error * (Num.abs left)))

def cs_axes_match {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.axis_equivalent (α := α)) left right))

def cs_axes_match_for {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (Gen.iso19111.equiv.cs_axes_match (α := α)) left right
  return (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (let (left_si, right_si) := (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left), Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right)); (decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right))) && (decide ((Num.abs (left_si - right_si)) ≤ ((1.0e-10 : α) * (Num.abs left_si)))))))

def cs_axes_match_refs {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.axis_equivalent (α := α)) left right))

def is_digit_at {α : Type} [Num α] (text : (Array Char)) (idx : Int) : Bool :=
  (Option.map (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.getO text idx)).getD false

def is_ignored_char {α : Type} [Num α] (ch : Char) : Bool :=
  (match ch with | ' ' | '_' | '-' | '/' | '(' | ')' | '.' | '&' | ',' => true | _ => false)

def lower_ascii {α : Type} [Num α] (ch : Char) : Char :=
  Rs.lowerC ch

def matches_at {α : Type} [Num α] (text : (Array Char)) (idx : Int) (needle : String) : Bool :=
  ((Rs.chars needle).mapIdx fun k x => ((k : Int), x)).all (fun ((offset, ch) : (Int × Char)) => (Option.map (fun (c : Char) => decide (((Gen.iso19111.equiv.lower_ascii (α := α)) c) = ((Gen.iso19111.equiv.lower_ascii (α := α)) ch))) (Rs.getO text (idx + offset))).getD false)

def preceded_by {α : Type} [Num α] (text : (Array Char)) (idx : Int) (test : (Char → Bool)) : Bool :=
  (decide (idx > (0 : Int))) && ((Option.map (fun (ch : Char) => test ch) (Rs.getO text (idx - (1 : Int)))).getD false)

def shorten_word {α : Type} [Num α] (ch : Char) (text : (Array Char)) (idx : Int) (word : String) : (Bool × Int) := Id.run do
  let mut idx := idx
  let start := idx
  if ((ch = ((Rs.getO (Rs.chars word) 0).getD '\x00')) ∧ ((((Gen.iso19111.equiv.preceded_by (α := α)) text start (Gen.iso19111.equiv.is_ignored_char (α := α))) = true) ∨ (((Gen.iso19111.equiv.preceded_by (α := α)) text start (fun (c : Char) => Rs.isDigit (Rs.cp c))) = true))) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) text start word) = true) then
    idx := idx + ((Rs.slen word) - (1 : Int))
    return (true, idx)
  return (false, idx)

def skip_word {α : Type} [Num α] (ch : Char) (text : (Array Char)) (idx : Int) (word : String) : (Bool × Int) := Id.run do
  let mut idx := idx
  let start := idx
  if ((ch = ((Rs.getO (Rs.chars word) 0).getD '\x00')) ∧ (((Gen.iso19111.equiv.preceded_by (α := α)) text start (Gen.iso19111.equiv.is_ignored_char (α := α))) = true)) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) text start word) = true) then
    idx := idx + (Rs.slen word)
    return (true, idx)
  return (false, idx)

def equivalent_name_with {α : Type} [Num α] (left : String) (right : String) (comparison : Gen.iso19111.equiv.NameComparison) : Bool := Id.run do
  let bigger := decide (comparison = Gen.iso19111.equiv.NameComparison.BiggerDifferences)
  let a := Rs.chars left
  let b := Rs.chars right
  let at' := fun (text : (Array Char)) (idx : Int) => (Rs.getO text idx).getD '\x00'
  let (i, j) := ((0 : Int), (0 : Int))
  let mut i := i
  let mut j := j
  let (last_a, last_b) := ('\x00', '\x00')
  let mut last_a := last_a
  let mut last_b := last_b
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat a.size)) ∨ (j < (Int.ofNat b.size))) then break
    let mut ca := (Gen.iso19111.equiv.lower_ascii (α := α)) (at' a i)
    let mut cb := (Gen.iso19111.equiv.lower_ascii (α := α)) (at' b j)
    if (((ca = ' ') ∧ ((at' a (i + (1 : Int))) = '+')) ∧ ((at' a (i + (2 : Int))) = ' ')) ∧ ((at' a (i + (3 : Int))) ≠ '\x00') then
      i := i + (3 : Int)
      continue
    if (((cb = ' ') ∧ ((at' b (j + (1 : Int))) = '+')) ∧ ((at' b (j + (2 : Int))) = ' ')) ∧ ((at' b (j + (3 : Int))) ≠ '\x00') then
      j := j + (3 : Int)
      continue
    if (((((Gen.iso19111.equiv.matches_at (α := α)) a i "_IntlFeet") = true) ∧ ((at' a (i + (9 : Int))) = '\x00')) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) b j "_Feet") = true)) ∧ ((at' b (j + (5 : Int))) = '\x00') then
      return true
    if (((((Gen.iso19111.equiv.matches_at (α := α)) a i "_Feet") = true) ∧ ((at' a (i + (5 : Int))) = '\x00')) ∧ (((Gen.iso19111.equiv.matches_at (α := α)) b j "_IntlFeet") = true)) ∧ ((at' b (j + (9 : Int))) = '\x00') then
      return true
    if ((Gen.iso19111.equiv.is_ignored_char (α := α)) ca) = true then
      i := i + (1 : Int)
      continue
    if ((Gen.iso19111.equiv.is_ignored_char (α := α)) cb) = true then
      j := j + (1 : Int)
      continue
    if ((((ca = '1') ∧ (¬ ((Rs.isDigit (Rs.cp last_a)) = true))) ∧ ((at' a (i + (1 : Int))) = '9')) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) a (i + (2 : Int))) = true)) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) a (i + (3 : Int))) = true) then
      i := i + (2 : Int)
      last_a := '9'
      continue
    if ((((cb = '1') ∧ (¬ ((Rs.isDigit (Rs.cp last_b)) = true))) ∧ ((at' b (j + (1 : Int))) = '9')) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) b (j + (2 : Int))) = true)) ∧ (((Gen.iso19111.equiv.is_digit_at (α := α)) b (j + (3 : Int))) = true) then
      j := j + (2 : Int)
      last_b := '9'
      continue
    if bigger = true then
      let (t'1, t'2) := Gen.iso19111.equiv.skip_word (α := α) ca a i "zone"
      i := t'2
      let zone_a := t'1
      let (t'3, t'4) := Gen.iso19111.equiv.skip_word (α := α) cb b j "zone"
      j := t'4
      let zone_b := t'3
      if (zone_a = true) ∨ (zone_b = true) then
        continue
      let (t'5, t'6) := Gen.iso19111.equiv.skip_word (α := α) ca a i "height"
      i := t'6
      let height_a := t'5
      let (t'7, t'8) := Gen.iso19111.equiv.skip_word (α := α) cb b j "height"
      j := t'8
      let height_b := t'7
      if (height_a = true) ∨ (height_b = true) then
        continue
      let (t'9, t'10) := Gen.iso19111.equiv.shorten_word (α := α) ca a i "north"
      i := t'10
      if ¬ (t'9 = true) then
        let (t'11, t'12) := Gen.iso19111.equiv.shorten_word (α := α) ca a i "south"
        i := t'12
      let (t'13, t'14) := Gen.iso19111.equiv.shorten_word (α := α) cb b j "north"
      j := t'14
      if ¬ (t'13 = true) then
        let (t'15, t'16) := Gen.iso19111.equiv.shorten_word (α := α) cb b j "south"
        j := t'16
    match (Gen.iso19111.equiv.accent_ascii (α := α)) ca with
    | .some replacement =>
      ca := replacement
    | _ =>
      pure ()
    match (Gen.iso19111.equiv.accent_ascii (α := α)) cb with
    | .some replacement =>
      cb := replacement
    | _ =>
      pure ()
    if ca ≠ cb then
      return false
    last_a := ca
    last_b := cb
    if ca ≠ '\x00' then
      i := i + (1 : Int)
    if cb ≠ '\x00' then
      j := j + (1 : Int)
  return true

def equivalent_name_bigger_differences {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (Gen.iso19111.equiv.equivalent_name_with (α := α)) left right Gen.iso19111.equiv.NameComparison.BiggerDifferences

def has_prefix_ci {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (Option.map (fun (head : String) => Rs.eqIgnoreCase head prefix') (Rs.getStr text 0 (Rs.slen prefix'))).getD false

def datum_alias_equivalent {α : Type} [Num α] (this : String) (other : String) : Bool :=
  (let same_or_unknown := fun (a : String) (b : String) => ((decide (a = b)) || (decide (a = "unknown"))) || (decide (b = "unknown")); match ((Gen.iso19111.equiv.has_prefix_ci (α := α)) this "D_", (Gen.iso19111.equiv.has_prefix_ci (α := α)) other "D_") with | (true, false) => (let stripped := Rs.sliceStr this (2 : Int) (Rs.slen this); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) stripped other) || (same_or_unknown stripped other)) | (false, true) => (let stripped := Rs.sliceStr other (2 : Int) (Rs.slen other); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) this stripped) || (same_or_unknown this stripped)) | _ => same_or_unknown this other)

def names_equivalent_with {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) (alias : (String → String → Bool)) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (Gen.iso19111.equiv.same_name (α := α)) left right
  return (((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) left right) || (alias left right)) || (match (left, right) with | ("unknown", "unnamed") | ("unnamed", "unknown") => true | _ => false)

def datum_name_equivalent {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.names_equivalent_with (α := α)) left right criterion (Gen.iso19111.equiv.datum_alias_equivalent (α := α))

def direction_and_unit {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  (let scale := Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)); ((decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right)))) ≤ ((1.0e-10 : α) * scale))))

def directions_and_units {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.direction_and_unit (α := α)) left right))

def epoch_equivalent {α : Type} [Num α] (left : (Option α)) (right : (Option α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (left, right) with | (.some left, .some right) => if criterion = Gen.iso19111.equiv.Equivalence.Strict then (decide (Num.eq left right)) else ((Gen.iso19111.equiv.close_si (α := α)) left right (1.0e-10 : α)) | (.none, .none) => true | _ => decide (criterion ≠ Gen.iso19111.equiv.Equivalence.Strict)

end Gen.iso19111.equiv

namespace Gen.iso19111.model

def UnitOfMeasure.eq {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (other : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  decide (self.name = other.name)

def Measure.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.Measure α)) : Bool :=
  (decide (Num.eq a.value b.value)) && (Gen.iso19111.model.UnitOfMeasure.eq (α := α) a.unit b.unit)

end Gen.iso19111.model

namespace Gen.iso19111.equiv

def measure_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Measure α)) (right : (Gen.iso19111.model.Measure α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then (decide ((Gen.iso19111.model.Measure.beq (α := α) left right) = true)) else ((Gen.iso19111.equiv.close_si (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) left) (Gen.iso19111.model.Measure.si_value (α := α) right) (1.0e-10 : α))

def never_alias {α : Type} [Num α] (_ : String) (_ : String) : Bool :=
  false

def object_name_equivalent {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.names_equivalent_with (α := α)) left right criterion (Gen.iso19111.equiv.never_alias (α := α))

end Gen.iso19111.equiv

namespace Gen.iso19111.model

def Parameter.code' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.code

def Parameter.name' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.name

def Parameter.value' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : (Gen.iso19111.model.ParameterValue α) :=
  self.value

end Gen.iso19111.model

namespace Gen.iso19111.equiv

def parameter_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) : Bool :=
  ((decide ((Gen.iso19111.model.Parameter.code' (α := α) left) = (Gen.iso19111.model.Parameter.code' (α := α) right))) && (decide ((Gen.iso19111.model.Parameter.name' (α := α) left) = (Gen.iso19111.model.Parameter.name' (α := α) right)))) && (match (Gen.iso19111.model.Parameter.value' (α := α) left, Gen.iso19111.model.Parameter.value' (α := α) right) with | (Gen.iso19111.model.ParameterValue.Measure left, Gen.iso19111.model.ParameterValue.Measure right) => (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left) (Gen.iso19111.model.Measure.value' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right)))) | (Gen.iso19111.model.ParameterValue.String left, Gen.iso19111.model.ParameterValue.String right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Integer left, Gen.iso19111.model.ParameterValue.Integer right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Filename left, Gen.iso19111.model.ParameterValue.Filename right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Boolean left, Gen.iso19111.model.ParameterValue.Boolean right) => decide (left = right) | _ => false)

def parameter_value_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) : Bool :=
  match (Gen.iso19111.model.Parameter.value' (α := α) left, Gen.iso19111.model.Parameter.value' (α := α) right) with | (Gen.iso19111.model.ParameterValue.Measure left, Gen.iso19111.model.ParameterValue.Measure right) => (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left) (Gen.iso19111.model.Measure.value' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right)))) | _ => false

def proj_extensions_equivalent {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (let options := fun (text : String) => (Id.run do
          let mut options := (Rs.words text).map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+'))
          options := Rs.sortBy Rs.cmpS options
          return options); decide ((options left) = (options right)))

def same_epoch {α : Type} [Num α] (left : (Option α)) (right : (Option α)) : Bool :=
  match (left, right) with | (.some left, .some right) => decide (Num.eq left right) | (.none, .none) => true | _ => false

def spherical_method_pair {α : Type} [Num α] (left : String) (right : String) : Bool :=
  match (left, right) with | ("1027", "9820") | ("9820", "1027") | ("1029", "1028") | ("1028", "1029") => true | _ => false

end Gen.iso19111.equiv

namespace Gen.iso19111.model

structure BoundingBox (α : Type) where
  west : α
  south : α
  east : α
  north : α
deriving Inhabited

def UnitOfMeasure.grad {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "grad", factor := (Num.pi : α) / (200.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9105" } : (Gen.iso19111.model.UnitOfMeasure α))

def Parameter.code_space' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.code_space

def BoundingBox.contains {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : Bool := Id.run do
  let (w, e, s, n) := (self.west, self.east, self.south, self.north)
  let (ow, oe) := (other.west, other.east)
  if ¬ ((s ≤ other.south) ∧ (n ≥ other.north)) then
    return false
  if (Num.eq w (-180.0 : α)) ∧ (Num.eq e (180.0 : α)) then
    return decide (¬ Num.eq ow oe)
  if (Num.eq ow (-180.0 : α)) ∧ (Num.eq oe (180.0 : α)) then
    return false
  if w < e then
    return ((decide (ow < oe)) && (decide (w ≤ ow))) && (decide (e ≥ oe))
  else
    if ow < oe then
      return (decide (ow ≥ w)) || (decide (oe ≤ e))
    else
      return (decide (w ≤ ow)) && (decide (e ≥ oe))

def ObjectDomain.bounding_box {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← self.west
  let t'2 ← self.south
  let t'3 ← self.east
  let t'4 ← self.north
  some ({ west := t'1, south := t'2, east := t'3, north := t'4 } : (Gen.iso19111.model.BoundingBox α))

partial def BoundingBox.intersects {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : Bool := Id.run do
  let (w, e) := (self.west, self.east)
  let (ow, oe) := (other.west, other.east)
  if (self.north < other.south) ∨ (self.south > other.north) then
    return false
  if ((Num.eq w (-180.0 : α)) ∧ (Num.eq e (180.0 : α))) ∧ (ow > oe) then
    return true
  if ((Num.eq ow (-180.0 : α)) ∧ (Num.eq oe (180.0 : α))) ∧ (w > e) then
    return true
  if w ≤ e then
    if ow ≤ oe then
      return decide ((Num.max w ow) < (Num.min e oe))
    if (ow > (180.0 : α)) ∨ (oe < (-180.0 : α)) then
      return false
    let east_part := ({ other with west := ow, east := (180.0 : α) } : (Gen.iso19111.model.BoundingBox α))
    let west_part := ({ other with west := (-180.0 : α), east := oe } : (Gen.iso19111.model.BoundingBox α))
    return (Gen.iso19111.model.BoundingBox.intersects (α := α) self east_part) || (Gen.iso19111.model.BoundingBox.intersects (α := α) self west_part)
  if ow ≤ oe then
    return Gen.iso19111.model.BoundingBox.intersects (α := α) other self
  return true

def BoundingBox.pseudo_area {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α := Id.run do
  let mut east := self.east
  if self.west > east then
    east := east + (360.0 : α)
  return (east - self.west) * ((Num.sin (Rs.toRadians self.north)) - (Num.sin (Rs.toRadians self.south)))

def BoundingBox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.iso19111.model.BoundingBox α) :=
  ({ west := west, south := south, east := east, north := north } : (Gen.iso19111.model.BoundingBox α))

partial def BoundingBox.intersection {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) := Id.run do
  let (w, e, s, n) := (self.west, self.east, self.south, self.north)
  let (ow, oe, os, on) := (other.west, other.east, other.south, other.north)
  if (n < os) ∨ (s > on) then
    return none
  if ((Num.eq w (-180.0 : α)) ∧ (Num.eq e (180.0 : α))) ∧ (ow > oe) then
    return some ((Gen.iso19111.model.BoundingBox.new (α := α)) ow (Num.max s os) oe (Num.min n on))
  if ((Num.eq ow (-180.0 : α)) ∧ (Num.eq oe (180.0 : α))) ∧ (w > e) then
    return some ((Gen.iso19111.model.BoundingBox.new (α := α)) w (Num.max s os) e (Num.min n on))
  if w ≤ e then
    if ow ≤ oe then
      let res_w := Num.max w ow
      let res_e := Num.min e oe
      return if (decide (res_w < res_e)) then some ((Gen.iso19111.model.BoundingBox.new (α := α)) res_w (Num.max s os) res_e (Num.min n on)) else none
    if (ow > (180.0 : α)) ∨ (oe < (-180.0 : α)) then
      return none
    let inter1 := Gen.iso19111.model.BoundingBox.intersection (α := α) self ((Gen.iso19111.model.BoundingBox.new (α := α)) ow os (180.0 : α) on)
    let inter2 := Gen.iso19111.model.BoundingBox.intersection (α := α) self ((Gen.iso19111.model.BoundingBox.new (α := α)) (-180.0 : α) os oe on)
    match (inter1, inter2) with
    | (.none, inter2) =>
      return inter2
    | (inter1, .none) =>
      return inter1
    | (.some first, .some second) =>
      return some (if (first.east - first.west) > (second.east - second.west) then first else second)
  if ow ≤ oe then
    return Gen.iso19111.model.BoundingBox.intersection (α := α) other self
  return some ((Gen.iso19111.model.BoundingBox.new (α := α)) (Num.max w ow) (Num.max s os) (Num.min e oe) (Num.min n on))

def BoundingBox.extent_intersection {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) := Id.run do
  if (Gen.iso19111.model.BoundingBox.contains (α := α) self other) = true then
    return some other
  if (Gen.iso19111.model.BoundingBox.contains (α := α) other self) = true then
    return some self
  return Gen.iso19111.model.BoundingBox.intersection (α := α) self other

def ObjectDomain.from_bounding_box {α : Type} [Num α] (bbox : (Gen.iso19111.model.BoundingBox α)) : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := none, south := some bbox.south, west := some bbox.west, north := some bbox.north, east := some bbox.east, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

structure Identifier where
  code_space : String
  code : String
  version : (Option String)
  authority_citation : (Option String)
  uri : (Option String)
  description : (Option String)
deriving Inhabited, Repr, DecidableEq

def UnitOfMeasure.foot {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "foot", factor := (0.3048 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9002" } : (Gen.iso19111.model.UnitOfMeasure α))

end Gen.iso19111.model

namespace Gen.iso19111.metadata

structure Citation where
  title : (Option String)
deriving Inhabited, Repr, DecidableEq

def Citation.new {α : Type} [Num α] (title : String) : Gen.iso19111.metadata.Citation :=
  ({ title := some title } : Gen.iso19111.metadata.Citation)

def Citation.title' {α : Type} [Num α] (self : Gen.iso19111.metadata.Citation) : (Option String) :=
  self.title

structure DataEpoch (α : Type) where
  coordinate_epoch : (Gen.iso19111.model.Measure α)
deriving Inhabited

def DataEpoch.beq {α : Type} [Num α] (a b : (Gen.iso19111.metadata.DataEpoch α)) : Bool :=
  (Gen.iso19111.model.Measure.beq (α := α) a.coordinate_epoch b.coordinate_epoch)

def DataEpoch.coordinate_epoch' {α : Type} [Num α] (self : (Gen.iso19111.metadata.DataEpoch α)) : (Gen.iso19111.model.Measure α) :=
  self.coordinate_epoch

def DataEpoch.new {α : Type} [Num α] (coordinate_epoch : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.metadata.DataEpoch α) :=
  ({ coordinate_epoch := coordinate_epoch } : (Gen.iso19111.metadata.DataEpoch α))

structure Extent (α : Type) where
  description : (Option String)
  geographic : (Array (Gen.iso19111.model.BoundingBox α))
  vertical : (Array (Gen.iso19111.model.VerticalExtent α))
  temporal : (Array Gen.iso19111.model.TemporalExtent)
deriving Inhabited

end Gen.iso19111.metadata

namespace Gen.iso19111.model

def BoundingBox.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.BoundingBox α)) : Bool :=
  (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

def VerticalExtent.eq {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) (other : (Gen.iso19111.model.VerticalExtent α)) : Bool :=
  ((((decide (Num.eq self.minimum other.minimum)) && (decide (Num.eq self.maximum other.maximum))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) self.unit) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) other.unit)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) self.unit) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) other.unit)))) && (decide (Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) self.unit) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) other.unit)))

end Gen.iso19111.model

namespace Gen.iso19111.metadata

def Extent.beq {α : Type} [Num α] (a b : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (decide (a.description = b.description)) && (a.geographic.size == b.geographic.size && (a.geographic.zip b.geographic).all fun x => (Gen.iso19111.model.BoundingBox.beq (α := α) x.1 x.2)) && (a.vertical.size == b.vertical.size && (a.vertical.zip b.vertical).all fun x => (Gen.iso19111.model.VerticalExtent.eq (α := α) x.1 x.2)) && (decide (a.temporal = b.temporal))

def Extent.contains {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  match (self.geographic, other.geographic) with | (#[left], #[right]) => Gen.iso19111.model.BoundingBox.contains (α := α) left right | _ => true

def Extent.create {α : Type} [Num α] (description : (Option String)) (geographic : (Array (Gen.iso19111.model.BoundingBox α))) (vertical : (Array (Gen.iso19111.model.VerticalExtent α))) (temporal : (Array Gen.iso19111.model.TemporalExtent)) : (Gen.iso19111.metadata.Extent α) :=
  ({ description := description, geographic := geographic, vertical := vertical, temporal := temporal } : (Gen.iso19111.metadata.Extent α))

def Extent.description' {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) : (Option String) :=
  self.description

def Extent.geographic_elements {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) : (Array (Gen.iso19111.model.BoundingBox α)) :=
  self.geographic

def Extent.intersection {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : (Option (Gen.iso19111.metadata.Extent α)) := do
  let (t'1, t'2) := (self.geographic, other.geographic)
    | return (← none)
  let left := Rs.idx t'1 0
  let right := Rs.idx t'2 0
  if (Gen.iso19111.metadata.Extent.contains (α := α) self other) = true then
    return (← some other)
  if (Gen.iso19111.metadata.Extent.contains (α := α) other self) = true then
    return (← some self)
  let t'3 ← Gen.iso19111.model.BoundingBox.intersection (α := α) left right
  let common := t'3
  some ((Gen.iso19111.metadata.Extent.create (α := α)) none #[common] #[] #[])

def Extent.intersects {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  match (self.geographic, other.geographic) with | (#[left], #[right]) => Gen.iso19111.model.BoundingBox.intersects (α := α) left right | _ => true

def Extent.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (((decide (self.description = other.description)) && (decide ((self.geographic.size == other.geographic.size && (self.geographic.zip other.geographic).all fun x => (Gen.iso19111.model.BoundingBox.beq (α := α) x.1 x.2)) = true))) && (decide ((Int.ofNat self.vertical.size) = (Int.ofNat other.vertical.size)))) && (decide ((Int.ofNat self.temporal.size) = (Int.ofNat other.temporal.size)))

end Gen.iso19111.metadata

namespace Gen.iso19111.model

def Axis.create {α : Type} [Num α] (name : String) (abbreviation : String) (direction : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) :=
  (Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction unit

def Axis.maximum_value {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option α) :=
  self.maximum

def Axis.minimum_value {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option α) :=
  self.minimum

def Axis.range_meaning' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option String) :=
  self.range_meaning

def Axis.with_meridian {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) (meridian : (Gen.iso19111.model.Meridian α)) : (Gen.iso19111.model.Axis α) := Id.run do
  let mut self := self
  self := ({ self with meridian := some meridian } : (Gen.iso19111.model.Axis α))
  return self

def BoundingBox.east_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.east

def BoundingBox.north_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.north

def BoundingBox.south_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.south

def BoundingBox.west_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.west

def Conversion.parameter {α : Type} [Num α] (name : String) (code_space : String) (code : String) (value : (Gen.iso19111.model.ParameterValue α)) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := code_space, code := code, value := value } : (Gen.iso19111.model.Parameter α))

inductive EllipsoidShape (α : Type) where
  | Sphere
  | InverseFlattening (f0 : α)
  | SemiMinorAxis (f0 : (Gen.iso19111.model.Measure α))
deriving Inhabited

def EllipsoidShape.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.EllipsoidShape α)) : Bool :=
  match a, b with
  | .Sphere , .Sphere  => true
  | .InverseFlattening x0, .InverseFlattening y0 => (decide (Num.eq x0 y0))
  | .SemiMinorAxis x0, .SemiMinorAxis y0 => (Gen.iso19111.model.Measure.beq (α := α) x0 y0)
  | _, _ => false

def FactoryError.missing {α : Type} [Num α] (object : String) (authority : String) (code : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.NotFound object authority code

def FactoryError.wrap {α : Type} [Num α] (object : String) (authority : String) (code : String) (detail : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Factory object authority code detail

structure ForwardFields (α : Type) where
  version : (Option String)
  accuracy_text : (Option String)
  unit_change : (Option (Array (Gen.iso19111.model.Parameter α)))
deriving Inhabited

def Identifier.authority {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option Gen.iso19111.metadata.Citation) :=
  Option.map (fun (title : String) => (Gen.iso19111.metadata.Citation.new (α := α)) title) self.authority_citation

def Identifier.code' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : String :=
  self.code

def Identifier.code_space' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : String :=
  self.code_space

def Identifier.new {α : Type} [Num α] (code_space : String) (code : String) : Gen.iso19111.model.Identifier :=
  ({ code_space := code_space, code := code, version := none, authority_citation := none, uri := none, description := none } : Gen.iso19111.model.Identifier)

def Identifier.create {α : Type} [Num α] (code : String) : Gen.iso19111.model.Identifier :=
  (Gen.iso19111.model.Identifier.new (α := α)) "" code

def Identifier.description' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.description

def Identifier.uri' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.uri

def Identifier.version' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.version

def Identifier.with_authority {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (citation : Gen.iso19111.metadata.Citation) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with authority_citation := citation.title } : Gen.iso19111.model.Identifier)
  return self

def Identifier.with_code_space {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (code_space : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with code_space := code_space } : Gen.iso19111.model.Identifier)
  return self

def Identifier.with_description {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (description : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with description := some description } : Gen.iso19111.model.Identifier)
  return self

def Identifier.with_version {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (version : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  let version := version
  if ¬ (version.isEmpty = true) then
    self := ({ self with version := some version } : Gen.iso19111.model.Identifier)
  return self

def Measure.convert_to_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) (target : (Gen.iso19111.model.UnitOfMeasure α)) : α :=
  Gen.iso19111.model.Measure.convert_to (α := α) self target

def Measure.new {α : Type} [Num α] (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α))

def Meridian.create {α : Type} [Num α] (longitude : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.Meridian α) :=
  ({ longitude := longitude } : (Gen.iso19111.model.Meridian α))

def ObjectDomain.area' {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  self.area

def ObjectDomain.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  (decide (a.scope = b.scope)) && (decide (a.area = b.area)) && (match a.south, b.south with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.west, b.west with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.north, b.north with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.east, b.east with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.vertical, b.vertical with | some x, some y => (Gen.iso19111.model.VerticalExtent.eq (α := α) x y) | none, none => true | _, _ => false) && (decide (a.temporal = b.temporal))

def ObjectDomain.description {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  Gen.iso19111.model.ObjectDomain.area' (α := α) self

def ObjectDomain.east_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.east

def same_optional {α : Type} [Num α] (left : (Option α)) (right : (Option α)) : Bool :=
  match (left, right) with | (.some left, .some right) => decide (Num.eq left right) | (.none, .none) => true | _ => false

def ObjectDomain.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  ((((decide (self.area = other.area)) && ((Gen.iso19111.model.same_optional (α := α)) self.south other.south)) && ((Gen.iso19111.model.same_optional (α := α)) self.west other.west)) && ((Gen.iso19111.model.same_optional (α := α)) self.north other.north)) && ((Gen.iso19111.model.same_optional (α := α)) self.east other.east)

def ObjectDomain.north_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.north

def ObjectDomain.scope' {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  self.scope

def ObjectDomain.south_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.south

def ObjectDomain.temporal_extent {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option Gen.iso19111.model.TemporalExtent) :=
  self.temporal

def ObjectDomain.vertical_extent {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.VerticalExtent α)) :=
  self.vertical

def ObjectDomain.west_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.west

def ObjectDomain.with_scope {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) (scope : String) : (Gen.iso19111.model.ObjectDomain α) := Id.run do
  let mut self := self
  self := ({ self with scope := some scope } : (Gen.iso19111.model.ObjectDomain α))
  return self

def ParameterValue.boolean_false {α : Type} [Num α] : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Boolean false

def ParameterValue.boolean_true {α : Type} [Num α] : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Boolean true

def ParameterValue.filename {α : Type} [Num α] (value : _root_.String) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Filename value

def ParameterValue.integer {α : Type} [Num α] (value : Int) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Integer value

def ParameterValue.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (self, other) with | (Gen.iso19111.model.ParameterValue.Measure left, Gen.iso19111.model.ParameterValue.Measure right) => (Gen.iso19111.buildop.measures_equivalent (α := α)) left right criterion | (Gen.iso19111.model.ParameterValue.String left, Gen.iso19111.model.ParameterValue.String right) | (Gen.iso19111.model.ParameterValue.Filename left, Gen.iso19111.model.ParameterValue.Filename right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Integer left, Gen.iso19111.model.ParameterValue.Integer right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Boolean left, Gen.iso19111.model.ParameterValue.Boolean right) => decide (left = right) | _ => false

def ParameterValue.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) : Bool :=
  Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

def ParameterValue.string {α : Type} [Num α] (value : _root_.String) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.String value

inductive ProjBasedKind where
  | HorizVertical
  | HorizVerticalHoriz
  | HorizNullVertical
deriving Inhabited, Repr, DecidableEq
def ProjBasedKind.toIdx : ProjBasedKind → Int
  | .HorizVertical => 0
  | .HorizVerticalHoriz => 1
  | .HorizNullVertical => 2

inductive RealizationMethod where
  | Levelling
  | Geoid
  | Tidal
deriving Inhabited, Repr, DecidableEq
def RealizationMethod.toIdx : RealizationMethod → Int
  | .Levelling => 0
  | .Geoid => 1
  | .Tidal => 2

inductive StepSide where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def StepSide.toIdx : StepSide → Int
  | .Source => 0
  | .Target => 1

def TemporalExtent.start' {α : Type} [Num α] (self : Gen.iso19111.model.TemporalExtent) : String :=
  self.start

def TemporalExtent.stop' {α : Type} [Num α] (self : Gen.iso19111.model.TemporalExtent) : String :=
  self.stop

def UnitOfMeasure.code' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.code

def UnitOfMeasure.code_space' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.code_space

def UnitOfMeasure.none' {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.None, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

def UnitOfMeasure.radian {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "radian", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

def UnitOfMeasure.same_name {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (other : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  decide (self.name = other.name)

def UnitOfMeasure.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (code_space : String) (code : String) : (Gen.iso19111.model.UnitOfMeasure α) := Id.run do
  let mut self := self
  self := ({ self with code_space := code_space } : (Gen.iso19111.model.UnitOfMeasure α))
  self := ({ self with code := code } : (Gen.iso19111.model.UnitOfMeasure α))
  return self

def UnitOfMeasure.year {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "year", factor := (31557600.0 : α), kind := Gen.iso19111.model.UnitKind.Time, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

def VerticalExtent.maximum' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : α :=
  self.maximum

def VerticalExtent.minimum' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : α :=
  self.minimum

def VerticalExtent.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

def ensemble_name_as_datum {α : Type} [Num α] (name : String) : (Option String) :=
  match name with | "World Geodetic System 1984 ensemble" => some "World Geodetic System 1984" | "European Terrestrial Reference System 1989 ensemble" => some "European Terrestrial Reference System 1989" | "Greenland Reference 1996 ensemble" => some "Greenland 1996" | _ => none

def proj_wording {α : Type} [Num α] (message : String) : String :=
  match ((Rs.stripSuffix message (Rs.pChar ')')).bind (fun (head : String) => Rs.splitOnce head (Rs.pStr " not found ("))) with | .some (kind, code) => ((Rs.lower kind) ++ " not found: " ++ code) | .none => message

end Gen.iso19111.model

end ProjModel
