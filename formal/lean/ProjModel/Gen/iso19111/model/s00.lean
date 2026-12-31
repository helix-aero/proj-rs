-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.compat

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.model.Identifier where
  code_space : String
  code : String
  version : (Option String)
  authority_citation : (Option String)
  uri : (Option String)
  description : (Option String)
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.model.TemporalExtent where
  start : String
  stop : String
deriving Inhabited, Repr, DecidableEq

inductive Gen.iso19111.model.UnitKind where
  | Linear
  | Angular
  | Scale
  | Time
  | Parametric
  | None
  | Unknown
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.model.UnitKind.toIdx : Gen.iso19111.model.UnitKind → Int
  | .Linear => 0
  | .Angular => 1
  | .Scale => 2
  | .Time => 3
  | .Parametric => 4
  | .None => 5
  | .Unknown => 6

structure Gen.iso19111.model.UnitOfMeasure (α : Type) where
  name : String
  factor : α
  kind : Gen.iso19111.model.UnitKind
  code_space : String
  code : String
deriving Inhabited

structure Gen.iso19111.model.VerticalExtent (α : Type) where
  minimum : α
  maximum : α
  unit : (Gen.iso19111.model.UnitOfMeasure α)
deriving Inhabited

structure Gen.iso19111.model.ObjectDomain (α : Type) where
  scope : (Option String)
  area : (Option String)
  south : (Option α)
  west : (Option α)
  north : (Option α)
  east : (Option α)
  vertical : (Option (Gen.iso19111.model.VerticalExtent α))
  temporal : (Option Gen.iso19111.model.TemporalExtent)
deriving Inhabited

inductive Gen.iso19111.model.ProjBasedKind where
  | HorizVertical
  | HorizVerticalHoriz
  | HorizNullVertical
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.model.ProjBasedKind.toIdx : Gen.iso19111.model.ProjBasedKind → Int
  | .HorizVertical => 0
  | .HorizVerticalHoriz => 1
  | .HorizNullVertical => 2

structure Gen.iso19111.model.Measure (α : Type) where
  value : α
  unit : (Gen.iso19111.model.UnitOfMeasure α)
deriving Inhabited

inductive Gen.iso19111.model.ParameterValue (α : Type) where
  | Measure (f0 : (Gen.iso19111.model.Measure α))
  | String (f0 : _root_.String)
  | Integer (f0 : Int)
  | Filename (f0 : _root_.String)
  | Boolean (f0 : Bool)
deriving Inhabited

structure Gen.iso19111.model.Parameter (α : Type) where
  name : String
  code_space : String
  code : String
  value : (Gen.iso19111.model.ParameterValue α)
deriving Inhabited

structure Gen.iso19111.model.ForwardFields (α : Type) where
  version : (Option String)
  accuracy_text : (Option String)
  unit_change : (Option (Array (Gen.iso19111.model.Parameter α)))
deriving Inhabited

structure Gen.iso19111.model.Meridian (α : Type) where
  longitude : (Gen.iso19111.model.Measure α)
deriving Inhabited

structure Gen.iso19111.model.Axis (α : Type) where
  name : String
  abbreviation : String
  direction : String
  unit : (Gen.iso19111.model.UnitOfMeasure α)
  meridian : (Option (Gen.iso19111.model.Meridian α))
  minimum : (Option α)
  maximum : (Option α)
  range_meaning : (Option String)
deriving Inhabited

inductive Gen.iso19111.model.RealizationMethod where
  | Levelling
  | Geoid
  | Tidal
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.model.RealizationMethod.toIdx : Gen.iso19111.model.RealizationMethod → Int
  | .Levelling => 0
  | .Geoid => 1
  | .Tidal => 2

inductive Gen.iso19111.model.FactoryError where
  | NotFound (object : String) (authority : String) (code : String)
  | Factory (object : String) (authority : String) (code : String) (detail : String)
  | Sql (f0 : String)
  | Format (f0 : String)
  | Invalid (f0 : String)
  | Unsupported (f0 : String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.model.FactoryError.fmt {α : Type} [Num α] (self : Gen.iso19111.model.FactoryError) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.iso19111.model.FactoryError.NotFound object authority code =>
    let t'2 := f
    f := f ++ (object ++ " not found (" ++ authority ++ ":" ++ code ++ ")")
    .ok ()
    return f
  | Gen.iso19111.model.FactoryError.Factory object authority code detail =>
    let t'4 := f
    f := f ++ (object ++ " " ++ authority ++ ":" ++ code ++ ": " ++ detail)
    .ok ()
    return f
  | Gen.iso19111.model.FactoryError.Sql detail | Gen.iso19111.model.FactoryError.Format detail | Gen.iso19111.model.FactoryError.Invalid detail | Gen.iso19111.model.FactoryError.Unsupported detail =>
    let t'6 := f
    f := f ++ detail
    .ok ()
    return f

@[nospecialize] def Gen.iso19111.model.ObjectDomain.area' {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  self.area

structure Gen.iso19111.model.BoundingBox (α : Type) where
  west : α
  south : α
  east : α
  north : α
deriving Inhabited

@[nospecialize] def Gen.iso19111.model.BoundingBox.east_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.east

@[nospecialize] def Gen.iso19111.model.BoundingBox.north_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.north

@[nospecialize] def Gen.iso19111.model.BoundingBox.south_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.south

@[nospecialize] def Gen.iso19111.model.BoundingBox.west_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α :=
  self.west

@[nospecialize] def Gen.iso19111.model.ObjectDomain.bounding_box {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← self.west
  let t'2 ← self.south
  let t'3 ← self.east
  let t'4 ← self.north
  some ({ west := t'1, south := t'2, east := t'3, north := t'4 } : (Gen.iso19111.model.BoundingBox α))

@[nospecialize] def Gen.iso19111.model.FactoryError.missing {α : Type} [Num α] (object : String) (authority : String) (code : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.NotFound object authority code

@[nospecialize] def Gen.iso19111.model.FactoryError.wrap {α : Type} [Num α] (object : String) (authority : String) (code : String) (detail : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Factory object authority code detail

@[nospecialize] def Gen.iso19111.model.Axis.new {α : Type} [Num α] (name : String) (abbreviation : String) (direction : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) :=
  ({ name := name, abbreviation := abbreviation, direction := direction, unit := unit, meridian := none, minimum := none, maximum := none, range_meaning := none } : (Gen.iso19111.model.Axis α))

@[nospecialize] def Gen.iso19111.model.Identifier.new {α : Type} [Num α] (code_space : String) (code : String) : Gen.iso19111.model.Identifier :=
  ({ code_space := code_space, code := code, version := none, authority_citation := none, uri := none, description := none } : Gen.iso19111.model.Identifier)

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.degree {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "degree", factor := (Num.pi : α) / (180.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9122" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.ensemble_name_as_datum {α : Type} [Num α] (name : String) : (Option String) :=
  match name with | "World Geodetic System 1984 ensemble" => some "World Geodetic System 1984" | "European Terrestrial Reference System 1989 ensemble" => some "European Terrestrial Reference System 1989" | "Greenland Reference 1996 ensemble" => some "Greenland 1996" | _ => none

@[nospecialize] def Gen.iso19111.model.Axis.meridian' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option (Gen.iso19111.model.Meridian α)) :=
  self.meridian

@[nospecialize] def Gen.iso19111.model.Measure.value' {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : α :=
  self.value

@[nospecialize] def Gen.iso19111.model.Meridian.longitude' {α : Type} [Num α] (self : (Gen.iso19111.model.Meridian α)) : (Gen.iso19111.model.Measure α) :=
  self.longitude

@[nospecialize] def Gen.iso19111.model.Axis.abbreviation' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.abbreviation

@[nospecialize] def Gen.iso19111.model.Axis.direction' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.direction

@[nospecialize] def Gen.iso19111.model.Axis.name' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : String :=
  self.name

@[nospecialize] def Gen.iso19111.model.Axis.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.name' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.name

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.conversion_to_si {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : α :=
  self.factor

@[nospecialize] def Gen.iso19111.model.Measure.si_value {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : α :=
  self.value * self.unit.factor

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.eq {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (other : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (let scale := Num.max (Num.abs self.factor) (Num.abs other.factor); (decide (self.name = other.name)) && (decide ((Num.abs (self.factor - other.factor)) ≤ ((1.0e-10 : α) * scale))))

@[nospecialize] def Gen.iso19111.model.Measure.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.Measure α)) : Bool :=
  (decide (Num.eq a.value b.value)) && (Gen.iso19111.model.UnitOfMeasure.eq (α := α) a.unit b.unit)

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.unity {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "unity", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.Measure.scale {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.unity (α := α) } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.Identifier.code' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : String :=
  self.code

@[nospecialize] def Gen.iso19111.model.Identifier.code_space' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : String :=
  self.code_space

@[nospecialize] def Gen.iso19111.model.Measure.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

@[nospecialize] def Gen.iso19111.model.Parameter.code' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.code

@[nospecialize] def Gen.iso19111.model.Parameter.name' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.name

@[nospecialize] def Gen.iso19111.model.Parameter.value' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : (Gen.iso19111.model.ParameterValue α) :=
  self.value

@[nospecialize] def Gen.iso19111.model.Measure.convert_to {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) (target : (Gen.iso19111.model.UnitOfMeasure α)) : α := Id.run do
  if Num.eq target.factor (0.0 : α) then
    return self.value
  return (Gen.iso19111.model.Measure.si_value (α := α) self) / target.factor

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.kind' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : Gen.iso19111.model.UnitKind :=
  self.kind

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.metre {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "metre", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9001" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.ParameterValue.scale {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.scale (α := α)) value)

@[nospecialize] def Gen.iso19111.model.Parameter.code_space' {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : String :=
  self.code_space

@[nospecialize] def Gen.iso19111.model.Measure.new {α : Type} [Num α] (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.new {α : Type} [Num α] (name : String) (factor : α) (kind : Gen.iso19111.model.UnitKind) : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := name, factor := factor, kind := kind, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.ParameterValue.filename {α : Type} [Num α] (value : _root_.String) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Filename value

@[nospecialize] def Gen.iso19111.model.Identifier.with_version {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (version : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  let version'1 := version
  if ¬ (version'1.isEmpty = true) then
    self := ({ self with version := some version'1 } : Gen.iso19111.model.Identifier)
  return self

@[nospecialize] def Gen.iso19111.model.NOT_ALLOWED_PARTS {α : Type} [Num α] : String :=
  "components of the compound CRS do not belong to one of the allowed combinations of http://docs.opengeospatial.org/as/18-005r5/18-005r5.html#34"

inductive Gen.iso19111.model.PartKind where
  | Horizontal
  | Geodetic
  | Engineering
  | Vertical
  | Temporal
  | Parametric
  | Compound
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.model.PartKind.toIdx : Gen.iso19111.model.PartKind → Int
  | .Horizontal => 0
  | .Geodetic => 1
  | .Engineering => 2
  | .Vertical => 3
  | .Temporal => 4
  | .Parametric => 5
  | .Compound => 6

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.same_name {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (other : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  decide (self.name = other.name)

inductive Gen.iso19111.model.EllipsoidShape (α : Type) where
  | Sphere
  | InverseFlattening (f0 : α)
  | SemiMinorAxis (f0 : (Gen.iso19111.model.Measure α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.model.Measure.length {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.grad {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "grad", factor := (Num.pi : α) / (200.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9105" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.BoundingBox.contains {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : Bool := Id.run do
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

@[nospecialize] def Gen.iso19111.model.BoundingBox.new {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Gen.iso19111.model.BoundingBox α) :=
  ({ west := west, south := south, east := east, north := north } : (Gen.iso19111.model.BoundingBox α))

@[nospecialize] def Gen.iso19111.model.BoundingBox.create {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.BoundingBox α)) := do
  if ((((Num.isNan west) = true) ∨ ((Num.isNan south) = true)) ∨ ((Num.isNan east) = true)) ∨ ((Num.isNan north) = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "a bounding box bound is NaN")
  if south > north then
    throw (Gen.iso19111.model.FactoryError.Invalid "the south bound of a bounding box is north of its north bound")
  let (west'1, east'2) := (west, east)
  let mut west'1 := west'1
  let mut east'2 := east'2
  if Num.eq west'1 east'2 then
    if west'1 > (-180.0 : α) then
      west'1 := (Gen.compat.next_down (α := α)) west'1
    if east'2 < (180.0 : α) then
      east'2 := (Gen.compat.next_up (α := α)) east'2
  let (south'3, north'4) := (south, north)
  let mut south'3 := south'3
  let mut north'4 := north'4
  if Num.eq south'3 north'4 then
    if south'3 > (-90.0 : α) then
      south'3 := (Gen.compat.next_down (α := α)) south'3
    if north'4 < (90.0 : α) then
      north'4 := (Gen.compat.next_up (α := α)) north'4
  return (Gen.iso19111.model.BoundingBox.new (α := α)) west'1 south'3 east'2 north'4

@[nospecialize] def Gen.iso19111.model.BoundingBox.crosses_antimeridian {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : Bool :=
  (decide (self.west > self.east)) && ((decide (self.west < (180.0 : α))) || (decide (self.east > (-180.0 : α))))

@[nospecialize] def Gen.iso19111.model.BoundingBox.overlap.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)), (Option (Gen.iso19111.model.BoundingBox α))) (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) := Id.run do
  let (w, e, s, n) := (self.west, self.east, self.south, self.north)
  let (ow, oe, os, on) := (other.west, other.east, other.south, other.north)
  if (n < os) ∨ (s > on) then
    return none
  if ((Num.eq w (-180.0 : α)) ∧ (Num.eq e (180.0 : α))) ∧ ((Gen.iso19111.model.BoundingBox.crosses_antimeridian (α := α) other) = true) then
    return some ((Gen.iso19111.model.BoundingBox.new (α := α)) ow (Num.max s os) oe (Num.min n on))
  if ((Num.eq ow (-180.0 : α)) ∧ (Num.eq oe (180.0 : α))) ∧ ((Gen.iso19111.model.BoundingBox.crosses_antimeridian (α := α) self) = true) then
    return some ((Gen.iso19111.model.BoundingBox.new (α := α)) w (Num.max s os) e (Num.min n on))
  if w ≤ e then
    if ow ≤ oe then
      let res_w := Num.max w ow
      let res_e := Num.min e oe
      return if (decide (res_w < res_e)) then some ((Gen.iso19111.model.BoundingBox.new (α := α)) res_w (Num.max s os) res_e (Num.min n on)) else none
    if ((((Num.isNan ow) = true) ∨ ((Num.isNan oe) = true)) ∨ (ow > (180.0 : α))) ∨ (oe < (-180.0 : α)) then
      return none
    let inter1 := rec' self ((Gen.iso19111.model.BoundingBox.new (α := α)) ow os (180.0 : α) on)
    let inter2 := rec' self ((Gen.iso19111.model.BoundingBox.new (α := α)) (-180.0 : α) os oe on)
    match (inter1, inter2) with
    | (none, inter2'1) =>
      return inter2'1
    | (inter1'2, none) =>
      return inter1'2
    | (some first, some second) =>
      return some (if (first.east - first.west) > (second.east - second.west) then first else second)
  if ow ≤ oe then
    return rec' other self
  let (res_w, res_e) := (Num.max w ow, Num.min e oe)
  if (res_w < (180.0 : α)) ∨ (res_e > (-180.0 : α)) then
    return some ((Gen.iso19111.model.BoundingBox.new (α := α)) res_w (Num.max s os) res_e (Num.min n on))
  let (res_w'3, res_e'4) := (Num.min w ow, Num.max e oe)
  return if (decide (res_w'3 < res_e'4)) then some ((Gen.iso19111.model.BoundingBox.new (α := α)) res_w'3 (Num.max s os) res_e'4 (Num.min n on)) else none

@[nospecialize] def Gen.iso19111.model.BoundingBox.overlap.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)), (Option (Gen.iso19111.model.BoundingBox α)) :=
  match n with
  | 0 => fun self other => default
  | n + 1 => fun self other => Gen.iso19111.model.BoundingBox.overlap.once (α := α) (Gen.iso19111.model.BoundingBox.overlap.deep (α := α) n) self other

@[nospecialize] def Gen.iso19111.model.BoundingBox.overlap {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) :=
  Gen.iso19111.model.BoundingBox.overlap.once (α := α) (Gen.iso19111.model.BoundingBox.overlap.deep (α := α) Rs.loopFuel) self other

@[nospecialize] def Gen.iso19111.model.BoundingBox.intersection {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← Gen.iso19111.model.BoundingBox.overlap (α := α) self other
  let common := t'1
  ((Gen.iso19111.model.BoundingBox.create (α := α)) common.west common.south common.east common.north).toOption

@[nospecialize] def Gen.iso19111.model.BoundingBox.extent_intersection {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : (Option (Gen.iso19111.model.BoundingBox α)) := Id.run do
  if (Gen.iso19111.model.BoundingBox.contains (α := α) self other) = true then
    return some other
  if (Gen.iso19111.model.BoundingBox.contains (α := α) other self) = true then
    return some self
  return Gen.iso19111.model.BoundingBox.intersection (α := α) self other

@[nospecialize] def Gen.iso19111.model.ObjectDomain.from_bounding_box {α : Type} [Num α] (bbox : (Gen.iso19111.model.BoundingBox α)) : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := none, south := some bbox.south, west := some bbox.west, north := some bbox.north, east := some bbox.east, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

@[nospecialize] def Gen.iso19111.model.same_optional {α : Type} [Num α] (left : (Option α)) (right : (Option α)) : Bool :=
  match (left, right) with | (some left'1, some right'2) => decide (Num.eq left'1 right'2) | (none, none) => true | _ => false

@[nospecialize] def Gen.iso19111.model.ObjectDomain.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  ((((decide (self.area = other.area)) && ((Gen.iso19111.model.same_optional (α := α)) self.south other.south)) && ((Gen.iso19111.model.same_optional (α := α)) self.west other.west)) && ((Gen.iso19111.model.same_optional (α := α)) self.north other.north)) && ((Gen.iso19111.model.same_optional (α := α)) self.east other.east)

@[nospecialize] def Gen.iso19111.model.Measure.angle {α : Type} [Num α] (value : α) : (Gen.iso19111.model.Measure α) :=
  ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.ParameterValue.angle {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.angle (α := α)) value)

@[nospecialize] def Gen.iso19111.model.ParameterValue.length {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.length (α := α)) value)

@[nospecialize] def Gen.iso19111.model.BoundingBox.intersects.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)), Bool) (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : Bool := Id.run do
  let (w, e) := (self.west, self.east)
  let (ow, oe) := (other.west, other.east)
  if (self.north < other.south) ∨ (self.south > other.north) then
    return false
  if ((Num.eq w (-180.0 : α)) ∧ (Num.eq e (180.0 : α))) ∧ ((Gen.iso19111.model.BoundingBox.crosses_antimeridian (α := α) other) = true) then
    return true
  if ((Num.eq ow (-180.0 : α)) ∧ (Num.eq oe (180.0 : α))) ∧ ((Gen.iso19111.model.BoundingBox.crosses_antimeridian (α := α) self) = true) then
    return true
  if w ≤ e then
    if ow ≤ oe then
      return decide ((Num.max w ow) < (Num.min e oe))
    if ((((Num.isNan ow) = true) ∨ ((Num.isNan oe) = true)) ∨ (ow > (180.0 : α))) ∨ (oe < (-180.0 : α)) then
      return false
    let east_part := ({ other with west := ow, east := (180.0 : α) } : (Gen.iso19111.model.BoundingBox α))
    let west_part := ({ other with west := (-180.0 : α), east := oe } : (Gen.iso19111.model.BoundingBox α))
    return (rec' self east_part) || (rec' self west_part)
  if ow ≤ oe then
    return rec' other self
  return ((decide ((Num.max w ow) < (180.0 : α))) || (decide ((Num.min e oe) > (-180.0 : α)))) || (decide ((Num.min w ow) < (Num.max e oe)))

@[nospecialize] def Gen.iso19111.model.BoundingBox.intersects.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)), Bool :=
  match n with
  | 0 => fun self other => default
  | n + 1 => fun self other => Gen.iso19111.model.BoundingBox.intersects.once (α := α) (Gen.iso19111.model.BoundingBox.intersects.deep (α := α) n) self other

@[nospecialize] def Gen.iso19111.model.BoundingBox.intersects {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) (other : (Gen.iso19111.model.BoundingBox α)) : Bool :=
  Gen.iso19111.model.BoundingBox.intersects.once (α := α) (Gen.iso19111.model.BoundingBox.intersects.deep (α := α) Rs.loopFuel) self other

@[nospecialize] def Gen.iso19111.model.ObjectDomain.description {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  Gen.iso19111.model.ObjectDomain.area' (α := α) self

@[nospecialize] def Gen.iso19111.model.BoundingBox.pseudo_area {α : Type} [Num α] (self : (Gen.iso19111.model.BoundingBox α)) : α := Id.run do
  let mut east := self.east
  if self.west > east then
    east := east + (360.0 : α)
  return (east - self.west) * ((Num.sin (Rs.toRadians self.north)) - (Num.sin (Rs.toRadians self.south)))

@[nospecialize] def Gen.iso19111.model.BoundingBox.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.BoundingBox α)) : Bool :=
  (decide (Num.eq a.west b.west)) && (decide (Num.eq a.south b.south)) && (decide (Num.eq a.east b.east)) && (decide (Num.eq a.north b.north))

@[nospecialize] def Gen.iso19111.model.VerticalExtent.eq {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) (other : (Gen.iso19111.model.VerticalExtent α)) : Bool :=
  ((((decide (Num.eq self.minimum other.minimum)) && (decide (Num.eq self.maximum other.maximum))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) self.unit) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) other.unit)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) self.unit) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) other.unit)))) && (decide (Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) self.unit) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) other.unit)))

@[nospecialize] def Gen.iso19111.model.ObjectDomain.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  (decide (a.scope = b.scope)) && (decide (a.area = b.area)) && (match a.south, b.south with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.west, b.west with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.north, b.north with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.east, b.east with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (match a.vertical, b.vertical with | some x, some y => (Gen.iso19111.model.VerticalExtent.eq (α := α) x y) | none, none => true | _, _ => false) && (decide (a.temporal = b.temporal))

@[nospecialize] def Gen.iso19111.model.Conversion.parameter {α : Type} [Num α] (name : String) (code_space : String) (code : String) (value : (Gen.iso19111.model.ParameterValue α)) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := code_space, code := code, value := value } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.model.Axis.with_meridian {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) (meridian : (Gen.iso19111.model.Meridian α)) : (Gen.iso19111.model.Axis α) := Id.run do
  let mut self := self
  self := ({ self with meridian := some meridian } : (Gen.iso19111.model.Axis α))
  return self

@[nospecialize] def Gen.iso19111.model.Meridian.create {α : Type} [Num α] (longitude : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.Meridian α) :=
  ({ longitude := longitude } : (Gen.iso19111.model.Meridian α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.none' {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.None, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.foot {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "foot", factor := (0.3048 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9002" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) (code_space : String) (code : String) : (Gen.iso19111.model.UnitOfMeasure α) := Id.run do
  let mut self := self
  self := ({ self with code_space := code_space } : (Gen.iso19111.model.UnitOfMeasure α))
  self := ({ self with code := code } : (Gen.iso19111.model.UnitOfMeasure α))
  return self

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.code_space' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.code_space

@[nospecialize] def Gen.iso19111.model.ObjectDomain.east_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.east

@[nospecialize] def Gen.iso19111.model.ObjectDomain.north_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.north

@[nospecialize] def Gen.iso19111.model.ObjectDomain.scope' {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option String) :=
  self.scope

@[nospecialize] def Gen.iso19111.model.ObjectDomain.south_bound_latitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.south

@[nospecialize] def Gen.iso19111.model.ObjectDomain.west_bound_longitude {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option α) :=
  self.west

inductive Gen.iso19111.model.StepSide where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.model.StepSide.toIdx : Gen.iso19111.model.StepSide → Int
  | .Source => 0
  | .Target => 1

@[nospecialize] def Gen.iso19111.model.ParameterValue.integer {α : Type} [Num α] (value : Int) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Integer value

@[nospecialize] def Gen.iso19111.model.Axis.create {α : Type} [Num α] (name : String) (abbreviation : String) (direction : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) :=
  (Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction unit

@[nospecialize] def Gen.iso19111.model.proj_wording {α : Type} [Num α] (message : String) : String :=
  match (Rs.stripSuffix message (Rs.pChar ')')).bind (fun (head : String) => Rs.splitOnce head (Rs.pStr " not found (")) with | some (kind, code) => (Rs.lower kind) ++ " not found: " ++ code | none => message

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.code' {α : Type} [Num α] (self : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  self.code

@[nospecialize] def Gen.iso19111.model.ParameterValue.measure {α : Type} [Num α] (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.Axis.maximum_value {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option α) :=
  self.maximum

@[nospecialize] def Gen.iso19111.model.Axis.minimum_value {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option α) :=
  self.minimum

@[nospecialize] def Gen.iso19111.model.Axis.range_meaning' {α : Type} [Num α] (self : (Gen.iso19111.model.Axis α)) : (Option String) :=
  self.range_meaning

@[nospecialize] def Gen.iso19111.model.EllipsoidShape.beq {α : Type} [Num α] (a b : (Gen.iso19111.model.EllipsoidShape α)) : Bool :=
  match a, b with
  | .Sphere , .Sphere  => true
  | .InverseFlattening x0, .InverseFlattening y0 => (decide (Num.eq x0 y0))
  | .SemiMinorAxis x0, .SemiMinorAxis y0 => (Gen.iso19111.model.Measure.beq (α := α) x0 y0)
  | _, _ => false

@[nospecialize] def Gen.iso19111.model.Identifier.create {α : Type} [Num α] (code : String) : Gen.iso19111.model.Identifier :=
  (Gen.iso19111.model.Identifier.new (α := α)) "" code

@[nospecialize] def Gen.iso19111.model.Identifier.description' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.description

@[nospecialize] def Gen.iso19111.model.Identifier.uri' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.uri

@[nospecialize] def Gen.iso19111.model.Identifier.version' {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option String) :=
  self.version

@[nospecialize] def Gen.iso19111.model.Identifier.with_code_space {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (code_space : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with code_space := code_space } : Gen.iso19111.model.Identifier)
  return self

@[nospecialize] def Gen.iso19111.model.Identifier.with_description {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (description : String) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with description := some description } : Gen.iso19111.model.Identifier)
  return self

@[nospecialize] def Gen.iso19111.model.Measure.convert_to_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Measure α)) (target : (Gen.iso19111.model.UnitOfMeasure α)) : α :=
  Gen.iso19111.model.Measure.convert_to (α := α) self target

@[nospecialize] def Gen.iso19111.model.ObjectDomain.temporal_extent {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option Gen.iso19111.model.TemporalExtent) :=
  self.temporal

@[nospecialize] def Gen.iso19111.model.ObjectDomain.vertical_extent {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.VerticalExtent α)) :=
  self.vertical

@[nospecialize] def Gen.iso19111.model.ObjectDomain.with_scope {α : Type} [Num α] (self : (Gen.iso19111.model.ObjectDomain α)) (scope : String) : (Gen.iso19111.model.ObjectDomain α) := Id.run do
  let mut self := self
  self := ({ self with scope := some scope } : (Gen.iso19111.model.ObjectDomain α))
  return self

@[nospecialize] def Gen.iso19111.model.ParameterValue.boolean_false {α : Type} [Num α] : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Boolean false

@[nospecialize] def Gen.iso19111.model.ParameterValue.boolean_true {α : Type} [Num α] : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Boolean true

@[nospecialize] def Gen.iso19111.model.ParameterValue.string {α : Type} [Num α] (value : _root_.String) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.String value

@[nospecialize] def Gen.iso19111.model.TemporalExtent.start' {α : Type} [Num α] (self : Gen.iso19111.model.TemporalExtent) : String :=
  self.start

@[nospecialize] def Gen.iso19111.model.TemporalExtent.stop' {α : Type} [Num α] (self : Gen.iso19111.model.TemporalExtent) : String :=
  self.stop

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.radian {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "radian", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.UnitOfMeasure.year {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  ({ name := "year", factor := (31557600.0 : α), kind := Gen.iso19111.model.UnitKind.Time, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.model.VerticalExtent.maximum' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : α :=
  self.maximum

@[nospecialize] def Gen.iso19111.model.VerticalExtent.minimum' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : α :=
  self.minimum

@[nospecialize] def Gen.iso19111.model.VerticalExtent.unit' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalExtent α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  self.unit

end ProjModel
