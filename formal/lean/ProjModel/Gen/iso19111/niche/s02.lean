-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.derived_kind {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Option Gen.iso19111.niche.DerivedKind) :=
  (let cs := self.coordinate_system; match (self.base, cs) with | (Gen.iso19111.model.Crs.Geographic _, Gen.iso19111.model.CoordinateSystem.Ellipsoidal _) | (Gen.iso19111.model.Crs.Geodetic _, Gen.iso19111.model.CoordinateSystem.Ellipsoidal _) => some Gen.iso19111.niche.DerivedKind.Geographic | (Gen.iso19111.model.Crs.Geographic _, Gen.iso19111.model.CoordinateSystem.Cartesian _) | (Gen.iso19111.model.Crs.Geographic _, Gen.iso19111.model.CoordinateSystem.Spherical _) | (Gen.iso19111.model.Crs.Geodetic _, Gen.iso19111.model.CoordinateSystem.Cartesian _) | (Gen.iso19111.model.Crs.Geodetic _, Gen.iso19111.model.CoordinateSystem.Spherical _) => some Gen.iso19111.niche.DerivedKind.Geodetic | (Gen.iso19111.model.Crs.Vertical _, Gen.iso19111.model.CoordinateSystem.Vertical _) => some Gen.iso19111.niche.DerivedKind.Vertical | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Cartesian _) | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Affine _) | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Ordinal _) | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Spherical _) | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Vertical _) | (Gen.iso19111.model.Crs.Engineering _, Gen.iso19111.model.CoordinateSystem.Ellipsoidal _) => some Gen.iso19111.niche.DerivedKind.Engineering | (Gen.iso19111.model.Crs.Parametric _, Gen.iso19111.model.CoordinateSystem.Parametric _) => some Gen.iso19111.niche.DerivedKind.Parametric | (Gen.iso19111.model.Crs.Temporal _, Gen.iso19111.model.CoordinateSystem.Temporal _) => some Gen.iso19111.niche.DerivedKind.Temporal | _ => none)

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.kind {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : Gen.iso19111.niche.DerivedKind :=
  (Gen.iso19111.niche.DerivedCRS.derived_kind (α := α) self).getD Gen.iso19111.niche.DerivedKind.Engineering

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.name {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.name {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.name {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.name {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.name {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) (other : (Gen.iso19111.niche.TemporalDatum α)) : Bool :=
  ((decide ((Gen.iso19111.niche.TemporalDatum.name (α := α) self) = (Gen.iso19111.niche.TemporalDatum.name (α := α) other))) && (decide (self.origin = other.origin))) && (decide (self.calendar = other.calendar))

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.base_crs {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Gen.iso19111.model.Crs α) :=
  self.base

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Gen.iso19111.model.CoordinateSystem α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Gen.iso19111.model.Conversion α) :=
  self.conversion

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.geodetic_base {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match self.base with | Gen.iso19111.model.Crs.Geographic crs => some (Gen.iso19111.model.GeodeticCRS.Geographic crs) | Gen.iso19111.model.Crs.Geodetic crs => some crs | _ => none

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.create {α : Type} [Num α] (name : String) (base : (Gen.iso19111.model.Crs α)) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.DerivedCRS α)) := do
  let crs := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))
  if (Gen.iso19111.niche.DerivedCRS.derived_kind (α := α) crs).isNone = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "the base CRS and the coordinate system do not make a derived CRS")
  return crs

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.create {α : Type} [Num α] (name : String) (datum : (Gen.iso19111.niche.TemporalDatum α)) (coordinate_system : (Gen.iso19111.niche.TemporalCS α)) : (Gen.iso19111.niche.TemporalCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.niche.TemporalCRS α))

@[nospecialize] def Gen.iso19111.niche.TemporalCS.create {α : Type} [Num α] (kind : Gen.iso19111.niche.TemporalCsKind) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.niche.TemporalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis, kind := kind } : (Gen.iso19111.niche.TemporalCS α))

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.create {α : Type} [Num α] (name : String) (origin : String) (calendar : String) : (Gen.iso19111.niche.TemporalDatum α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, origin := origin, calendar := calendar } : (Gen.iso19111.niche.TemporalDatum α))

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) : (Gen.iso19111.niche.ParametricCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) : (Gen.iso19111.niche.ParametricDatum α) :=
  self.datum

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.niche.ParametricCS.axis' {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCS α)) : (Gen.iso19111.model.Axis α) :=
  self.axis

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.anchor_definition {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) : (Option String) :=
  self.identified.anchor

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.identifiers {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) : (Gen.iso19111.niche.TemporalCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) : (Gen.iso19111.niche.TemporalDatum α) :=
  self.datum

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.niche.TemporalCS.axis' {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCS α)) : (Gen.iso19111.model.Axis α) :=
  self.axis

@[nospecialize] def Gen.iso19111.niche.TemporalCS.kind' {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCS α)) : Gen.iso19111.niche.TemporalCsKind :=
  self.kind

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.calendar' {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) : String :=
  self.calendar

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.identifiers {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.temporal_origin {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) : String :=
  self.origin

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.create {α : Type} [Num α] (name : String) (datum : (Gen.iso19111.niche.ParametricDatum α)) (coordinate_system : (Gen.iso19111.niche.ParametricCS α)) : (Gen.iso19111.niche.ParametricCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.niche.ParametricCRS α))

@[nospecialize] def Gen.iso19111.niche.ParametricCS.create {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.niche.ParametricCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis } : (Gen.iso19111.niche.ParametricCS α))

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.anchor {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) : (Option String) :=
  Gen.iso19111.niche.ParametricDatum.anchor_definition (α := α) self

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.create {α : Type} [Num α] (name : String) : (Gen.iso19111.niche.ParametricDatum α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name } : (Gen.iso19111.niche.ParametricDatum α))

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.with_anchor {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) (anchor : String) : (Gen.iso19111.niche.ParametricDatum α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor := some anchor } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.niche.ParametricDatum α))
  return self

end ProjModel
