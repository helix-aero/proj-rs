-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.api.crs
import ProjModel.Gen.api.error
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.catalog.CatalogKind where
  | Geographic2D
  | Geographic3D
  | Geocentric
  | Projected
  | DerivedProjected
  | Vertical
  | Compound
  | Engineering
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.api.catalog.CatalogKind.toIdx : Gen.api.catalog.CatalogKind → Int
  | .Geographic2D => 0
  | .Geographic3D => 1
  | .Geocentric => 2
  | .Projected => 3
  | .DerivedProjected => 4
  | .Vertical => 5
  | .Compound => 6
  | .Engineering => 7
  | .Other => 8

def Gen.api.catalog.CatalogKind.from_type_name {α : Type} [Num α] (name : String) : Gen.api.catalog.CatalogKind :=
  match name with | "geographic 2D" => Gen.api.catalog.CatalogKind.Geographic2D | "geographic 3D" => Gen.api.catalog.CatalogKind.Geographic3D | "geocentric" => Gen.api.catalog.CatalogKind.Geocentric | "projected" => Gen.api.catalog.CatalogKind.Projected | "derived projected" => Gen.api.catalog.CatalogKind.DerivedProjected | "vertical" => Gen.api.catalog.CatalogKind.Vertical | "compound" => Gen.api.catalog.CatalogKind.Compound | "engineering" => Gen.api.catalog.CatalogKind.Engineering | _ => Gen.api.catalog.CatalogKind.Other

structure Gen.api.catalog.CrsEntry (α : Type) where
  authority : String
  code : String
  name : String
  kind : Gen.api.catalog.CatalogKind
  deprecated : Bool
  area_name : (Option String)
  area_of_use : (Option (Gen.api.crs.BBox α))
deriving Inhabited

def Gen.api.catalog.CrsEntry.beq {α : Type} [Num α] (a b : (Gen.api.catalog.CrsEntry α)) : Bool :=
  (decide (a.authority = b.authority)) && (decide (a.code = b.code)) && (decide (a.name = b.name)) && (decide (a.kind = b.kind)) && (decide (a.deprecated = b.deprecated)) && (decide (a.area_name = b.area_name)) && (match a.area_of_use, b.area_of_use with | some x, some y => (Gen.api.crs.BBox.beq (α := α) x y) | none, none => true | _, _ => false)

inductive Gen.api.catalog.DeprecatedCrs where
  | Exclude
  | Include
deriving Inhabited, Repr, DecidableEq
def Gen.api.catalog.DeprecatedCrs.toIdx : Gen.api.catalog.DeprecatedCrs → Int
  | .Exclude => 0
  | .Include => 1

structure Gen.api.catalog.CrsFilter where
  kinds : (Array Gen.api.catalog.CatalogKind)
  deprecated : Gen.api.catalog.DeprecatedCrs
  authority : (Option String)
deriving Inhabited, Repr, DecidableEq

def Gen.api.catalog.CrsFilter.authority' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (authority : String) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  let authority'1 := authority
  self := ({ self with authority := if (!authority'1.isEmpty) then some authority'1 else none } : Gen.api.catalog.CrsFilter)
  return self

def Gen.api.catalog.CrsFilter.deprecated' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (deprecated : Gen.api.catalog.DeprecatedCrs) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  self := ({ self with deprecated := deprecated } : Gen.api.catalog.CrsFilter)
  return self

def Gen.api.catalog.CrsFilter.keeps {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (row : (Gen.iso19111.factory.CrsInfo α)) : Bool :=
  ((decide (self.deprecated = Gen.api.catalog.DeprecatedCrs.Include)) || (!row.deprecated)) && (self.kinds.isEmpty || (self.kinds.contains ((Gen.api.catalog.CatalogKind.from_type_name (α := α)) row.type_name)))

def Gen.api.catalog.CrsFilter.kinds' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (kinds : (Array Gen.api.catalog.CatalogKind)) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  self := ({ self with kinds := kinds.foldl (fun m x => Rs.setPut (some (fun a b => Rs.cmpI (Gen.api.catalog.CatalogKind.toIdx a) (Gen.api.catalog.CatalogKind.toIdx b))) m x) #[] } : Gen.api.catalog.CrsFilter)
  return self

def Gen.api.catalog.CrsFilter.new {α : Type} [Num α] : Gen.api.catalog.CrsFilter :=
  (default : Gen.api.catalog.CrsFilter)

def Gen.api.catalog.database_error {α : Type} [Num α] (error : String) : Gen.api.error.Error :=
  Gen.api.error.Error.Database error

def Gen.api.catalog.entry_from_row {α : Type} [Num α] (row : (Gen.iso19111.factory.CrsInfo α)) : (Gen.api.catalog.CrsEntry α) :=
  (let area_of_use := match (row.west_lon, row.south_lat, row.east_lon, row.north_lat) with | (.some west, .some south, .some east, .some north) => some ((Gen.api.crs.BBox.new (α := α)) west south east north) | _ => none; ({ kind := (Gen.api.catalog.CatalogKind.from_type_name (α := α)) row.type_name, area_name := if (!row.area_name.isEmpty) then some row.area_name else none, authority := row.authority, code := row.code, name := row.name, deprecated := row.deprecated, area_of_use := area_of_use } : (Gen.api.catalog.CrsEntry α)))

end ProjModel
