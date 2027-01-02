-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.catalog.s00
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.iso19111.factory.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.catalog.CrsEntry (α : Type) where
  authority : String
  code : String
  name : String
  kind : Gen.api.catalog.CatalogKind
  deprecated : Bool
  area_name : (Option String)
  area_of_use : (Option (Gen.api.crs.BBox α))
deriving Inhabited

@[nospecialize] def Gen.api.catalog.CrsFilter.keeps {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (row : (Gen.iso19111.factory.CrsInfo α)) : Bool :=
  ((decide (self.deprecated = Gen.api.catalog.DeprecatedCrs.Include)) || (!row.deprecated)) && (self.kinds.isEmpty || (self.kinds.contains ((Gen.api.catalog.CatalogKind.from_type_name (α := α)) row.type_name)))

@[nospecialize] def Gen.api.catalog.entry_from_row {α : Type} [Num α] (row : (Gen.iso19111.factory.CrsInfo α)) : (Gen.api.catalog.CrsEntry α) :=
  (let area_of_use := match (row.west_lon, row.south_lat, row.east_lon, row.north_lat) with | (some west, some south, some east, some north) => some ((Gen.api.crs.BBox.new (α := α)) west south east north) | _ => none; ({ kind := (Gen.api.catalog.CatalogKind.from_type_name (α := α)) row.type_name, area_name := if (!row.area_name.isEmpty) then some row.area_name else none, authority := row.authority, code := row.code, name := row.name, deprecated := row.deprecated, area_of_use := area_of_use } : (Gen.api.catalog.CrsEntry α)))

@[nospecialize] def Gen.api.catalog.CrsEntry.beq {α : Type} [Num α] (a b : (Gen.api.catalog.CrsEntry α)) : Bool :=
  (decide (a.authority = b.authority)) && (decide (a.code = b.code)) && (decide (a.name = b.name)) && (decide (a.kind = b.kind)) && (decide (a.deprecated = b.deprecated)) && (decide (a.area_name = b.area_name)) && (match a.area_of_use, b.area_of_use with | some x, some y => (Gen.api.crs.BBox.beq (α := α) x y) | none, none => true | _, _ => false)

end ProjModel
