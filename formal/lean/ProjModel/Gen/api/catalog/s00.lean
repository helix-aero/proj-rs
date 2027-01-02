-- Written by formal/extract from src/api/catalog.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.error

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

@[nospecialize] def Gen.api.catalog.CatalogKind.from_type_name {α : Type} [Num α] (name : String) : Gen.api.catalog.CatalogKind :=
  match name with | "geographic 2D" => Gen.api.catalog.CatalogKind.Geographic2D | "geographic 3D" => Gen.api.catalog.CatalogKind.Geographic3D | "geocentric" => Gen.api.catalog.CatalogKind.Geocentric | "projected" => Gen.api.catalog.CatalogKind.Projected | "derived projected" => Gen.api.catalog.CatalogKind.DerivedProjected | "vertical" => Gen.api.catalog.CatalogKind.Vertical | "compound" => Gen.api.catalog.CatalogKind.Compound | "engineering" => Gen.api.catalog.CatalogKind.Engineering | _ => Gen.api.catalog.CatalogKind.Other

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

@[nospecialize] def Gen.api.catalog.database_error {α : Type} [Num α] (error : String) : Gen.api.error.Error :=
  Gen.api.error.Error.Database error

@[nospecialize] def Gen.api.catalog.CrsFilter.authority' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (authority : String) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  let authority'1 := authority
  self := ({ self with authority := if (!authority'1.isEmpty) then some authority'1 else none } : Gen.api.catalog.CrsFilter)
  return self

@[nospecialize] def Gen.api.catalog.CrsFilter.deprecated' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (deprecated : Gen.api.catalog.DeprecatedCrs) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  self := ({ self with deprecated := deprecated } : Gen.api.catalog.CrsFilter)
  return self

@[nospecialize] def Gen.api.catalog.CrsFilter.kinds' {α : Type} [Num α] (self : Gen.api.catalog.CrsFilter) (kinds : (Array Gen.api.catalog.CatalogKind)) : Gen.api.catalog.CrsFilter := Id.run do
  let mut self := self
  self := ({ self with kinds := kinds.foldl (fun m x => Rs.setPut (some (fun a b => Rs.cmpI (Gen.api.catalog.CatalogKind.toIdx a) (Gen.api.catalog.CatalogKind.toIdx b))) m x) #[] } : Gen.api.catalog.CrsFilter)
  return self

@[nospecialize] def Gen.api.catalog.CrsFilter.new {α : Type} [Num α] : Gen.api.catalog.CrsFilter :=
  (default : Gen.api.catalog.CrsFilter)

end ProjModel
