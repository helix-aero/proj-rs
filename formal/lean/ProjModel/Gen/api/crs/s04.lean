-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.context.s03
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.crs.Crs (α : Type) where
  object : (Gen.iso19111.model.Crs α)
  context : (Gen.api.context.Context α)
deriving Inhabited

def Gen.api.crs.Crs.area_name {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : (Option String) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.Crs.domains (α := α) self.object) 0
  Gen.iso19111.model.ObjectDomain.area' (α := α) t'1

def Gen.api.crs.Crs.area_of_use {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : (Option (Gen.api.crs.BBox α)) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.Crs.domains (α := α) self.object) 0
  let t'2 ← Rs.getO (Gen.iso19111.model.Crs.domains (α := α) self.object) 0
  let t'3 ← Gen.iso19111.model.ObjectDomain.bounding_box (α := α) t'2
  let bbox := t'3
  some ((Gen.api.crs.BBox.new (α := α)) (Gen.iso19111.model.BoundingBox.west_bound_longitude (α := α) bbox) (Gen.iso19111.model.BoundingBox.south_bound_latitude (α := α) bbox) (Gen.iso19111.model.BoundingBox.east_bound_longitude (α := α) bbox) (Gen.iso19111.model.BoundingBox.north_bound_latitude (α := α) bbox))

def Gen.api.crs.Crs.kind {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : Gen.api.crs.CrsKind :=
  match self.object with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => Gen.api.crs.CrsKind.Geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => Gen.api.crs.CrsKind.Geocentric | Gen.iso19111.model.Crs.Projected _ => Gen.api.crs.CrsKind.Projected | Gen.iso19111.model.Crs.Vertical _ => Gen.api.crs.CrsKind.Vertical | Gen.iso19111.model.Crs.Compound _ => Gen.api.crs.CrsKind.Compound | Gen.iso19111.model.Crs.Bound _ => Gen.api.crs.CrsKind.Bound | Gen.iso19111.model.Crs.Engineering _ => Gen.api.crs.CrsKind.Engineering | _ => Gen.api.crs.CrsKind.Other

def Gen.api.crs.Crs.name {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) : String :=
  Gen.iso19111.model.Crs.name (α := α) self.object

end ProjModel
