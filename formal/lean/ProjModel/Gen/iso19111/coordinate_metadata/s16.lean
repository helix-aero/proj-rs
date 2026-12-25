-- Written by formal/extract from src/iso19111/coordinate_metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α) :=
  ({ crs := Gen.iso19111.model.Crs.promote_to_3d (α := α) self.crs db, epoch := self.epoch } : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))

@[nospecialize] def Gen.iso19111.coordinate_metadata.coordinate_metadata_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))) := do
  let some rest := Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateMetadata:")
    | return none
  let parts := Rs.split rest (Rs.pChar ':')
  let t'1 := Rs.slice parts (0 : Int) (Int.ofNat parts.size)
  if ¬ ((t'1.size = 3)) then
    throw (Gen.iso19111.model.FactoryError.Invalid (text ++ " is not a coordinateMetadata URN"))
  let authority := Rs.idx t'1 0
  let version := Rs.idx t'1 1
  let code := Rs.idx t'1 2
  let mut t'2 : String := default
  if version.isEmpty = true then
    t'2 := authority
  else
    let t'3 ← Rs.okOr (Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version) (Gen.iso19111.model.FactoryError.Invalid ("unknown version " ++ version ++ " of " ++ authority))
    t'2 := t'3
  let authority'4 := t'2
  Except.map some (Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority'4) code)

end ProjModel
