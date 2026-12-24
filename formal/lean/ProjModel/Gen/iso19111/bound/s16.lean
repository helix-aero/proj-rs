-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound.resolved_domains {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Array (Gen.iso19111.model.ObjectDomain α))) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0
  let identifier := t'1
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)
  let t'2 ← (Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption
  let resolved := t'2
  some (Gen.iso19111.model.Crs.domains (α := α) resolved)

def Gen.iso19111.bound.geodetic_extent {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := Id.run do
  if (Gen.iso19111.model.Crs.domains (α := α) crs).isEmpty = true then
    return ((Gen.iso19111.bound.resolved_domains (α := α)) crs db).bind (fun (domains : (Array (Gen.iso19111.model.ObjectDomain α))) => Rs.getO domains 0)
  return (Gen.iso19111.bound.bound_extent (α := α)) crs

end ProjModel
