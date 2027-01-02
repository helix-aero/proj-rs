-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.known_projected_name {α : Type} [Num α] (base : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : Bool := Id.run do
  let some db := formatter.db
    | return false
  return (Option.map (fun (found : (Array (Gen.iso19111.factory.AuthorityObject α))) => decide ((Int.ofNat found.size) = (1 : Int))) (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") (Gen.iso19111.model.ProjectedCRS.name (α := α) base) #[Gen.iso19111.factory.ObjectType.ProjectedCrs] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption).getD false

end ProjModel
