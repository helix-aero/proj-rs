-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.wkt.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.nonconformant_geographic_2d {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let demoted := (Gen.iso19111.wkt.geographic_without_height (α := α)) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) crs db)
  match db with
  | some db'1 =>
    let epsg := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 "EPSG"
    let t'3 := Gen.iso19111.model.GeographicCRS.identify_with (α := α) demoted (some epsg)
    let part__4 := t'3
    if ((part__4.size = 1) ∧ (((match (Rs.idx part__4 0).1 with | Gen.iso19111.model.Crs.Geographic found => true | _ => false) = true) ∧ ((Rs.idx part__4 0).2 = (100 : Int)))) then
      let (found) := (match (Rs.idx part__4 0).1 with | Gen.iso19111.model.Crs.Geographic found => (found) | _ => default : (Gen.iso19111.model.GeographicCRS α))
      return (Gen.iso19111.wkt.geographic_without_height (α := α)) found
    else
      match t'3 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  return demoted

end ProjModel
