-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s19
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s19
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] partial def Gen.iso19111.model.Crs.identify {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Array ((Gen.iso19111.model.Crs α) × Int)) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.identify (α := α) (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)) | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.identify (α := α) crs | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.ProjectedCRS.identify_with (α := α) crs none | _ => #[]

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.export_to_json {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.json.UserObject.export_to_json (α := α) (Gen.iso19111.json.UserObject.PrimeMeridian self) db format

end ProjModel
