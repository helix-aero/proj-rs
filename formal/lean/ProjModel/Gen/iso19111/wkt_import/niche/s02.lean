-- Written by formal/extract from src/iso19111/wkt_import/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt_import.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_import.niche.missing {α : Type} [Num α] (keyword : String) : Gen.iso19111.model.FactoryError :=
  (Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node")

@[nospecialize] def Gen.iso19111.wkt_import.niche.promote_base_to_3d {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  (let t'1 := base; match t'1 with | Gen.iso19111.model.Crs.Geographic geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int)) then (Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) geographic)) else (match t'1 with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int)) then (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) geographic))) else (match t'1 with | other => other)) | _ => (match t'1 with | other => other))) | _ => (match t'1 with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int)) then (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) geographic))) else (match t'1 with | other => other)) | _ => (match t'1 with | other => other)))

end ProjModel
