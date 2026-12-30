-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.json_read.JsonObject (α : Type) where
  | Ellipsoid (f0 : (Gen.iso19111.model.Ellipsoid α))
  | PrimeMeridian (f0 : (Gen.iso19111.model.PrimeMeridian α))
  | Axis (f0 : (Gen.iso19111.model.Axis α))
  | GeodeticReferenceFrame (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | VerticalReferenceFrame (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | DatumEnsemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
  | Conversion (f0 : (Gen.iso19111.model.Conversion α))
  | Transformation (f0 : (Gen.iso19111.model.Transformation α))
  | Concatenated (f0 : (Gen.iso19111.model.ConcatenatedOperation α))
  | Crs (f0 : (Gen.iso19111.model.Crs α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.json_read.remove_inverse_of {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified := identified
  match Rs.stripPrefix identified.name (Rs.pStr "Inverse of ") with
  | some name =>
    identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  for t'2 in Rs.rangeI 0 (Int.ofNat identified.identifiers.size) do
    let t'5 := t'2
    match (Rs.stripPrefix (Rs.idx identified.identifiers t'5).code_space (Rs.pStr "INVERSE(")).bind (fun (code_space : String) => Rs.stripSuffix code_space (Rs.pChar ')')) with
    | some code_space =>
      identified := ({ identified with identifiers := Rs.setIdx identified.identifiers t'5 ({ (Rs.idx identified.identifiers t'5) with code_space := code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.model.Identified α))
    | _ =>
      pure ()
  return identified

@[nospecialize] def Gen.iso19111.json_read.set_geodetic_identified {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (identified : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
  let mut crs := crs
  match crs with
  | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 =>
    let mut crs'1 := crs'1
    crs'1 := ({ crs'1 with identified := identified } : (Gen.iso19111.model.GeographicCRS α))
    crs := Gen.iso19111.model.GeodeticCRS.Geographic crs'1
  | Gen.iso19111.model.GeodeticCRS.Geocentric crs'3 =>
    let mut crs'3 := crs'3
    crs'3 := ({ crs'3 with identified := identified } : (Gen.iso19111.model.GeocentricCRS α))
    crs := Gen.iso19111.model.GeodeticCRS.Geocentric crs'3
  | Gen.iso19111.model.GeodeticCRS.Spherical crs'5 =>
    let mut crs'5 := crs'5
    crs'5 := ({ crs'5 with identified := identified } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    crs := Gen.iso19111.model.GeodeticCRS.Spherical crs'5
  return crs

end ProjModel
