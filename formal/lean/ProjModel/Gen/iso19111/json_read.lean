-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.crs_text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.json_read.AXIS_DIRECTIONS {α : Type} [Num α] : (Array String) :=
  #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]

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

inductive Gen.iso19111.json_read.Motion where
  | Stationary
  | Point
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json_read.Motion.toIdx : Gen.iso19111.json_read.Motion → Int
  | .Stationary => 0
  | .Point => 1

def Gen.iso19111.json_read.contains {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : Bool :=
  (Gen.crs_text.Object.get (α := α) object key).isSome

def Gen.iso19111.json_read.is_integral {α : Type} [Num α] (number : α) : Bool :=
  ((decide (Num.eq (number - Num.trunc number) (0.0 : α))) && (decide (number ≥ (Num.ofInt ((-(2 ^ 31)) : Int) : α)))) && (decide (number ≤ (Num.ofInt ((2 ^ 31 - 1) : Int) : α)))

def Gen.iso19111.json_read.set_geodetic_identified {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (identified : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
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
