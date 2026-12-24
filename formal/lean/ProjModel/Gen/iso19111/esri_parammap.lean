-- Written by formal/extract from src/iso19111/esri_parammap.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.parammap

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.esri_parammap

inductive EsriParam where
  | Value (esri_name : String) (wkt2_name : String) (epsg_code : Int)
  | Fixed (esri_name : String) (text : String)
  | Defaulted (esri_name : String) (wkt2_name : String) (epsg_code : Int) (text : String)
deriving Inhabited, Repr, DecidableEq

structure EsriMethod where
  esri_name : String
  wkt2_name : String
  epsg_code : Int
  params : (Array Gen.iso19111.esri_parammap.EsriParam)
deriving Inhabited, Repr, DecidableEq

def EsriParam.value {α : Type} [Num α] (esri_name : String) (wkt2_name : String) (epsg_code : Int) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Value esri_name wkt2_name epsg_code

def PARAMS_AITOFF {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ALBERS {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at false origin" (8826 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at false origin" (8827 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of false origin" (8822 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_2" "Latitude of 2nd standard parallel" (8824 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of false origin" (8821 : Int)]

def PARAMS_AZIMUTHAL_EQUIDISTANT {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def EsriParam.defaulted {α : Type} [Num α] (esri_name : String) (wkt2_name : String) (epsg_code : Int) (text : String) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name wkt2_name epsg_code text

def PARAMS_BEHRMANN {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.defaulted (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int) "0.0", (Gen.iso19111.esri_parammap.EsriParam.defaulted (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int) "30.0"]

def PARAMS_BONNE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of natural origin" (8801 : Int)]

def EsriParam.fixed {α : Type} [Num α] (esri_name : String) (text : String) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Fixed esri_name text

def PARAMS_CASSINI {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Scale_Factor" "1.0", (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_COMPACT_MILLER {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_CRASTER_PARABOLIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_CYLINDRICAL_EQUAL_AREA {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_DOUBLE_STEREOGRAPHIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_ECKERT_I {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ECKERT_II {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ECKERT_III {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ECKERT_IV {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ECKERT_V {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_ECKERT_VI {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_EQUAL_EARTH {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_EQUIDISTANT_CONIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at false origin" (8826 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at false origin" (8827 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of false origin" (8822 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_2" "Latitude of 2nd standard parallel" (8824 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of false origin" (8821 : Int)]

def PARAMS_EQUIDISTANT_CYLINDRICAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_EQUIDISTANT_CYLINDRICAL_ELLIPSOIDAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_FLAT_POLAR_QUARTIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_GALL_STEREOGRAPHIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_GAUSS_KRUGER {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_GEOSTATIONARY_SATELLITE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Height" "Satellite Height" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "0.0"]

def PARAMS_GNOMONIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of natural origin" (8801 : Int)]

def PARAMS_GNOMONIC_ELLIPSOIDAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of natural origin" (8801 : Int)]

def PARAMS_GOODE_HOMOLOSINE_ALT1 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "0.0"]

def PARAMS_GOODE_HOMOLOSINE_ALT2 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "1.0"]

def PARAMS_GOODE_HOMOLOSINE_ALT3 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "2.0"]

def PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_CENTER {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at projection centre" (8816 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at projection centre" (8817 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int)]

def PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_NATURAL_ORIGIN {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int)]

def PARAMS_HOTINE_OBLIQUE_MERCATOR_TWO_POINT_CENTER {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at projection centre" (8816 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at projection centre" (8817 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_1st_Point" "Latitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_2nd_Point" "Latitude of 2nd point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_1st_Point" "Longitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_2nd_Point" "Longitude of 2nd point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_HOTINE_OBLIQUE_MERCATOR_TWO_POINT_NATURAL_ORIGIN {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at projection centre" (8816 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at projection centre" (8817 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_1st_Point" "Latitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_2nd_Point" "Latitude of 2nd point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_1st_Point" "Longitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_2nd_Point" "Longitude of 2nd point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int)]

def PARAMS_IGAC_PLANO_CARTESIANO {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of natural origin" (8801 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Height" "Projection plane origin height" (1039 : Int)]

def PARAMS_KROVAK_ALT1 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Pseudo_Standard_Parallel_1" "Latitude of pseudo standard parallel" (8818 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor on pseudo standard parallel" (8819 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Co-latitude of cone axis" (1036 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of origin" (8833 : Int),
    (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "X_Scale" "1.0", (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Y_Scale" "1.0", (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "XY_Plane_Rotation" "0.0"]

def PARAMS_KROVAK_ALT2 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Pseudo_Standard_Parallel_1" "Latitude of pseudo standard parallel" (8818 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor on pseudo standard parallel" (8819 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Co-latitude of cone axis" (1036 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of origin" (8833 : Int),
    (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "X_Scale" "-1.0", (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Y_Scale" "1.0", (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "XY_Plane_Rotation" "90.0"]

def PARAMS_LABORDE_OBLIQUE_MERCATOR {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int)]

def PARAMS_LAMBERT_AZIMUTHAL_EQUAL_AREA {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_LAMBERT_CONFORMAL_CONIC_ALT1 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of natural origin" (8801 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_LAMBERT_CONFORMAL_CONIC_ALT2 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at false origin" (8826 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at false origin" (8827 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of false origin" (8822 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_2" "Latitude of 2nd standard parallel" (8824 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of false origin" (8821 : Int)]

def PARAMS_LAMBERT_CONFORMAL_CONIC_ALT3 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at false origin" (8826 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at false origin" (8827 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of false origin" (8822 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_2" "Latitude of 2nd standard parallel" (8824 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Scale_Factor" "1.0", (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of false origin" (8821 : Int)]

def PARAMS_LAMBERT_CONFORMAL_CONIC_ALT4 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at false origin" (8826 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at false origin" (8827 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of false origin" (8822 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_2" "Latitude of 2nd standard parallel" (8824 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Ellipsoid scaling factor" (1038 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of false origin" (8821 : Int)]

def PARAMS_LOCAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at projection centre" (8816 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at projection centre" (8817 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int)]

def PARAMS_LOXIMUTHAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Parallel" "Latitude of natural origin" (8801 : Int)]

def PARAMS_MERCATOR {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_MERCATOR_AUXILIARY_SPHERE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of natural origin" (8801 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Auxiliary_Sphere_Type" "0.0"]

def PARAMS_MERCATOR_VARIANT_A {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int)]

def PARAMS_MERCATOR_VARIANT_C {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Latitude_Of_Origin" "0.0"]

def PARAMS_MILLER_CYLINDRICAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_MOLLWEIDE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_NATURAL_EARTH {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_NATURAL_EARTH_II {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_NEW_ZEALAND_MAP_GRID {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Origin" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_ORTHOGRAPHIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of natural origin" (8801 : Int)]

def PARAMS_PATTERSON {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_PEIRCE_QUINCUNCIAL_ALT1 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "0.0"]

def PARAMS_PEIRCE_QUINCUNCIAL_ALT2 {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Option" "1.0"]

def PARAMS_PLATE_CARREE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_POLAR_STEREOGRAPHIC_VARIANT_A {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_POLYCONIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_QUARTIC_AUTHALIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_CENTER {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "Easting at projection centre" (8816 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "Northing at projection centre" (8817 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "XY_Plane_Rotation" "Angle from Rectified to Skew Grid" (8814 : Int)]

def PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_NATURAL_ORIGIN {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at projection centre" (8815 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Azimuth" "Azimuth at projection centre" (8813 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of projection centre" (8812 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of projection centre" (8811 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "XY_Plane_Rotation" "Angle from Rectified to Skew Grid" (8814 : Int)]

def PARAMS_ROBINSON {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_SINUSOIDAL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_STEREOGRAPHIC {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_STEREOGRAPHIC_NORTH_POLE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of origin" (8833 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of standard parallel" (8832 : Int)]

def PARAMS_STEREOGRAPHIC_SOUTH_POLE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of origin" (8833 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of standard parallel" (8832 : Int)]

def PARAMS_TIMES {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_TRANSVERSE_CYLINDRICAL_EQUAL_AREA {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_TRANSVERSE_MERCATOR {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_TRANSVERSE_MERCATOR_COMPLEX {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Scale_Factor" "Scale factor at natural origin" (8805 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Origin" "Latitude of natural origin" (8801 : Int)]

def PARAMS_TWO_POINT_EQUIDISTANT {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_1st_Point" "Latitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_2nd_Point" "Latitude of 2nd point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_1st_Point" "Longitude of 1st point" (0 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_2nd_Point" "Longitude of 2nd point" (0 : Int)]

def PARAMS_VAN_DER_GRINTEN_I {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_VERTICAL_NEAR_SIDE_PERSPECTIVE {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Longitude_Of_Center" "Longitude of topocentric origin" (8835 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Latitude_Of_Center" "Latitude of topocentric origin" (8834 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Height" "Viewpoint height" (8840 : Int)]

def PARAMS_WAGNER_IV {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.fixed (α := α)) "Latitude_Of_Origin" "0.0"]

def PARAMS_WAGNER_V {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_WAGNER_VII {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int)]

def PARAMS_WINKEL_I {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_WINKEL_II {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def PARAMS_WINKEL_TRIPEL {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriParam) :=
  #[(Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Easting" "False easting" (8806 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "False_Northing" "False northing" (8807 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Central_Meridian" "Longitude of natural origin" (8802 : Int), (Gen.iso19111.esri_parammap.EsriParam.value (α := α)) "Standard_Parallel_1" "Latitude of 1st standard parallel" (8823 : Int)]

def ESRI_METHODS {α : Type} [Num α] : (Array Gen.iso19111.esri_parammap.EsriMethod) :=
  #[({ esri_name := "Equidistant_Cylindrical", wkt2_name := "Equidistant Cylindrical", epsg_code := (1028 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_EQUIDISTANT_CYLINDRICAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Plate_Carree", wkt2_name := "Equidistant Cylindrical", epsg_code := (1028 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_PLATE_CARREE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Plate_Carree", wkt2_name := "Equidistant Cylindrical (Spherical)", epsg_code := (1029 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_PLATE_CARREE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Miller_Cylindrical", wkt2_name := "Miller Cylindrical", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MILLER_CYLINDRICAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Mercator", wkt2_name := "Mercator (variant B)", epsg_code := (9805 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MERCATOR (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Gauss_Kruger", wkt2_name := "Transverse Mercator", epsg_code := (9807 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GAUSS_KRUGER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Transverse_Mercator", wkt2_name := "Transverse Mercator", epsg_code := (9807 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_TRANSVERSE_MERCATOR (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Transverse_Mercator_Complex", wkt2_name := "Transverse Mercator", epsg_code := (9807 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_TRANSVERSE_MERCATOR_COMPLEX (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Albers", wkt2_name := "Albers Equal Area", epsg_code := (9822 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ALBERS (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Sinusoidal", wkt2_name := "Sinusoidal", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_SINUSOIDAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Mollweide", wkt2_name := "Mollweide", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MOLLWEIDE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Eckert_I", wkt2_name := "Eckert I", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_I (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Eckert_II", wkt2_name := "Eckert II", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_II (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Eckert_III", wkt2_name := "Eckert III", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_III (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Eckert_IV", wkt2_name := "Eckert IV", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_IV (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Eckert_V", wkt2_name := "Eckert V", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_V (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Eckert_VI", wkt2_name := "Eckert VI", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ECKERT_VI (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Gall_Stereographic", wkt2_name := "Gall Stereographic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GALL_STEREOGRAPHIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Winkel_I", wkt2_name := "Winkel I", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WINKEL_I (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Winkel_II", wkt2_name := "Winkel II", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WINKEL_II (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Conformal_Conic", wkt2_name := "Lambert Conic Conformal (1SP)", epsg_code := (9801 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_CONFORMAL_CONIC_ALT1 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Conformal_Conic", wkt2_name := "Lambert Conic Conformal (2SP)", epsg_code := (9802 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_CONFORMAL_CONIC_ALT2 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Conformal_Conic", wkt2_name := "Lambert Conic Conformal (2SP)", epsg_code := (9802 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_CONFORMAL_CONIC_ALT3 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Conformal_Conic", wkt2_name := "Lambert Conic Conformal (2SP Michigan)", epsg_code := (1051 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_CONFORMAL_CONIC_ALT4 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Polyconic", wkt2_name := "American Polyconic", epsg_code := (9818 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_POLYCONIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Quartic_Authalic", wkt2_name := "Quartic Authalic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_QUARTIC_AUTHALIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Loximuthal", wkt2_name := "Loximuthal", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LOXIMUTHAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Bonne", wkt2_name := "Bonne", epsg_code := (9827 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_BONNE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Hotine_Oblique_Mercator_Two_Point_Natural_Origin", wkt2_name := "Hotine Oblique Mercator Two Point Natural Origin", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_TWO_POINT_NATURAL_ORIGIN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Stereographic", wkt2_name := "Stereographic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_STEREOGRAPHIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Polar_Stereographic_Variant_A", wkt2_name := "Polar Stereographic (variant A)", epsg_code := (9810 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_POLAR_STEREOGRAPHIC_VARIANT_A (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Equidistant_Conic", wkt2_name := "Equidistant Conic", epsg_code := (1119 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_EQUIDISTANT_CONIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Cassini", wkt2_name := "Cassini-Soldner", epsg_code := (9806 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_CASSINI (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Van_der_Grinten_I", wkt2_name := "Van Der Grinten", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_VAN_DER_GRINTEN_I (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Robinson", wkt2_name := "Robinson", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ROBINSON (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Two_Point_Equidistant", wkt2_name := "Two Point Equidistant", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_TWO_POINT_EQUIDISTANT (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Azimuthal_Equidistant", wkt2_name := "Azimuthal Equidistant", epsg_code := (1125 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_AZIMUTHAL_EQUIDISTANT (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Azimuthal_Equal_Area", wkt2_name := "Lambert Azimuthal Equal Area", epsg_code := (9820 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_AZIMUTHAL_EQUAL_AREA (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Lambert_Azimuthal_Equal_Area", wkt2_name := "Lambert Azimuthal Equal Area (Spherical)", epsg_code := (1027 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LAMBERT_AZIMUTHAL_EQUAL_AREA (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Cylindrical_Equal_Area", wkt2_name := "Lambert Cylindrical Equal Area", epsg_code := (9835 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_CYLINDRICAL_EQUAL_AREA (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Cylindrical_Equal_Area", wkt2_name := "Lambert Cylindrical Equal Area (Spherical)", epsg_code := (9834 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_CYLINDRICAL_EQUAL_AREA (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Behrmann", wkt2_name := "Lambert Cylindrical Equal Area", epsg_code := (9835 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_BEHRMANN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Behrmann", wkt2_name := "Lambert Cylindrical Equal Area (Spherical)", epsg_code := (9834 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_BEHRMANN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Hotine_Oblique_Mercator_Two_Point_Center", wkt2_name := "Hotine Oblique Mercator Two Point Natural Origin", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_TWO_POINT_CENTER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Hotine_Oblique_Mercator_Azimuth_Natural_Origin", wkt2_name := "Hotine Oblique Mercator (variant A)", epsg_code := (9812 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_NATURAL_ORIGIN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Hotine_Oblique_Mercator_Azimuth_Center", wkt2_name := "Hotine Oblique Mercator (variant B)", epsg_code := (9815 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_CENTER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Double_Stereographic", wkt2_name := "Oblique Stereographic", epsg_code := (9809 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_DOUBLE_STEREOGRAPHIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Krovak", wkt2_name := "Krovak", epsg_code := (9819 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_KROVAK_ALT1 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Krovak", wkt2_name := "Krovak (North Orientated)", epsg_code := (1041 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_KROVAK_ALT2 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "New_Zealand_Map_Grid", wkt2_name := "New Zealand Map Grid", epsg_code := (9811 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_NEW_ZEALAND_MAP_GRID (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Orthographic", wkt2_name := "Orthographic (Spherical)", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_ORTHOGRAPHIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Local", wkt2_name := "Local Orthographic", epsg_code := (1130 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LOCAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Winkel_Tripel", wkt2_name := "Winkel Tripel", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WINKEL_TRIPEL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Aitoff", wkt2_name := "Aitoff", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_AITOFF (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Flat_Polar_Quartic", wkt2_name := "Flat Polar Quartic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_FLAT_POLAR_QUARTIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Craster_Parabolic", wkt2_name := "Craster Parabolic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_CRASTER_PARABOLIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Gnomonic", wkt2_name := "Gnomonic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GNOMONIC (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Times", wkt2_name := "Times", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_TIMES (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Vertical_Near_Side_Perspective", wkt2_name := "Vertical Perspective", epsg_code := (9838 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_VERTICAL_NEAR_SIDE_PERSPECTIVE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Stereographic_North_Pole", wkt2_name := "Polar Stereographic (variant B)", epsg_code := (9829 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_STEREOGRAPHIC_NORTH_POLE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Stereographic_South_Pole", wkt2_name := "Polar Stereographic (variant B)", epsg_code := (9829 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_STEREOGRAPHIC_SOUTH_POLE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Rectified_Skew_Orthomorphic_Natural_Origin", wkt2_name := "Hotine Oblique Mercator (variant A)", epsg_code := (9812 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_NATURAL_ORIGIN (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Rectified_Skew_Orthomorphic_Center", wkt2_name := "Hotine Oblique Mercator (variant B)", epsg_code := (9815 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_CENTER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Goode_Homolosine", wkt2_name := "Goode Homolosine", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GOODE_HOMOLOSINE_ALT1 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Goode_Homolosine", wkt2_name := "Interrupted Goode Homolosine", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GOODE_HOMOLOSINE_ALT2 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Goode_Homolosine", wkt2_name := "Interrupted Goode Homolosine Ocean", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GOODE_HOMOLOSINE_ALT3 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Equidistant_Cylindrical_Ellipsoidal", wkt2_name := "Equidistant Cylindrical", epsg_code := (1028 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_EQUIDISTANT_CYLINDRICAL_ELLIPSOIDAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Laborde_Oblique_Mercator", wkt2_name := "Laborde Oblique Mercator", epsg_code := (9813 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_LABORDE_OBLIQUE_MERCATOR (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Gnomonic_Ellipsoidal", wkt2_name := "Gnomonic", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GNOMONIC_ELLIPSOIDAL (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Wagner_IV", wkt2_name := "Wagner IV", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WAGNER_IV (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Wagner_V", wkt2_name := "Wagner V", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WAGNER_V (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Wagner_VII", wkt2_name := "Wagner VII", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_WAGNER_VII (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Natural_Earth", wkt2_name := "Natural Earth", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_NATURAL_EARTH (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Natural_Earth_II", wkt2_name := "Natural Earth II", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_NATURAL_EARTH_II (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Patterson", wkt2_name := "Patterson", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_PATTERSON (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Compact_Miller", wkt2_name := "Compact Miller", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_COMPACT_MILLER (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Geostationary_Satellite", wkt2_name := "Geostationary Satellite (Sweep Y)", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_GEOSTATIONARY_SATELLITE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Mercator_Auxiliary_Sphere", wkt2_name := "Popular Visualisation Pseudo Mercator", epsg_code := (1024 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MERCATOR_AUXILIARY_SPHERE (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Mercator_Variant_A", wkt2_name := "Mercator (variant A)", epsg_code := (9804 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MERCATOR_VARIANT_A (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Mercator_Variant_C", wkt2_name := "Mercator (variant B)", epsg_code := (9805 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_MERCATOR_VARIANT_C (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Transverse_Cylindrical_Equal_Area", wkt2_name := "Transverse Cylindrical Equal Area", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_TRANSVERSE_CYLINDRICAL_EQUAL_AREA (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "IGAC_Plano_Cartesiano", wkt2_name := "Colombia Urban", epsg_code := (1052 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_IGAC_PLANO_CARTESIANO (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Equal_Earth", wkt2_name := "Equal Earth", epsg_code := (1078 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_EQUAL_EARTH (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod), ({ esri_name := "Peirce_Quincuncial", wkt2_name := "Peirce Quincuncial (Square)", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_PEIRCE_QUINCUNCIAL_ALT1 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod),
    ({ esri_name := "Peirce_Quincuncial", wkt2_name := "Peirce Quincuncial (Diamond)", epsg_code := (0 : Int), params := (Gen.iso19111.esri_parammap.PARAMS_PEIRCE_QUINCUNCIAL_ALT2 (α := α) : (Array Gen.iso19111.esri_parammap.EsriParam)) } : Gen.iso19111.esri_parammap.EsriMethod)]

structure EsriChoice where
  name : String
  params : (Array Gen.iso19111.esri_parammap.EsriParam)
deriving Inhabited, Repr, DecidableEq

structure EsriImportedParam (α : Type) where
  name : String
  epsg_code : Int
  value : α
deriving Inhabited

structure EsriImported (α : Type) where
  method_name : String
  epsg_code : Int
  conversion_name : String
  parameters : (Array (Gen.iso19111.esri_parammap.EsriImportedParam α))
deriving Inhabited

inductive EsriRowChoice where
  | Guessed
  | AnyScore
deriving Inhabited, Repr, DecidableEq
def EsriRowChoice.toIdx : EsriRowChoice → Int
  | .Guessed => 0
  | .AnyScore => 1

inductive ReferenceSurface where
  | Sphere
  | Ellipsoid
deriving Inhabited, Repr, DecidableEq
def ReferenceSurface.toIdx : ReferenceSurface → Int
  | .Sphere => 0
  | .Ellipsoid => 1

structure RowScore where
  hits : Int
  misses : Int
deriving Inhabited, Repr, DecidableEq

def contains_ci {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

def esri_param_name {α : Type} [Num α] (param : Gen.iso19111.esri_parammap.EsriParam) : String :=
  match param with | Gen.iso19111.esri_parammap.EsriParam.Value esri_name _ _ | Gen.iso19111.esri_parammap.EsriParam.Fixed esri_name _ | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name _ _ _ => esri_name

def first_mapping {α : Type} [Num α] (name : String) (epsg_code : Int) : (Option Gen.iso19111.esri_parammap.EsriMethod) :=
  (Gen.iso19111.esri_parammap.ESRI_METHODS (α := α) : (Array Gen.iso19111.esri_parammap.EsriMethod)).find? (fun (method : Gen.iso19111.esri_parammap.EsriMethod) => ((decide (epsg_code ≠ (0 : Int))) && (decide (method.epsg_code = epsg_code))) || (Rs.eqIgnoreCase method.wkt2_name name))

def numbers_equal {α : Type} [Num α] (left : String) (right : String) : Bool :=
  match ((Rs.parseF (Rs.trim left) : Except Unit α), (Rs.parseF (Rs.trim right) : Except Unit α)) with | (.ok left, .ok right) => (decide (Num.eq left right)) | _ => false

def position_ci {α : Type} [Num α] (present : (Array (String × String))) (name : String) : (Option Int) :=
  (present.findIdx? (fun ((got, _) : (String × String)) => Rs.eqIgnoreCase got name)).map Int.ofNat

def param_text {α : Type} [Num α] (present : (Array (String × String))) (name : String) : (Option String) :=
  Option.map (fun (index : Int) => (Rs.idx present index).2) ((Gen.iso19111.esri_parammap.position_ci (α := α)) present name)

def parse_esri_number {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("unhandled parameter value type : " ++ text)) (Rs.parseF (Rs.trim text) : Except Unit α)

def score_esri_row {α : Type} [Num α] (mapping : Gen.iso19111.esri_parammap.EsriMethod) (present : (Array (String × String))) : ((Option Gen.iso19111.esri_parammap.RowScore) × (Array (String × String))) := Id.run do
  let mut present := present
  let mut hits := (0 : Int)
  let mut misses := (0 : Int)
  for param in mapping.params do
    let name := (Gen.iso19111.esri_parammap.esri_param_name (α := α)) param
    match (Gen.iso19111.esri_parammap.position_ci (α := α)) present name with
    | .some index =>
      match param with
      | Gen.iso19111.esri_parammap.EsriParam.Fixed _ text =>
        if ¬ (((Gen.iso19111.esri_parammap.numbers_equal (α := α)) (Rs.idx present index).2 text) = true) then
          return (none, present)
      | _ =>
        pure ()
      hits := hits + (1 : Int)
    | _ =>
      match param with
      | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name _ _ text =>
        present := present.push (esri_name, text)
      | _ =>
        misses := misses + (1 : Int)
  return (some ({ hits := hits, misses := misses } : Gen.iso19111.esri_parammap.RowScore), present)

def set_param {α : Type} [Num α] (present : (Array (String × String))) (name : String) (value : String) : (Array (String × String)) := Id.run do
  let mut present := present
  match (Gen.iso19111.esri_parammap.position_ci (α := α)) present name with
  | .some index =>
    present := Rs.setIdx present index ((Rs.idx present index).1, value)
  | _ =>
    present := present.push (name, value)
  return present

def spherical_or_ellipsoidal {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) : Gen.iso19111.parammap.MethodMap := Id.run do
  let sphere := match surface with | Gen.iso19111.esri_parammap.ReferenceSurface.Sphere => true | _ => false
  let mut t'1 : Int := default
  match method.epsg_code with
  | 9834 | 9835 =>
    if sphere = true then
      t'1 := (9834 : Int)
    else
      t'1 := (9835 : Int)
  | 1027 | 9820 =>
    if sphere = true then
      t'1 := (1027 : Int)
    else
      t'1 := (9820 : Int)
  | 1028 | 1029 =>
    if sphere = true then
      t'1 := (1029 : Int)
    else
      t'1 := (1028 : Int)
  | _ =>
    return method
  let code := t'1
  return ((Gen.iso19111.parammap.method_by_code (α := α)) code).getD method

def wkt2_link {α : Type} [Num α] (param : Gen.iso19111.esri_parammap.EsriParam) : (Option (String × String)) :=
  match param with | Gen.iso19111.esri_parammap.EsriParam.Value esri_name wkt2_name _ | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name wkt2_name _ _ => some (esri_name, wkt2_name) | Gen.iso19111.esri_parammap.EsriParam.Fixed _ _ => none

end Gen.iso19111.esri_parammap

end ProjModel
