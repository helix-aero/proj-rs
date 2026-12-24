-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.proj_grid_substitution

def GENERAL_SHIFT_GTIFF {α : Type} [Num α] : String :=
  "GENERAL_SHIFT_GTIFF"

def METHOD_CARTESIAN_GRID_OFFSETS_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1138 : Int)

def METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_GTG_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1142 : Int)

def METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_IGN {α : Type} [Num α] : Int :=
  (1087 : Int)

def METHOD_GEOCENTRIC_TRANSLATIONS_USING_NEU_VELOCITY_GRID_GTG {α : Type} [Num α] : Int :=
  (1144 : Int)

def METHOD_GEOGRAPHIC2D_OFFSETS_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1145 : Int)

def METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1114 : Int)

def METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

def METHOD_NADCON5_2D {α : Type} [Num α] : Int :=
  (1074 : Int)

def METHOD_NADCON5_3D {α : Type} [Num α] : Int :=
  (1075 : Int)

def METHOD_NEW_ZEALAND_DEFORMATION_MODEL {α : Type} [Num α] : Int :=
  (1079 : Int)

def METHOD_NTV1 {α : Type} [Num α] : Int :=
  (9614 : Int)

def METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

def METHOD_POINT_MOTION_BY_GRID_CANADA_NTV2_VEL {α : Type} [Num α] : Int :=
  (1070 : Int)

def METHOD_POINT_MOTION_GEOCEN_DOMAIN_NEU_VELOCITY_GRID_GRAVSOFT {α : Type} [Num α] : Int :=
  (1139 : Int)

def METHOD_POINT_MOTION_GEOG3D_DOMAIN_NEU_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1141 : Int)

def METHOD_POSITION_VECTOR_GEOCENTRIC_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1143 : Int)

def METHOD_VERTCON {α : Type} [Num α] : Int :=
  (9658 : Int)

def METHOD_VERTICAL_OFFSET_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1137 : Int)

def METHOD_VERTICAL_OFFSET_USING_NEU_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1113 : Int)

def NAME_GEOCENTRIC_TRANSLATION_FILE {α : Type} [Num α] : String :=
  "Geocentric translation file"

def NAME_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : String :=
  "Geoid (height correction) model file"

def NAME_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Geoid model difference file"

def NAME_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude difference file"

def NAME_LATITUDE_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude and longitude difference file"

def NAME_LATITUDE_LONGITUDE_ELLIPOISDAL_HEIGHT_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude, longitude and ellipsoidal height difference file"

def NAME_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Longitude difference file"

def NAME_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : String :=
  "Point motion velocity grid file"

def NAME_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : String :=
  "Point motion velocity north grid file"

def NAME_TIN_OFFSET_FILE {α : Type} [Num α] : String :=
  "TIN offset file"

def NAME_VERTICAL_OFFSET_FILE {α : Type} [Num α] : String :=
  "Vertical offset file"

def PARAMETER_GEOCENTRIC_TRANSLATION_FILE {α : Type} [Num α] : Int :=
  (8727 : Int)

def PARAMETER_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

def PARAMETER_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (1063 : Int)

def PARAMETER_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8657 : Int)

def PARAMETER_LATITUDE_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8656 : Int)

def PARAMETER_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8658 : Int)

def PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : Int :=
  (1050 : Int)

def PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : Int :=
  (1072 : Int)

def PARAMETER_TIN_OFFSET_FILE {α : Type} [Num α] : Int :=
  (1064 : Int)

def PARAMETER_VERTICAL_OFFSET_FILE {α : Type} [Num α] : Int :=
  (8732 : Int)

def REGULAR_VERTICAL_GRID_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1071 : Int), (1080 : Int), (1084 : Int), (1085 : Int), (1101 : Int), (1112 : Int), (1126 : Int), (1129 : Int)]

def epsg_parameter {α : Type} [Num α] (code : Int) (name : String) (filename : String) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := "EPSG", code := toString code, value := (Gen.iso19111.model.ParameterValue.filename (α := α)) filename } : (Gen.iso19111.model.Parameter α))

end Gen.iso19111.proj_grid_substitution

end ProjModel
