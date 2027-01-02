-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_IGN {α : Type} [Num α] : Int :=
  (1087 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_GEOCENTRIC_TRANSLATION_FILE {α : Type} [Num α] : String :=
  "Geocentric translation file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_GEOCENTRIC_TRANSLATION_FILE {α : Type} [Num α] : Int :=
  (8727 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : String :=
  "Geoid (height correction) model file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_2D {α : Type} [Num α] : Int :=
  (1074 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_3D {α : Type} [Num α] : Int :=
  (1075 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NTV1 {α : Type} [Num α] : Int :=
  (9614 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude difference file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude and longitude difference file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Longitude difference file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8657 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8656 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8658 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.GENERAL_SHIFT_GTIFF {α : Type} [Num α] : String :=
  "GENERAL_SHIFT_GTIFF"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_ELLIPOISDAL_HEIGHT_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Latitude, longitude and ellipsoidal height difference file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_BY_GRID_CANADA_NTV2_VEL {α : Type} [Num α] : Int :=
  (1070 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_GEOCEN_DOMAIN_NEU_VELOCITY_GRID_GRAVSOFT {α : Type} [Num α] : Int :=
  (1139 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_GEOG3D_DOMAIN_NEU_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1141 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : String :=
  "Point motion velocity grid file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : String :=
  "Point motion velocity north grid file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : Int :=
  (1050 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : Int :=
  (1072 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_CARTESIAN_GRID_OFFSETS_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1138 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_GEOGRAPHIC2D_OFFSETS_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1145 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1114 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_NEW_ZEALAND_DEFORMATION_MODEL {α : Type} [Num α] : Int :=
  (1079 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_VERTICAL_OFFSET_BY_TIN_INTERPOLATION_JSON {α : Type} [Num α] : Int :=
  (1137 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_VERTICAL_OFFSET_USING_NEU_VELOCITY_GRID_NTV2_VEL {α : Type} [Num α] : Int :=
  (1113 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_TIN_OFFSET_FILE {α : Type} [Num α] : String :=
  "TIN offset file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_TIN_OFFSET_FILE {α : Type} [Num α] : Int :=
  (1064 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_GTG_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1142 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_USING_NEU_VELOCITY_GRID_GTG {α : Type} [Num α] : Int :=
  (1144 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_POSITION_VECTOR_GEOCENTRIC_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1143 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.METHOD_VERTCON {α : Type} [Num α] : Int :=
  (9658 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : String :=
  "Geoid model difference file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.NAME_VERTICAL_OFFSET_FILE {α : Type} [Num α] : String :=
  "Vertical offset file"

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (1063 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.PARAMETER_VERTICAL_OFFSET_FILE {α : Type} [Num α] : Int :=
  (8732 : Int)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.REGULAR_VERTICAL_GRID_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1071 : Int), (1080 : Int), (1084 : Int), (1085 : Int), (1101 : Int), (1112 : Int), (1126 : Int), (1129 : Int)]

end ProjModel
