-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.PROJ_BASED_METHOD {α : Type} [Num α] : String :=
  "PROJ-based operation method"

inductive Gen.iso19111.transform_export.HelmertParams where
  | Three
  | Seven
  | Fifteen
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.transform_export.HelmertParams.toIdx : Gen.iso19111.transform_export.HelmertParams → Int
  | .Three => 0
  | .Seven => 1
  | .Fifteen => 2

@[nospecialize] def Gen.iso19111.transform_export.ARC_SECOND {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

@[nospecialize] def Gen.iso19111.transform_export.YEAR {α : Type} [Num α] : α :=
  (31556925.445 : α)

@[nospecialize] def Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR {α : Type} [Num α] : α :=
  (((Num.pi : α) / (180.0 : α)) / (3600.0 : α)) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

@[nospecialize] def Gen.iso19111.transform_export.METRE_PER_YEAR {α : Type} [Num α] : α :=
  (1.0 : α) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

@[nospecialize] def Gen.iso19111.transform_export.PARTS_PER_MILLION {α : Type} [Num α] : α :=
  (1.0e-6 : α)

@[nospecialize] def Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR {α : Type} [Num α] : α :=
  (1.0e-6 : α) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

structure Gen.iso19111.transform_export.HelmertKind where
  position_vector : Bool
  params : Gen.iso19111.transform_export.HelmertParams
  full_matrix : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.transform_export.ci_contains {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

@[nospecialize] def Gen.iso19111.transform_export.is_time_dependent {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Time dependent") || ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Time-dependent")

@[nospecialize] def Gen.iso19111.transform_export.METHOD_AFFINE_3D {α : Type} [Num α] : String :=
  "3D Affine parametric transformation"

@[nospecialize] def Gen.iso19111.transform_export.FOOT {α : Type} [Num α] : α :=
  (0.3048 : α)

@[nospecialize] def Gen.iso19111.transform_export.US_FOOT {α : Type} [Num α] : α :=
  (0.304800609601219241184 : α)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS {α : Type} [Num α] : Int :=
  (9660 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_OFFSETS {α : Type} [Num α] : Int :=
  (9619 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_ABRIDGED_MOLODENSKY {α : Type} [Num α] : Int :=
  (9605 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_AFFINE {α : Type} [Num α] : Int :=
  (9624 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_AXIS_ORDER_REVERSAL_2D {α : Type} [Num α] : Int :=
  (9843 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_AXIS_ORDER_REVERSAL_3D {α : Type} [Num α] : Int :=
  (9844 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_CARTESIAN_GRID_OFFSETS {α : Type} [Num α] : Int :=
  (9656 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_CHANGE_VERTICAL_UNIT {α : Type} [Num α] : Int :=
  (1069 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOCENTRIC_GRID_IGN {α : Type} [Num α] : Int :=
  (1087 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_AND_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1142 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITY_GRID_GTG {α : Type} [Num α] : Int :=
  (1144 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS {α : Type} [Num α] : Int :=
  (9618 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID {α : Type} [Num α] : Int :=
  (1114 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_TO_GEOG2D_GRAVITY_HEIGHT {α : Type} [Num α] : Int :=
  (1131 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_TO_GRAVITY_HEIGHT {α : Type} [Num α] : Int :=
  (1136 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_GEOGRAPHIC_GEOCENTRIC {α : Type} [Num α] : Int :=
  (9602 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_HEIGHT_DEPTH_REVERSAL {α : Type} [Num α] : Int :=
  (1068 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_LONGITUDE_ROTATION {α : Type} [Num α] : Int :=
  (9601 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_MOLODENSKY {α : Type} [Num α] : Int :=
  (9604 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_POSITION_VECTOR_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1143 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_SEISMIC_BIN_GRID_I_EQ_J_MINUS_90 {α : Type} [Num α] : Int :=
  (1049 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_SEISMIC_BIN_GRID_I_EQ_J_PLUS_90 {α : Type} [Num α] : Int :=
  (9666 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_SIMILARITY {α : Type} [Num α] : Int :=
  (9621 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET {α : Type} [Num α] : Int :=
  (9616 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET_AND_SLOPE {α : Type} [Num α] : Int :=
  (1046 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET_NEU_VELOCITY_GRID {α : Type} [Num α] : Int :=
  (1113 : Int)

inductive Gen.iso19111.transform_export.GeoidShift where
  | Forward
  | InverseMethod
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.transform_export.GeoidShift.toIdx : Gen.iso19111.transform_export.GeoidShift → Int
  | .Forward => 0
  | .InverseMethod => 1

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_GEOID_HEIGHT {α : Type} [Num α] : Int :=
  (8604 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_SOURCE_EPOCH {α : Type} [Num α] : Int :=
  (1068 : Int)

inductive Gen.iso19111.transform_export.PushV3 where
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.transform_export.PushV3.toIdx : Gen.iso19111.transform_export.PushV3 → Int
  | .Yes => 0
  | .No => 1

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_TARGET_EPOCH {α : Type} [Num α] : Int :=
  (1069 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : Int :=
  (1050 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : Int :=
  (1072 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NEW_ZEALAND_DEFORMATION_MODEL {α : Type} [Num α] : Int :=
  (1079 : Int)

@[nospecialize] def Gen.iso19111.transform_export.GEOG3D_TO_HEIGHT_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1025 : Int), (1030 : Int), (1045 : Int), (1047 : Int), (1048 : Int), (1050 : Int),
    (1059 : Int), (1088 : Int), (1060 : Int), (1072 : Int), (1073 : Int), (1081 : Int),
    (1083 : Int), (1089 : Int), (1090 : Int), (1091 : Int), (1092 : Int), (1093 : Int),
    (1094 : Int), (1095 : Int), (1096 : Int), (1097 : Int), (1098 : Int), (1100 : Int),
    (1103 : Int), (1105 : Int), (1109 : Int), (1110 : Int), (1115 : Int), (1118 : Int),
    (1122 : Int), (1124 : Int), (1126 : Int), (1127 : Int), (1128 : Int), (1135 : Int),
    (9661 : Int), (9662 : Int), (9663 : Int), (9664 : Int), (9665 : Int), (9635 : Int)]

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NADCON5_2D {α : Type} [Num α] : Int :=
  (1074 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NADCON5_3D {α : Type} [Num α] : Int :=
  (1075 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NTV1 {α : Type} [Num α] : Int :=
  (9614 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8657 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_LAT_LON_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8656 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8658 : Int)

@[nospecialize] def Gen.iso19111.transform_export.INVERSE_OF_PREFIX {α : Type} [Num α] : String :=
  "Inverse of "

@[nospecialize] def Gen.iso19111.transform_export.is_gtiff_method {α : Type} [Num α] (name : String) : Bool :=
  (let forward := (let t'1 := Rs.getStr name 0 (Rs.slen (Gen.iso19111.transform_export.INVERSE_OF_PREFIX (α := α) : String)); match t'1 with | some prefix' => (if ((Rs.eqIgnoreCase prefix' (Gen.iso19111.transform_export.INVERSE_OF_PREFIX (α := α) : String)) = true) then (Rs.sliceStr name (Rs.slen (Gen.iso19111.transform_export.INVERSE_OF_PREFIX (α := α) : String)) (Rs.slen name)) else (match t'1 with | _ => name)) | _ => (match t'1 with | _ => name)); (Rs.eqIgnoreCase forward "HORIZONTAL_SHIFT_GTIFF") || (Rs.eqIgnoreCase forward "GENERAL_SHIFT_GTIFF"))

@[nospecialize] def Gen.iso19111.transform_export.METHOD_TIN_CARTESIAN {α : Type} [Num α] : Int :=
  (1138 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_TIN_GEOGRAPHIC2D {α : Type} [Num α] : Int :=
  (1145 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_TIN_VERTICAL {α : Type} [Num α] : Int :=
  (1137 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_TIN_OFFSET_FILE {α : Type} [Num α] : Int :=
  (1064 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NRCAN_BYN {α : Type} [Num α] : Int :=
  (1112 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_NRCAN_GEOID_DIFFERENCE {α : Type} [Num α] : Int :=
  (1126 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_VERTCON {α : Type} [Num α] : Int :=
  (9658 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (1063 : Int)

@[nospecialize] def Gen.iso19111.transform_export.PARAMETER_VERTICAL_OFFSET_FILE {α : Type} [Num α] : Int :=
  (8732 : Int)

@[nospecialize] def Gen.iso19111.transform_export.REGULAR_VERTICAL_GRID_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1071 : Int), (1080 : Int), (1084 : Int), (1085 : Int), (1129 : Int), (1101 : Int)]

structure Gen.iso19111.transform_export.MolodenskyBadekasKind where
  position_vector : Bool
  push_pop_v3 : Gen.iso19111.transform_export.PushV3
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.transform_export.molodensky_badekas_kind {α : Type} [Num α] (code : Int) : (Option Gen.iso19111.transform_export.MolodenskyBadekasKind) := Id.run do
  let mut t'1 : (Bool × Bool) := default
  match code with
  | 1034 | 1039 =>
    t'1 := (false, false)
  | 9636 =>
    t'1 := (false, true)
  | 1061 | 1062 =>
    t'1 := (true, false)
  | 1063 =>
    t'1 := (true, true)
  | _ =>
    return none
  let (position_vector, geographic_2d) := t'1
  return some ({ position_vector := position_vector, push_pop_v3 := if geographic_2d = true then Gen.iso19111.transform_export.PushV3.Yes else Gen.iso19111.transform_export.PushV3.No } : Gen.iso19111.transform_export.MolodenskyBadekasKind)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_POINT_MOTION_CANADA_NTV2_VEL {α : Type} [Num α] : Int :=
  (1070 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_POINT_MOTION_GEOCEN_NEU_GRAVSOFT {α : Type} [Num α] : Int :=
  (1139 : Int)

@[nospecialize] def Gen.iso19111.transform_export.METHOD_POINT_MOTION_GEOG3D_NEU_NTV2_VEL {α : Type} [Num α] : Int :=
  (1141 : Int)

end ProjModel
