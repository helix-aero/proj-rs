-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.json
import ProjModel.Gen.iso19111.pipeline
import ProjModel.Gen.iso19111.projstring

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.transform_export

def ARC_SECOND {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

def YEAR {α : Type} [Num α] : α :=
  (31556925.445 : α)

def ARC_SECOND_PER_YEAR {α : Type} [Num α] : α :=
  (((Num.pi : α) / (180.0 : α)) / (3600.0 : α)) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

def FOOT {α : Type} [Num α] : α :=
  (0.3048 : α)

def GEOG3D_TO_HEIGHT_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1025 : Int), (1030 : Int), (1045 : Int), (1047 : Int), (1048 : Int), (1050 : Int),
    (1059 : Int), (1088 : Int), (1060 : Int), (1072 : Int), (1073 : Int), (1081 : Int),
    (1083 : Int), (1089 : Int), (1090 : Int), (1091 : Int), (1092 : Int), (1093 : Int),
    (1094 : Int), (1095 : Int), (1096 : Int), (1097 : Int), (1098 : Int), (1100 : Int),
    (1103 : Int), (1105 : Int), (1109 : Int), (1110 : Int), (1115 : Int), (1118 : Int),
    (1122 : Int), (1124 : Int), (1126 : Int), (1127 : Int), (1128 : Int), (1135 : Int),
    (9661 : Int), (9662 : Int), (9663 : Int), (9664 : Int), (9665 : Int), (9635 : Int)]

inductive GeoidShift where
  | Forward
  | InverseMethod
deriving Inhabited, Repr, DecidableEq
def GeoidShift.toIdx : GeoidShift → Int
  | .Forward => 0
  | .InverseMethod => 1

inductive HelmertParams where
  | Three
  | Seven
  | Fifteen
deriving Inhabited, Repr, DecidableEq
def HelmertParams.toIdx : HelmertParams → Int
  | .Three => 0
  | .Seven => 1
  | .Fifteen => 2

structure HelmertKind where
  position_vector : Bool
  params : Gen.iso19111.transform_export.HelmertParams
  full_matrix : Bool
deriving Inhabited, Repr, DecidableEq

def INVERSE_OF_PREFIX {α : Type} [Num α] : String :=
  "Inverse of "

def METHOD_ABRIDGED_MOLODENSKY {α : Type} [Num α] : Int :=
  (9605 : Int)

def METHOD_AFFINE {α : Type} [Num α] : Int :=
  (9624 : Int)

def METHOD_AXIS_ORDER_REVERSAL_2D {α : Type} [Num α] : Int :=
  (9843 : Int)

def METHOD_AXIS_ORDER_REVERSAL_3D {α : Type} [Num α] : Int :=
  (9844 : Int)

def METHOD_CARTESIAN_GRID_OFFSETS {α : Type} [Num α] : Int :=
  (9656 : Int)

def METHOD_CHANGE_VERTICAL_UNIT {α : Type} [Num α] : Int :=
  (1069 : Int)

def METHOD_GEOCENTRIC_GRID_IGN {α : Type} [Num α] : Int :=
  (1087 : Int)

def METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_AND_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1142 : Int)

def METHOD_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITY_GRID_GTG {α : Type} [Num α] : Int :=
  (1144 : Int)

def METHOD_GEOGRAPHIC2D_OFFSETS {α : Type} [Num α] : Int :=
  (9619 : Int)

def METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS {α : Type} [Num α] : Int :=
  (9618 : Int)

def METHOD_GEOGRAPHIC3D_OFFSETS {α : Type} [Num α] : Int :=
  (9660 : Int)

def METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID {α : Type} [Num α] : Int :=
  (1114 : Int)

def METHOD_GEOGRAPHIC3D_TO_GEOG2D_GRAVITY_HEIGHT {α : Type} [Num α] : Int :=
  (1131 : Int)

def METHOD_GEOGRAPHIC3D_TO_GRAVITY_HEIGHT {α : Type} [Num α] : Int :=
  (1136 : Int)

def METHOD_GEOGRAPHIC_GEOCENTRIC {α : Type} [Num α] : Int :=
  (9602 : Int)

def METHOD_HEIGHT_DEPTH_REVERSAL {α : Type} [Num α] : Int :=
  (1068 : Int)

def METHOD_LONGITUDE_ROTATION {α : Type} [Num α] : Int :=
  (9601 : Int)

def METHOD_MOLODENSKY {α : Type} [Num α] : Int :=
  (9604 : Int)

def METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

def METHOD_NADCON5_2D {α : Type} [Num α] : Int :=
  (1074 : Int)

def METHOD_NADCON5_3D {α : Type} [Num α] : Int :=
  (1075 : Int)

def METHOD_NEW_ZEALAND_DEFORMATION_MODEL {α : Type} [Num α] : Int :=
  (1079 : Int)

def METHOD_NRCAN_BYN {α : Type} [Num α] : Int :=
  (1112 : Int)

def METHOD_NRCAN_GEOID_DIFFERENCE {α : Type} [Num α] : Int :=
  (1126 : Int)

def METHOD_NTV1 {α : Type} [Num α] : Int :=
  (9614 : Int)

def METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

def METHOD_POINT_MOTION_CANADA_NTV2_VEL {α : Type} [Num α] : Int :=
  (1070 : Int)

def METHOD_POINT_MOTION_GEOCEN_NEU_GRAVSOFT {α : Type} [Num α] : Int :=
  (1139 : Int)

def METHOD_POINT_MOTION_GEOG3D_NEU_NTV2_VEL {α : Type} [Num α] : Int :=
  (1141 : Int)

def METHOD_POSITION_VECTOR_NEU_VELOCITIES_GTG {α : Type} [Num α] : Int :=
  (1143 : Int)

def METHOD_SEISMIC_BIN_GRID_I_EQ_J_MINUS_90 {α : Type} [Num α] : Int :=
  (1049 : Int)

def METHOD_SEISMIC_BIN_GRID_I_EQ_J_PLUS_90 {α : Type} [Num α] : Int :=
  (9666 : Int)

def METHOD_SIMILARITY {α : Type} [Num α] : Int :=
  (9621 : Int)

def METHOD_TIN_CARTESIAN {α : Type} [Num α] : Int :=
  (1138 : Int)

def METHOD_TIN_GEOGRAPHIC2D {α : Type} [Num α] : Int :=
  (1145 : Int)

def METHOD_TIN_VERTICAL {α : Type} [Num α] : Int :=
  (1137 : Int)

def METHOD_VERTCON {α : Type} [Num α] : Int :=
  (9658 : Int)

def METHOD_VERTICAL_OFFSET {α : Type} [Num α] : Int :=
  (9616 : Int)

def METHOD_VERTICAL_OFFSET_AND_SLOPE {α : Type} [Num α] : Int :=
  (1046 : Int)

def METHOD_VERTICAL_OFFSET_NEU_VELOCITY_GRID {α : Type} [Num α] : Int :=
  (1113 : Int)

def METRE_PER_YEAR {α : Type} [Num α] : α :=
  (1.0 : α) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

inductive PushV3 where
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def PushV3.toIdx : PushV3 → Int
  | .Yes => 0
  | .No => 1

structure MolodenskyBadekasKind where
  position_vector : Bool
  push_pop_v3 : Gen.iso19111.transform_export.PushV3
deriving Inhabited, Repr, DecidableEq

def PARAMETER_GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

def PARAMETER_GEOID_HEIGHT {α : Type} [Num α] : Int :=
  (8604 : Int)

def PARAMETER_GEOID_MODEL_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (1063 : Int)

def PARAMETER_LATITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8657 : Int)

def PARAMETER_LAT_LON_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8656 : Int)

def PARAMETER_LONGITUDE_DIFFERENCE_FILE {α : Type} [Num α] : Int :=
  (8658 : Int)

def PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE {α : Type} [Num α] : Int :=
  (1050 : Int)

def PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE {α : Type} [Num α] : Int :=
  (1072 : Int)

def PARAMETER_SOURCE_EPOCH {α : Type} [Num α] : Int :=
  (1068 : Int)

def PARAMETER_TARGET_EPOCH {α : Type} [Num α] : Int :=
  (1069 : Int)

def PARAMETER_TIN_OFFSET_FILE {α : Type} [Num α] : Int :=
  (1064 : Int)

def PARAMETER_VERTICAL_OFFSET_FILE {α : Type} [Num α] : Int :=
  (8732 : Int)

def PARTS_PER_MILLION {α : Type} [Num α] : α :=
  (1.0e-6 : α)

def PARTS_PER_MILLION_PER_YEAR {α : Type} [Num α] : α :=
  (1.0e-6 : α) / (Gen.iso19111.transform_export.YEAR (α := α) : α)

def PROJ_BASED_METHOD {α : Type} [Num α] : String :=
  "PROJ-based operation method"

def REGULAR_VERTICAL_GRID_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1071 : Int), (1080 : Int), (1084 : Int), (1085 : Int), (1129 : Int), (1101 : Int)]

def US_FOOT {α : Type} [Num α] : α :=
  (0.304800609601219241184 : α)

def approximate_unit {α : Type} [Num α] (code : Int) : (Option (α × (Gen.iso19111.model.UnitOfMeasure α))) := Id.run do
  let mut t'1 : (α × (Gen.iso19111.model.UnitOfMeasure α)) := default
  let t'2 := code
  if (8605 : Int) ≤ t'2 ∧ t'2 ≤ (8607 : Int) then
    t'1 := ((1.0 : α), Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  else
    if (8608 : Int) ≤ t'2 ∧ t'2 ≤ (8610 : Int) then
      t'1 := ((Gen.iso19111.transform_export.ARC_SECOND (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α) Gen.iso19111.model.UnitKind.Angular)
    else
      if t'2 = (8611 : Int) then
        t'1 := ((Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million" (Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α) Gen.iso19111.model.UnitKind.Scale)
      else
        if (1040 : Int) ≤ t'2 ∧ t'2 ≤ (1042 : Int) then
          t'1 := ((Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "metres per year" (Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Linear)
        else
          if (1043 : Int) ≤ t'2 ∧ t'2 ≤ (1045 : Int) then
            t'1 := ((Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-seconds per year" (Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Angular)
          else
            if t'2 = (1046 : Int) then
              t'1 := ((Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million per year" (Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Scale)
            else
              return none
  return some t'1

def axis_order {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Option String) :=
  match Gen.iso19111.model.Axis.direction' (α := α) axis with | "west" => some "-1" | "east" => some "1" | "south" => some "-2" | "north" => some "2" | _ => none

def axis_swap {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  if (Int.ofNat axes.size) < (2 : Int) then
    return formatter
  let (.some first, .some second) := ((Gen.iso19111.transform_export.axis_order (α := α)) (Rs.idx axes (0 : Int)), (Gen.iso19111.transform_export.axis_order (α := α)) (Rs.idx axes (1 : Int)))
    | return formatter
  if (first ≠ "1") ∨ (second ≠ "2") then
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'2
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" (first ++ "," ++ second)
    formatter := t'4
  return formatter

def ci_contains {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

def geographic_required {α : Type} [Num α] (method : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeographicCRS")

def invalid_geographic_geocentric {α : Type} [Num α] : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format "Invalid nature of source and/or targetCRS for Geographic/Geocentric conversion"

def is_gtiff_method {α : Type} [Num α] (name : String) : Bool :=
  (let forward := match Rs.getStr name 0 (Rs.slen (Gen.iso19111.transform_export.INVERSE_OF_PREFIX (α := α) : String)) with | .some prefix' => Rs.sliceStr name (Rs.slen (Gen.iso19111.transform_export.INVERSE_OF_PREFIX (α := α) : String)) (Rs.slen name) | _ => name; (Rs.eqIgnoreCase forward "HORIZONTAL_SHIFT_GTIFF") || (Rs.eqIgnoreCase forward "GENERAL_SHIFT_GTIFF"))

def is_time_dependent {α : Type} [Num α] (name : String) : Bool :=
  ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Time dependent") || ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Time-dependent")

def molodensky_badekas_kind {α : Type} [Num α] (code : Int) : (Option Gen.iso19111.transform_export.MolodenskyBadekasKind) := Id.run do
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

def not_geodetic_or_geographic {α : Type} [Num α] (method : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeodeticCRS / GeographicCRS")

def proj_linear_name {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.iso19111.projstring.proj_unit_name (α := α)) ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" to_si Gen.iso19111.model.UnitKind.Linear)

def set_step_years {α : Type} [Num α] (source : (Option α)) (target : (Option α)) : ((Option α) × (Option α)) :=
  (let round := fun (epoch : (Option α)) => (Option.map (Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) epoch).filter (fun (year : α) => decide (year > (0.0 : α))); match (round source, round target) with | (.some year, .none) | (.none, .some year) => (some year, some year) | other => other)

def units_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (let left_si := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left; decide ((Num.abs (left_si - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-10 : α) * (Num.abs left_si))))

end Gen.iso19111.transform_export

end ProjModel
