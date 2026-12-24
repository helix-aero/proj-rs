-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.bound

def GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

def GEOID_CORRECTION_FILENAME_NAME {α : Type} [Num α] : String :=
  "Geoid (height correction) model file"

def GRAVITY_RELATED_HEIGHT_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1025 : Int), (1030 : Int), (1045 : Int), (1047 : Int), (1048 : Int), (1050 : Int),
    (1059 : Int), (1088 : Int), (1060 : Int), (1072 : Int), (1073 : Int), (1081 : Int),
    (1083 : Int), (1089 : Int), (1090 : Int), (1091 : Int), (1092 : Int), (1093 : Int),
    (1094 : Int), (1095 : Int), (1096 : Int), (1097 : Int), (1098 : Int), (1100 : Int),
    (1103 : Int), (1105 : Int), (1109 : Int), (1110 : Int), (1115 : Int), (1118 : Int),
    (1122 : Int), (1124 : Int), (1126 : Int), (1127 : Int), (1128 : Int), (1135 : Int),
    (9661 : Int), (9662 : Int), (9663 : Int), (9664 : Int), (9665 : Int), (9635 : Int)]

def HEIGHT_TO_GEOG3D_METHOD {α : Type} [Num α] : String :=
  "GravityRelatedHeight to Geographic3D"

def HORIZONTAL_SHIFT_GTIFF {α : Type} [Num α] : String :=
  "HORIZONTAL_SHIFT_GTIFF"

inductive Helmert where
  | CoordinateFrame
  | PositionVector
  | Translation
deriving Inhabited, Repr, DecidableEq
def Helmert.toIdx : Helmert → Int
  | .CoordinateFrame => 0
  | .PositionVector => 1
  | .Translation => 2

def METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

def METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

def NADCON_LATITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8657"

def NADCON_LONGITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8658"

def NTV2_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8656"

def contains_ci {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

def fix_negative_zero {α : Type} [Num α] (value : α) : α :=
  if Num.eq value (0.0 : α) then (0.0 : α) else value

def starts_with_ci {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (Option.map (fun (head : String) => Rs.eqIgnoreCase head prefix') (Rs.getStr text 0 (Rs.slen prefix'))).getD false

end Gen.iso19111.bound

end ProjModel
