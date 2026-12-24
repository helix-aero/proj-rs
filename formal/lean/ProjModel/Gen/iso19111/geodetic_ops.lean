-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.geodetic_ops

def BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

def BALLPARK_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Ballpark geographic offset"

inductive BallparkRule where
  | ByDatum (same_datum : Bool)
  | Forced
deriving Inhabited, Repr, DecidableEq

def BallparkRule.same_datum {α : Type} [Num α] (self : Gen.iso19111.geodetic_ops.BallparkRule) : Bool :=
  match self with | Gen.iso19111.geodetic_ops.BallparkRule.ByDatum true => true | _ => false

def METHOD_GEOCENTRIC_TRANSLATIONS {α : Type} [Num α] : Int :=
  (1031 : Int)

def METHOD_GEOGRAPHIC2D_OFFSETS {α : Type} [Num α] : Int :=
  (9619 : Int)

def METHOD_GEOGRAPHIC3D_OFFSETS {α : Type} [Num α] : Int :=
  (9660 : Int)

def METHOD_LONGITUDE_ROTATION {α : Type} [Num α] : Int :=
  (9601 : Int)

def NULL_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Null geocentric translation"

def NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

inductive NamedOperationKind where
  | Transformation
  | Conversion
  | Concatenated
  | ProjBased
deriving Inhabited, Repr, DecidableEq
def NamedOperationKind.toIdx : NamedOperationKind → Int
  | .Transformation => 0
  | .Conversion => 1
  | .Concatenated => 2
  | .ProjBased => 3

def inverse_joined_name {α : Type} [Num α] (name : String) : String := Id.run do
  let INVERSE_OF : String := "Inverse of "
  let AXIS_2D : String := "axis order change (2D)"
  let AXIS_3D : String := "axis order change (geographic3D horizontal)"
  let mut tokens : (Array String) := #[]
  let mut current : String := ""
  let mut in_string := false
  let chars := Rs.chars name
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat chars.size)) then break
    if in_string = true then
      current := current.push (Rs.idx chars index)
      if (Rs.idx chars index) = '\'' then
        in_string := false
    else
      if ((((index + (3 : Int)) < (Int.ofNat chars.size)) ∧ ((Rs.idx chars index) = ' ')) ∧ ((Rs.idx chars (index + (1 : Int))) = '+')) ∧ ((Rs.idx chars (index + (2 : Int))) = ' ') then
        let t'1 := current
        current := default
        tokens := tokens.push t'1
        index := index + (2 : Int)
      else
        if (Rs.idx chars index) = '\'' then
          in_string := true
          current := current.push (Rs.idx chars index)
        else
          current := current.push (Rs.idx chars index)
    index := index + (1 : Int)
  if ¬ (current.isEmpty = true) then
    tokens := tokens.push current
  let mut result : String := ""
  for token in tokens.reverse do
    if ¬ (result.isEmpty = true) then
      result := result ++ " + "
    match Rs.stripPrefix token (Rs.pStr INVERSE_OF) with
    | .some rest =>
      result := result ++ rest
    | _ =>
      if (token = AXIS_2D) ∨ (token = AXIS_3D) then
        result := result ++ token
      else
        result := result ++ INVERSE_OF
        result := result ++ token
  return result

def prefixed_inverse_name {α : Type} [Num α] (name : String) : String := Id.run do
  if (Rs.contains name (Rs.pStr " + ")) = true then
    return "Inverse of '" ++ name ++ "'"
  else
    match Rs.stripPrefix name (Rs.pStr "Inverse of ") with
    | .some rest =>
      let quoted := (Rs.stripPrefix rest (Rs.pChar '\'')).bind (fun (inner : String) => Rs.stripSuffix inner (Rs.pChar '\''))
      return quoted.getD rest
    | _ =>
      return "Inverse of " ++ name

def transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from " ++ source ++ " to " ++ target

end Gen.iso19111.geodetic_ops

end ProjModel
