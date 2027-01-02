-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.geodetic_ops.NamedOperationKind where
  | Transformation
  | Conversion
  | Concatenated
  | ProjBased
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.geodetic_ops.NamedOperationKind.toIdx : Gen.iso19111.geodetic_ops.NamedOperationKind → Int
  | .Transformation => 0
  | .Conversion => 1
  | .Concatenated => 2
  | .ProjBased => 3

@[nospecialize] def Gen.iso19111.geodetic_ops.BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

@[nospecialize] def Gen.iso19111.geodetic_ops.BALLPARK_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Ballpark geographic offset"

@[nospecialize] def Gen.iso19111.geodetic_ops.NULL_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Null geocentric translation"

@[nospecialize] def Gen.iso19111.geodetic_ops.NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

@[nospecialize] def Gen.iso19111.geodetic_ops.inverse_joined_name {α : Type} [Num α] (name : String) : String := Id.run do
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
    | some rest =>
      result := result ++ rest
    | _ =>
      if (token = AXIS_2D) ∨ (token = AXIS_3D) then
        result := result ++ token
      else
        result := result ++ INVERSE_OF
        result := result ++ token
  return result

@[nospecialize] def Gen.iso19111.geodetic_ops.prefixed_inverse_name {α : Type} [Num α] (name : String) : String :=
  (let quoted := ((Rs.stripPrefix name (Rs.pStr "Inverse of '")).bind (fun (rest : String) => Rs.stripSuffix rest (Rs.pChar '\''))).filter (fun (inner : String) => !(Rs.contains inner (Rs.pStr "' + "))); match quoted with | some forward => forward | _ => (if (Rs.contains name (Rs.pStr " + ")) = true then ("Inverse of '" ++ name ++ "'") else (match Rs.stripPrefix name (Rs.pStr "Inverse of ") with | some forward => forward | _ => "Inverse of " ++ name)))

inductive Gen.iso19111.geodetic_ops.BallparkRule where
  | ByDatum (same_datum : Bool)
  | Forced
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.geodetic_ops.BallparkRule.same_datum {α : Type} [Num α] (self : Gen.iso19111.geodetic_ops.BallparkRule) : Bool :=
  match self with | Gen.iso19111.geodetic_ops.BallparkRule.ByDatum true => true | _ => false

@[nospecialize] def Gen.iso19111.geodetic_ops.METHOD_GEOCENTRIC_TRANSLATIONS {α : Type} [Num α] : Int :=
  (1031 : Int)

@[nospecialize] def Gen.iso19111.geodetic_ops.transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from " ++ source ++ " to " ++ target

@[nospecialize] def Gen.iso19111.geodetic_ops.METHOD_GEOGRAPHIC2D_OFFSETS {α : Type} [Num α] : Int :=
  (9619 : Int)

@[nospecialize] def Gen.iso19111.geodetic_ops.METHOD_GEOGRAPHIC3D_OFFSETS {α : Type} [Num α] : Int :=
  (9660 : Int)

@[nospecialize] def Gen.iso19111.geodetic_ops.METHOD_LONGITUDE_ROTATION {α : Type} [Num α] : Int :=
  (9601 : Int)

end ProjModel
