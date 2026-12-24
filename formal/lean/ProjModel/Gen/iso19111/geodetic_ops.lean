-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.Base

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

def transformation_name {α : Type} [Num α] (source : String) (target : String) : String :=
  "Transformation from {source} to {target}"

end Gen.iso19111.geodetic_ops

end ProjModel
