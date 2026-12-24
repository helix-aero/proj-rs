-- Written by formal/extract from src/iso19111/insert.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.insert.CodeForm where
  | Numeric
  | FromName
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.insert.CodeForm.toIdx : Gen.iso19111.insert.CodeForm → Int
  | .Numeric => 0
  | .FromName => 1

inductive Gen.iso19111.insert.ComponentCodes where
  | Numeric
  | FromParentCode
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.insert.ComponentCodes.toIdx : Gen.iso19111.insert.ComponentCodes → Int
  | .Numeric => 0
  | .FromParentCode => 1

def Gen.iso19111.insert.SESSION_SAVEPOINT {α : Type} [Num α] : String :=
  "proj_insert_session"

def Gen.iso19111.insert.atoi {α : Type} [Num α] (text : String) : Int :=
  (let text'1 := Rs.trimStart text; let (negative, digits) := match Rs.stripPrefix text'1 (Rs.pChar '-') with | .some rest => (true, rest) | .none => (false, (Rs.stripPrefix text'1 (Rs.pChar '+')).getD text'1); let value := (Rs.takeWhileA (fun (x__ : Int) => Rs.isDigit x__) (Rs.bytes digits)).foldl (fun (value : Int) (digit : Int) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * (10 : Int)))) + (digit - (48 : Int))))) (0 : Int); if negative = true then (-value) else value)

def Gen.iso19111.insert.identifiers_of {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Array Gen.iso19111.model.Identifier) :=
  match object with | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid => Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian => Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian | Gen.iso19111.factory.AuthorityObject.Datum datum => Gen.iso19111.model.Datum.identifiers (α := α) datum | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble => Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble | _ => #[]

def Gen.iso19111.insert.in_list {α : Type} [Num α] (count : Int) : String :=
  "auth_name IN (" ++ (Rs.join (Array.replicate (Int.toNat count) "?") ",") ++ ")"

def Gen.iso19111.insert.object_type {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : Gen.iso19111.factory.ObjectType :=
  match object with | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ => Gen.iso19111.factory.ObjectType.Ellipsoid | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ => Gen.iso19111.factory.ObjectType.PrimeMeridian | Gen.iso19111.factory.AuthorityObject.DatumEnsemble _ => Gen.iso19111.factory.ObjectType.DatumEnsemble | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) => Gen.iso19111.factory.ObjectType.VerticalReferenceFrame | _ => Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame

def Gen.iso19111.insert.quote {α : Type} [Num α] (text : String) : String :=
  Rs.replace text (Rs.pChar '\'') "''"

def Gen.iso19111.insert.optional {α : Type} [Num α] (text : (Option String)) : String :=
  match text with | .some text'1 => "'" ++ ((Gen.iso19111.insert.quote (α := α)) text'1) ++ "'" | .none => "NULL"

def Gen.iso19111.insert.same_system {α : Type} [Num α] (candidate : (Gen.iso19111.model.CoordinateSystem α)) (system : (Gen.iso19111.model.CoordinateSystem α)) : Bool :=
  (let owned := fun (system'1 : (Gen.iso19111.model.CoordinateSystem α)) => Gen.iso19111.model.CoordinateSystem.axes (α := α) system'1; (decide ((Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) candidate) = (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) system))) && ((Gen.iso19111.equiv.directions_and_units (α := α)) (owned candidate) (owned system)))

def Gen.iso19111.insert.unsupported {α : Type} [Num α] (what : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("cannot insert " ++ what ++ " into a database")

def Gen.iso19111.insert.suggested_table {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut t'1 : String := default
  match object with
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ =>
    t'1 := "prime_meridian"
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ =>
    t'1 := "ellipsoid"
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic _) =>
    t'1 := "geodetic_datum"
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) =>
    t'1 := "vertical_datum"
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
    match Rs.getO (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble) 0 with
    | .some (Gen.iso19111.model.Datum.Geodetic _) =>
      t'1 := "geodetic_datum"
    | _ =>
      t'1 := "vertical_datum"
  | Gen.iso19111.factory.AuthorityObject.Crs _ =>
    t'1 := "crs_view"
  | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion _) =>
    t'1 := "conversion"
  | _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "a code suggestion for this object")
  return t'1

def Gen.iso19111.insert.unit_database_type {α : Type} [Num α] (kind : Gen.iso19111.model.UnitKind) : (Option String) :=
  match kind with | Gen.iso19111.model.UnitKind.Linear => some "length" | Gen.iso19111.model.UnitKind.Angular => some "angle" | Gen.iso19111.model.UnitKind.Scale => some "scale" | Gen.iso19111.model.UnitKind.Time => some "time" | Gen.iso19111.model.UnitKind.Parametric => some "parametric" | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown => none

end ProjModel
