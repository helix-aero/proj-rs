-- Written by formal/extract from src/iso19111/insert.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.insert

inductive CodeForm where
  | Numeric
  | FromName
deriving Inhabited, Repr, DecidableEq
def CodeForm.toIdx : CodeForm → Int
  | .Numeric => 0
  | .FromName => 1

inductive ComponentCodes where
  | Numeric
  | FromParentCode
deriving Inhabited, Repr, DecidableEq
def ComponentCodes.toIdx : ComponentCodes → Int
  | .Numeric => 0
  | .FromParentCode => 1

def SESSION_SAVEPOINT {α : Type} [Num α] : String :=
  "proj_insert_session"

def atoi {α : Type} [Num α] (text : String) : Int :=
  (let text := Rs.trimStart text; let (negative, digits) := match Rs.stripPrefix text (Rs.pChar '-') with | .some rest => (true, rest) | .none => (false, (Rs.stripPrefix text (Rs.pChar '+')).getD text); let value := (Rs.takeWhileA (fun (x__ : Int) => Rs.isDigit x__) (Rs.bytes digits)).foldl (fun (value : Int) (digit : Int) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * (10 : Int)))) + (digit - (48 : Int))))) (0 : Int); if negative = true then (-value) else value)

def in_list {α : Type} [Num α] (count : Int) : String :=
  "auth_name IN (" ++ (Rs.join (Array.replicate (Int.toNat count) "?") ",") ++ ")"

def quote {α : Type} [Num α] (text : String) : String :=
  Rs.replace text (Rs.pChar '\'') "''"

def optional {α : Type} [Num α] (text : (Option String)) : String :=
  match text with | .some text => "'" ++ ((Gen.iso19111.insert.quote (α := α)) text) ++ "'" | .none => "NULL"

def unit_database_type {α : Type} [Num α] (kind : Gen.iso19111.model.UnitKind) : (Option String) :=
  match kind with | Gen.iso19111.model.UnitKind.Linear => some "length" | Gen.iso19111.model.UnitKind.Angular => some "angle" | Gen.iso19111.model.UnitKind.Scale => some "scale" | Gen.iso19111.model.UnitKind.Time => some "time" | Gen.iso19111.model.UnitKind.Parametric => some "parametric" | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown => none

def unsupported {α : Type} [Num α] (what : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("cannot insert " ++ what ++ " into a database")

end Gen.iso19111.insert

end ProjModel
