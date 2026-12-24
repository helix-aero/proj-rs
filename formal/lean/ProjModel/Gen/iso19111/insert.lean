-- Written by formal/extract from src/iso19111/insert.rs. Do not edit.
import ProjModel.Base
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

def in_list {α : Type} [Num α] (count : Int) : String :=
  "auth_name IN ({})"

def optional {α : Type} [Num α] (text : (Option String)) : String :=
  match text with | .some text => "'{}'" | .none => "NULL"

def unit_database_type {α : Type} [Num α] (kind : Gen.iso19111.model.UnitKind) : (Option String) :=
  match kind with | Gen.iso19111.model.UnitKind.Linear => some "length" | Gen.iso19111.model.UnitKind.Angular => some "angle" | Gen.iso19111.model.UnitKind.Scale => some "scale" | Gen.iso19111.model.UnitKind.Time => some "time" | Gen.iso19111.model.UnitKind.Parametric => some "parametric" | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown => none

def unsupported {α : Type} [Num α] (what : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format "cannot insert {what} into a database"

end Gen.iso19111.insert

end ProjModel
