-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projdb.Held where
deriving Inhabited, Repr, DecidableEq

def Gen.projdb.MMAP_SIZE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (30 : Int)

def Gen.projdb.OBJECTS_OF_ALIAS {α : Type} [Num α] : String :=
  "SELECT table_name, auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1"

def Gen.projdb.OFFICIAL_ALIAS {α : Type} [Num α] : String :=
  "SELECT auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1 AND table_name = ?2 AND source IN ('EPSG', 'PROJ')"

def Gen.projdb.STATEMENT_CACHE {α : Type} [Num α] : Int :=
  (64 : Int)

structure Gen.projdb.Session where
  depth : Int
  primary : (Option Unit)
  spares : (Array Unit)
deriving Inhabited, Repr, DecidableEq

def Gen.projdb.Session.new {α : Type} [Num α] : Gen.projdb.Session :=
  ({ depth := (0 : Int), primary := none, spares := #[] } : Gen.projdb.Session)

structure Gen.projdb.SessionGuard where
deriving Inhabited, Repr, DecidableEq

end ProjModel
