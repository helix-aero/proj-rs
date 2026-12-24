-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projdb

structure Held where
deriving Inhabited, Repr, DecidableEq

def MMAP_SIZE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (30 : Int)

def OBJECTS_OF_ALIAS {α : Type} [Num α] : String :=
  "SELECT table_name, auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1"

def OFFICIAL_ALIAS {α : Type} [Num α] : String :=
  "SELECT auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1 AND table_name = ?2 AND source IN ('EPSG', 'PROJ')"

def STATEMENT_CACHE {α : Type} [Num α] : Int :=
  (64 : Int)

structure SessionGuard where
deriving Inhabited, Repr, DecidableEq

end Gen.projdb

end ProjModel
