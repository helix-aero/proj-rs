-- Written by formal/extract from src/projdb.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb.PROJ_PAGES {α : Type} [Num α] : (Array Int) :=
  (Rs.World.files "data/proj.pages").getD #[]

@[nospecialize] def Gen.projdb.OBJECTS_OF_ALIAS {α : Type} [Num α] : String :=
  "SELECT table_name, auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1"

@[nospecialize] def Gen.projdb.OFFICIAL_ALIAS {α : Type} [Num α] : String :=
  "SELECT auth_name, code FROM alias_name WHERE alt_name = ?1 COLLATE NOCASE AND alt_name = ?1 AND table_name = ?2 AND source IN ('EPSG', 'PROJ')"

structure Gen.projdb.SessionGuard where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projdb.session {α : Type} [Num α] : Gen.projdb.SessionGuard :=
  Gen.projdb.SessionGuard.mk

@[nospecialize] def Gen.projdb.HELD {α : Type} [Num α] : Bool :=
  false

structure Gen.projdb.Held where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projdb.Held.drop {α : Type} [Num α] (self : Gen.projdb.Held) : Bool :=
  false

@[nospecialize] def Gen.projdb.Held.set {α : Type} [Num α] : (Gen.projdb.Held × Bool) :=
  (Gen.projdb.Held.mk, true)

@[nospecialize] def Gen.projdb.MMAP_SIZE {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (30 : Int)

@[nospecialize] def Gen.projdb.STATEMENT_CACHE {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.projdb.SessionGuard.drop {α : Type} [Num α] (self : Gen.projdb.SessionGuard) : Gen.projdb.SessionGuard := Id.run do
  let mut self := self
  return self

end ProjModel
