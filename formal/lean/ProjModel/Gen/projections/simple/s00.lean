-- Written by formal/extract from src/projections/simple.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.simple.Cc where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.simple.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Gen.projections.simple.Collg where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.simple.ONEEPS {α : Type} [Num α] : α :=
  (1.0000001 : α)

structure Gen.projections.simple.Comill where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Crast where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Eck1 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Eck2 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Eck4 where
  over : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Eck5 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.EckFamily (α : Type) where
  cx : α
  cy : α
  a : α
  b : α
deriving Inhabited

structure Gen.projections.simple.Fahey where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.FoucS (α : Type) where
  n : α
  n1 : α
deriving Inhabited

structure Gen.projections.simple.Gall where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Mill where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Tcc where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Tcea (α : Type) where
  k0 : α
  phi0 : α
deriving Inhabited

structure Gen.projections.simple.Wag2 where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.simple.Wag3 (α : Type) where
  cx : α
deriving Inhabited

structure Gen.projections.simple.Wink1 (α : Type) where
  cosphi1 : α
deriving Inhabited

@[nospecialize] def Gen.projections.simple.LAT_PAIR {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2"]

@[nospecialize] def Gen.projections.simple.LAT_TS {α : Type} [Num α] : (Array String) :=
  #["lat_ts"]

@[nospecialize] def Gen.projections.simple.NONE {α : Type} [Num α] : (Array String) :=
  #[]

@[nospecialize] def Gen.projections.simple.N_KEY {α : Type} [Num α] : (Array String) :=
  #["n"]

@[nospecialize] def Gen.projections.simple.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "fouc_s" =>
    t'1 := (Gen.projections.simple.N_KEY (α := α) : (Array String))
  | "wag3" | "wink1" =>
    t'1 := (Gen.projections.simple.LAT_TS (α := α) : (Array String))
  | "mill" | "gall" | "eck1" | "eck2" | "eck3" | "eck4" | "eck5" | "putp1" | "wag6" | "kav7" | "cc" | "tcc" | "tcea" | "crast" | "fahey" | "comill" | "wag2" =>
    t'1 := (Gen.projections.simple.NONE (α := α) : (Array String))
  | "collg" =>
    t'1 := (Gen.projections.simple.LAT_PAIR (α := α) : (Array String))
  | _ =>
    return none
  return some t'1

end ProjModel
