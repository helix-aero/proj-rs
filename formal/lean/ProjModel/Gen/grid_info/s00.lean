-- Written by formal/extract from src/grid_info.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.grid_info.GridKey where
  name : String
  network : Bool
  known : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.grid_info.SUSPENDED {α : Type} [Num α] : Int :=
  (0 : Int)

@[nospecialize] def Gen.grid_info.network_suspended {α : Type} [Num α] : Bool :=
  decide ((Gen.grid_info.SUSPENDED (α := α) : Int) > (0 : Int))

@[nospecialize] def Gen.grid_info.UNTOUCHED {α : Type} [Num α] : Int :=
  (0 : Int)

@[nospecialize] def Gen.grid_info.records_untouched {α : Type} [Num α] : Bool :=
  decide ((Gen.grid_info.UNTOUCHED (α := α) : Int) > (0 : Int))

@[nospecialize] def Gen.grid_info.ELASTICITY {α : Type} [Num α] : Int :=
  (10 : Int)

structure Gen.grid_info.LookupTicket where
  f0 : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.grid_info.MAX_SIZE {α : Type} [Num α] : Int :=
  (128 : Int)

@[nospecialize] def Gen.grid_info.with_network_off {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

@[nospecialize] def Gen.grid_info.with_records_untouched {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

end ProjModel
