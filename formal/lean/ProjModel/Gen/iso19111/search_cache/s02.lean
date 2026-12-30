-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.search_cache.s00
import ProjModel.Gen.iso19111.search_cache.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.search_cache.State (α : Type) where
  crs : (Array ((String × String) × (Gen.iso19111.model.Crs α)))
  rows : (Array (String × (Array ((Array String) × (Array (Array (Gen.iso19111.factory.Cell α)))))))
  row_bytes : Int
deriving Inhabited

structure Gen.iso19111.search_cache.SearchCache (α : Type) where
  searching : Int
  generation : Int
  state : (Gen.iso19111.search_cache.State α)
  hits : Int
deriving Inhabited

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.begin {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : (Gen.iso19111.search_cache.SearchCache α) := Id.run do
  let mut out := self
  out := ({ out with searching := self.searching + (1 : Int) } : (Gen.iso19111.search_cache.SearchCache α))
  return out

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.active {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Bool := Id.run do
  if (Gen.iso19111.search_cache.OFF (α := α) : Bool) = true then
    return false
  return decide (self.searching > (0 : Int))

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.state' {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : (Gen.iso19111.search_cache.State α) :=
  (.ok self.state : Except Unit _).toOption.getD default

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.crs {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (key : (String × String)) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  if ¬ ((Gen.iso19111.search_cache.SearchCache.active (α := α) self) = true) then
    return none
  let crs := Option.map (fun ((_, crs) : ((String × String) × (Gen.iso19111.model.Crs α))) => crs) ((Gen.iso19111.search_cache.SearchCache.state' (α := α) self).crs.find? (fun ((known, _) : ((String × String) × (Gen.iso19111.model.Crs α))) => decide (known = key)))
  if crs.isSome = true then
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_crs {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (key : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.search_cache.SearchCache α) :=
  self

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.ticket {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Gen.iso19111.search_cache.Ticket :=
  (let generation := self.generation; Gen.iso19111.search_cache.Ticket.mk (if (Gen.iso19111.search_cache.SearchCache.active (α := α) self) then some generation else none))

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.clear {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : (Gen.iso19111.search_cache.SearchCache α) := Id.run do
  let mut out := self
  out := ({ out with generation := Rs.wrapU 64 (self.generation + (1 : Int)) } : (Gen.iso19111.search_cache.SearchCache α))
  out := ({ out with state := (default : (Gen.iso19111.search_cache.State α)) } : (Gen.iso19111.search_cache.SearchCache α))
  return out

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.rows {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (sql : String) (params : (Array String)) : (Option (Array (Array (Gen.iso19111.factory.Cell α)))) := do
  if ¬ ((Gen.iso19111.search_cache.SearchCache.active (α := α) self) = true) then
    return (← none)
  let t'1 ← Rs.mapGet (Gen.iso19111.search_cache.SearchCache.state' (α := α) self).rows sql
  let rows := Rs.mapGet t'1 params
  if rows.isSome = true then
    pure ()
  rows

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_rows {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (sql : String) (params : (Array String)) (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) : (Gen.iso19111.search_cache.SearchCache α) :=
  self

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.end' {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : (Gen.iso19111.search_cache.SearchCache α) := Id.run do
  let before := self.searching
  let mut out := self
  out := ({ out with searching := Rs.wrapU 64 (before - (1 : Int)) } : (Gen.iso19111.search_cache.SearchCache α))
  if before = (1 : Int) then
    return Gen.iso19111.search_cache.SearchCache.clear (α := α) out
  return out

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_crs_written {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (key : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.search_cache.SearchCache α) := Id.run do
  let some generation := ticket.f0
    | return self
  if self.generation ≠ generation then
    return self
  let mut state := Gen.iso19111.search_cache.SearchCache.state' (α := α) self
  if (Int.ofNat state.crs.size) ≥ (Gen.iso19111.search_cache.CRS_CAPACITY (α := α) : Int) then
    let t'2 := (0 : Int)
    let t'3 := Rs.idx state.crs t'2
    state := ({ state with crs := state.crs.eraseIdxIfInBounds t'2.toNat } : (Gen.iso19111.search_cache.State α))
  state := ({ state with crs := state.crs.push (key, crs) } : (Gen.iso19111.search_cache.State α))
  let mut out := self
  out := ({ out with state := state } : (Gen.iso19111.search_cache.SearchCache α))
  return out

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_rows_written {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (sql : String) (params : (Array String)) (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) : (Gen.iso19111.search_cache.SearchCache α) := Id.run do
  let some generation := ticket.f0
    | return self
  if (Int.ofNat rows.size) > (Gen.iso19111.search_cache.MAX_ROWS (α := α) : Int) then
    return self
  let size := ((Gen.iso19111.search_cache.size_of_rows (α := α)) rows) + (Rs.sumI (params.map (fun (x__ : String) => Rs.slen x__)))
  let mut state := Gen.iso19111.search_cache.SearchCache.state' (α := α) self
  if (self.generation ≠ generation) ∨ ((state.row_bytes + size) > (Gen.iso19111.search_cache.ROW_BUDGET (α := α) : Int)) then
    return self
  state := ({ state with row_bytes := state.row_bytes + size } : (Gen.iso19111.search_cache.State α))
  let mut t'2 : (Array ((Array String) × (Array (Array (Gen.iso19111.factory.Cell α))))) := default
  match Rs.mapGet state.rows sql with
  | some by_params =>
    t'2 := by_params
  | none =>
    state := ({ state with row_bytes := state.row_bytes + (Rs.slen sql) } : (Gen.iso19111.search_cache.State α))
    t'2 := #[]
  let mut by_params := t'2
  let t'3 := Rs.mapGet by_params params
  by_params := Rs.mapPut none by_params params rows
  let t'4 := Rs.mapGet state.rows sql
  state := ({ state with rows := Rs.mapPut none state.rows sql by_params } : (Gen.iso19111.search_cache.State α))
  let mut out := self
  out := ({ out with state := state } : (Gen.iso19111.search_cache.SearchCache α))
  return out

end ProjModel
