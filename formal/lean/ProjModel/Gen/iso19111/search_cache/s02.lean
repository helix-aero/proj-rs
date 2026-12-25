-- Written by formal/extract from src/iso19111/search_cache.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.search_cache.s00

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

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.begin {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Unit := Id.run do
  return ()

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

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_crs {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (key : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : Unit :=
  ()

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.ticket {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Gen.iso19111.search_cache.Ticket :=
  (let generation := self.generation; Gen.iso19111.search_cache.Ticket.mk (if (Gen.iso19111.search_cache.SearchCache.active (α := α) self) then some generation else none))

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.clear {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Unit := Id.run do
  return ()

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.end' {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) : Unit := Id.run do
  if self.searching = (1 : Int) then
    pure ()
  return ()

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.rows {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (sql : String) (params : (Array String)) : (Option (Array (Array (Gen.iso19111.factory.Cell α)))) := do
  if ¬ ((Gen.iso19111.search_cache.SearchCache.active (α := α) self) = true) then
    return (← none)
  let t'1 ← Rs.mapGet (Gen.iso19111.search_cache.SearchCache.state' (α := α) self).rows sql
  let rows := Rs.mapGet t'1 params
  if rows.isSome = true then
    pure ()
  rows

@[nospecialize] def Gen.iso19111.search_cache.SearchCache.store_rows {α : Type} [Num α] (self : (Gen.iso19111.search_cache.SearchCache α)) (ticket : Gen.iso19111.search_cache.Ticket) (sql : String) (params : (Array String)) (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) : Unit :=
  ()

end ProjModel
