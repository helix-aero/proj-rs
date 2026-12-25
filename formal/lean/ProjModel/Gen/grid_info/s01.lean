-- Written by formal/extract from src/grid_info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.iso19111.factory.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.grid_info.GridInfoCache where
  entries : (Array (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup))
  invalidations : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.grid_info.GridInfoCache.lock {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) : (Array (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) :=
  (.ok self.entries : Except Unit _).toOption.getD default

@[nospecialize] def Gen.grid_info.GridInfoCache.get {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (key : Gen.grid_info.GridKey) : (Option Gen.iso19111.factory.GridLookup) := do
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  let t'1 ← (entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = key))).map Int.ofNat
  let at' := t'1
  if (Gen.grid_info.records_untouched (α := α)) = true then
    return (← some (Rs.idx entries at').2)
  let t'2 := at'
  let t'3 := Rs.idx entries t'2
  entries := entries.eraseIdxIfInBounds t'2.toNat
  let entry := t'3
  let found := entry.2
  entries := entries.push entry
  some found

@[nospecialize] def Gen.grid_info.GridInfoCache.insert {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (ticket : Gen.grid_info.LookupTicket) (key : Gen.grid_info.GridKey) (lookup : Gen.iso19111.factory.GridLookup) : Unit := Id.run do
  if (Gen.grid_info.records_untouched (α := α)) = true then
    return ()
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  if self.invalidations ≠ ticket.f0 then
    return ()
  match (entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = key))).map Int.ofNat with
  | some at' =>
    let t'1 := at'
    let t'2 := Rs.idx entries t'1
    entries := entries.eraseIdxIfInBounds t'1.toNat
    entries := entries.push (key, lookup)
    return ()
  | _ =>
    pure ()
  entries := entries.push (key, lookup)
  if (Int.ofNat entries.size) > ((Gen.grid_info.MAX_SIZE (α := α) : Int) + (Gen.grid_info.ELASTICITY (α := α) : Int)) then
    let excess := (Int.ofNat entries.size) - (Gen.grid_info.MAX_SIZE (α := α) : Int)
    let t'3 := Rs.slice entries 0 excess
    entries := Rs.slice entries 0 0 ++ Rs.slice entries excess (Int.ofNat entries.size)
  return ()

@[nospecialize] def Gen.grid_info.GridInfoCache.ticket {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) : Gen.grid_info.LookupTicket :=
  Gen.grid_info.LookupTicket.mk self.invalidations

@[nospecialize] def Gen.grid_info.GridInfoCache.invalidate {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (name : String) : Unit := Id.run do
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  entries := entries.filter (fun ((key, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (key.name ≠ name))
  return ()

end ProjModel
