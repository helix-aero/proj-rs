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

@[nospecialize] def Gen.grid_info.GridInfoCache.read {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (key : Gen.grid_info.GridKey) : ((Option Gen.iso19111.factory.GridLookup) × (Array (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup))) := Id.run do
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  let some at' := (entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = key))).map Int.ofNat
    | return (none, entries)
  if (Gen.grid_info.records_untouched (α := α)) = true then
    return (some (Rs.idx entries at').2, entries)
  let t'1 := at'
  let t'2 := Rs.idx entries t'1
  entries := entries.eraseIdxIfInBounds t'1.toNat
  let entry := t'2
  let found := entry.2
  entries := entries.push entry
  return (some found, entries)

@[nospecialize] def Gen.grid_info.GridInfoCache.get {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (key : Gen.grid_info.GridKey) : (Option Gen.iso19111.factory.GridLookup) :=
  (Gen.grid_info.GridInfoCache.read (α := α) self key).1

@[nospecialize] def Gen.grid_info.GridInfoCache.insert {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (ticket : Gen.grid_info.LookupTicket) (key : Gen.grid_info.GridKey) (lookup : Gen.iso19111.factory.GridLookup) : Gen.grid_info.GridInfoCache := Id.run do
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  let count := self.invalidations
  if ((Gen.grid_info.records_untouched (α := α)) = true) ∨ (count ≠ ticket.f0) then
    return ({ entries := entries, invalidations := count } : Gen.grid_info.GridInfoCache)
  match (entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = key))).map Int.ofNat with
  | some at' =>
    let t'1 := at'
    let t'2 := Rs.idx entries t'1
    entries := entries.eraseIdxIfInBounds t'1.toNat
    entries := entries.push (key, lookup)
    return ({ entries := entries, invalidations := count } : Gen.grid_info.GridInfoCache)
  | _ =>
    pure ()
  entries := entries.push (key, lookup)
  if (Int.ofNat entries.size) > ((Gen.grid_info.MAX_SIZE (α := α) : Int) + (Gen.grid_info.ELASTICITY (α := α) : Int)) then
    let excess := (Int.ofNat entries.size) - (Gen.grid_info.MAX_SIZE (α := α) : Int)
    entries := Rs.slice entries excess (Int.ofNat entries.size)
  return ({ entries := entries, invalidations := count } : Gen.grid_info.GridInfoCache)

@[nospecialize] def Gen.grid_info.GridInfoCache.ticket {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) : Gen.grid_info.LookupTicket :=
  Gen.grid_info.LookupTicket.mk self.invalidations

@[nospecialize] def Gen.grid_info.GridInfoCache.invalidate {α : Type} [Num α] (self : Gen.grid_info.GridInfoCache) (name : String) : Gen.grid_info.GridInfoCache := Id.run do
  let count := self.invalidations
  let mut entries := Gen.grid_info.GridInfoCache.lock (α := α) self
  entries := entries.filter (fun ((key, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (key.name ≠ name))
  return ({ entries := entries, invalidations := Rs.wrapU 64 (count + (1 : Int)) } : Gen.grid_info.GridInfoCache)

end ProjModel
