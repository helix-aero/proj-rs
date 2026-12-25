-- Written by formal/extract from src/api/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.context.s00
import ProjModel.Gen.context.s01
import ProjModel.Gen.network.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.context.Context (α : Type) where
  legacy : Gen.context.Context
  net : (Gen.network.GridContext α)
deriving Inhabited

@[nospecialize] def Gen.api.context.Context.cache {α : Type} [Num α] (self : (Gen.api.context.Context α)) : Gen.api.context.Cache :=
  if (Gen.network.GridContext.chunk_cache (α := α) self.net).isSome = true then Gen.api.context.Cache.Enabled else Gen.api.context.Cache.Disabled

@[nospecialize] def Gen.api.context.Context.endpoint {α : Type} [Num α] (self : (Gen.api.context.Context α)) : String :=
  self.net.endpoint

@[nospecialize] def Gen.api.context.Context.network {α : Type} [Num α] (self : (Gen.api.context.Context α)) : Gen.api.context.Network :=
  if self.net.enabled = true then Gen.api.context.Network.Enabled else Gen.api.context.Network.Disabled

@[nospecialize] def Gen.api.context.Context.search_paths {α : Type} [Num α] (self : (Gen.api.context.Context α)) : (Array String) :=
  Gen.network.GridContext.added_search_paths (α := α) self.net

@[nospecialize] def Gen.api.context.Context.user_directory {α : Type} [Num α] (self : (Gen.api.context.Context α)) : String :=
  Gen.network.GridContext.cache_directory (α := α) self.net

end ProjModel
