-- Written by formal/extract from src/api/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.context.s00
import ProjModel.Gen.context.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.context.ContextBuilder where
  legacy : Gen.context.Context
  hermetic : Bool
  network : Bool
  endpoint : (Option String)
  search_paths : (Array String)
  user_directory : (Option String)
  cache : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.api.context.Context.builder {α : Type} [Num α] : Gen.api.context.ContextBuilder :=
  ({ legacy := Gen.context.Context.new (α := α), hermetic := false, network := false, endpoint := none, search_paths := #[], user_directory := none, cache := false } : Gen.api.context.ContextBuilder)

@[nospecialize] def Gen.api.context.ContextBuilder.cache' {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) (cache : Gen.api.context.Cache) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with cache := decide (cache = Gen.api.context.Cache.Enabled) } : Gen.api.context.ContextBuilder)
  return self

@[nospecialize] def Gen.api.context.ContextBuilder.endpoint' {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) (endpoint : String) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with endpoint := some endpoint } : Gen.api.context.ContextBuilder)
  return self

@[nospecialize] def Gen.api.context.ContextBuilder.hermetic' {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with hermetic := true } : Gen.api.context.ContextBuilder)
  return self

@[nospecialize] def Gen.api.context.ContextBuilder.network' {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) (network : Gen.api.context.Network) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with network := decide (network = Gen.api.context.Network.Enabled) } : Gen.api.context.ContextBuilder)
  return self

@[nospecialize] def Gen.api.context.ContextBuilder.search_path {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) (path : String) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with search_paths := self.search_paths.push path } : Gen.api.context.ContextBuilder)
  return self

@[nospecialize] def Gen.api.context.ContextBuilder.user_directory' {α : Type} [Num α] (self : Gen.api.context.ContextBuilder) (path : String) : Gen.api.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with user_directory := some path } : Gen.api.context.ContextBuilder)
  return self

end ProjModel
