-- Written by formal/extract from src/context.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s00
import ProjModel.Gen.iso19111.json.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.context.Settings where
  database : Gen.context.DatabaseSource
  auxiliary : (Array String)
  sqlite_vfs : (Option String)
  init_rules : Gen.iso19111.json.InitRules
deriving Inhabited, Repr, DecidableEq

structure Gen.context.Context where
  settings : Gen.context.Settings
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.context.Context.database_path {α : Type} [Num α] (self : Gen.context.Context) : (Option String) :=
  match self.settings.database with | Gen.context.DatabaseSource.Embedded => none | Gen.context.DatabaseSource.File path => some path

@[nospecialize] def Gen.context.Context.sqlite_vfs_name {α : Type} [Num α] (self : Gen.context.Context) : (Option String) :=
  self.settings.sqlite_vfs

@[nospecialize] def Gen.context.Settings.BUILT_IN {α : Type} [Num α] : Gen.context.Settings :=
  ({ database := Gen.context.DatabaseSource.Embedded, auxiliary := #[], sqlite_vfs := none, init_rules := Gen.iso19111.json.InitRules.Iso19111 } : Gen.context.Settings)

@[nospecialize] def Gen.context.DEFAULT {α : Type} [Num α] : Gen.context.Settings :=
  (Gen.context.Settings.BUILT_IN (α := α) : Gen.context.Settings)

@[nospecialize] def Gen.context.default_settings {α : Type} [Num α] : Gen.context.Settings :=
  (.ok (Gen.context.DEFAULT (α := α) : Gen.context.Settings) : Except Unit _).toOption.getD default

@[nospecialize] def Gen.context.Context.new {α : Type} [Num α] : Gen.context.Context :=
  ({ settings := Gen.context.default_settings (α := α) } : Gen.context.Context)

@[nospecialize] def Gen.context.Context.default_init_rules {α : Type} [Num α] : Gen.iso19111.json.InitRules :=
  (Gen.context.default_settings (α := α)).init_rules

@[nospecialize] def Gen.context.Context.auxiliary_database_paths {α : Type} [Num α] (self : Gen.context.Context) : (Array String) :=
  self.settings.auxiliary

structure Gen.context.ContextBuilder where
  settings : Gen.context.Settings
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.context.Context.builder {α : Type} [Num α] : Gen.context.ContextBuilder :=
  ({ settings := Gen.context.default_settings (α := α) } : Gen.context.ContextBuilder)

@[nospecialize] def Gen.context.Context.database_source {α : Type} [Num α] (self : Gen.context.Context) : Gen.context.DatabaseSource :=
  self.settings.database

@[nospecialize] def Gen.context.Context.default' {α : Type} [Num α] : Gen.context.Context :=
  Gen.context.Context.new (α := α)

@[nospecialize] def Gen.context.Context.default_database {α : Type} [Num α] : Gen.context.DatabaseSource :=
  (Gen.context.default_settings (α := α)).database

@[nospecialize] def Gen.context.Context.init_rules {α : Type} [Num α] (self : Gen.context.Context) : Gen.iso19111.json.InitRules :=
  self.settings.init_rules

@[nospecialize] def Gen.context.Context.set_auxiliary_database_paths {α : Type} [Num α] (self : Gen.context.Context) (paths : (Array String)) : Gen.context.Context := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with auxiliary := paths } : Gen.context.Settings) } : Gen.context.Context)
  return self

@[nospecialize] def Gen.context.Context.set_database {α : Type} [Num α] (self : Gen.context.Context) (source : Gen.context.DatabaseSource) : Gen.context.Context := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with database := source } : Gen.context.Settings) } : Gen.context.Context)
  return self

@[nospecialize] def Gen.context.update_default {α : Type} [Num α] (change : (Gen.context.Settings → Gen.context.Settings)) : Gen.context.Settings :=
  (let settings := (.ok (Gen.context.DEFAULT (α := α) : Gen.context.Settings) : Except Unit _).toOption.getD default; change settings)

@[nospecialize] def Gen.context.Context.set_default_database {α : Type} [Num α] (source : Gen.context.DatabaseSource) : Gen.context.Settings :=
  (Gen.context.update_default (α := α)) (fun (settings : Gen.context.Settings) => ({ settings with database := source } : Gen.context.Settings))

@[nospecialize] def Gen.context.Context.set_default_init_rules {α : Type} [Num α] (rules : Gen.iso19111.json.InitRules) : Gen.context.Settings :=
  (Gen.context.update_default (α := α)) (fun (settings : Gen.context.Settings) => ({ settings with init_rules := rules } : Gen.context.Settings))

@[nospecialize] def Gen.context.Context.set_default_sqlite_vfs_name {α : Type} [Num α] (name : (Option String)) : Gen.context.Settings :=
  (Gen.context.update_default (α := α)) (fun (settings : Gen.context.Settings) => ({ settings with sqlite_vfs := Option.map (fun (x__ : String) => x__) name } : Gen.context.Settings))

@[nospecialize] def Gen.context.Context.set_init_rules {α : Type} [Num α] (self : Gen.context.Context) (rules : Gen.iso19111.json.InitRules) : Gen.context.Context := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with init_rules := rules } : Gen.context.Settings) } : Gen.context.Context)
  return self

@[nospecialize] def Gen.context.Context.set_sqlite_vfs_name {α : Type} [Num α] (self : Gen.context.Context) (name : (Option String)) : Gen.context.Context := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with sqlite_vfs := Option.map (fun (x__ : String) => x__) name } : Gen.context.Settings) } : Gen.context.Context)
  return self

@[nospecialize] def Gen.context.ContextBuilder.auxiliary_database {α : Type} [Num α] (self : Gen.context.ContextBuilder) (path : String) : Gen.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with auxiliary := self.settings.auxiliary.push path } : Gen.context.Settings) } : Gen.context.ContextBuilder)
  return self

@[nospecialize] def Gen.context.ContextBuilder.build {α : Type} [Num α] (self : Gen.context.ContextBuilder) : Gen.context.Context :=
  ({ settings := self.settings } : Gen.context.Context)

@[nospecialize] def Gen.context.ContextBuilder.database {α : Type} [Num α] (self : Gen.context.ContextBuilder) (source : Gen.context.DatabaseSource) : Gen.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with database := source } : Gen.context.Settings) } : Gen.context.ContextBuilder)
  return self

@[nospecialize] def Gen.context.ContextBuilder.init_rules {α : Type} [Num α] (self : Gen.context.ContextBuilder) (rules : Gen.iso19111.json.InitRules) : Gen.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with init_rules := rules } : Gen.context.Settings) } : Gen.context.ContextBuilder)
  return self

@[nospecialize] def Gen.context.ContextBuilder.sqlite_vfs_name {α : Type} [Num α] (self : Gen.context.ContextBuilder) (name : (Option String)) : Gen.context.ContextBuilder := Id.run do
  let mut self := self
  self := ({ self with settings := ({ self.settings with sqlite_vfs := Option.map (fun (x__ : String) => x__) name } : Gen.context.Settings) } : Gen.context.ContextBuilder)
  return self

end ProjModel
