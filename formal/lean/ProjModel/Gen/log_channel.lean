-- Written by formal/extract from src/log_channel.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.log_channel.LogSink where
  owner : Int
  write : (Int → String → Unit)
deriving Inhabited

@[nospecialize] def Gen.log_channel.SINK {α : Type} [Num α] : (Option Gen.log_channel.LogSink) :=
  none

@[nospecialize] def Gen.log_channel.log_sink {α : Type} [Num α] : (Option Gen.log_channel.LogSink) :=
  (Gen.log_channel.SINK (α := α) : (Option Gen.log_channel.LogSink))

@[nospecialize] def Gen.log_channel.log_error {α : Type} [Num α] (message : String) : Unit := Id.run do
  match Gen.log_channel.log_sink (α := α) with
  | some sink =>
    pure ()
  | _ =>
    pure ()
  return ()

@[nospecialize] def Gen.log_channel.muted {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

@[nospecialize] def Gen.log_channel.LogSink.new {α : Type} [Num α] (owner : Int) (write : (Int → String → Unit)) : Gen.log_channel.LogSink :=
  ({ owner := owner, write := write } : Gen.log_channel.LogSink)

@[nospecialize] def Gen.log_channel.LogSink.owner' {α : Type} [Num α] (self : Gen.log_channel.LogSink) : Int :=
  self.owner

structure Gen.log_channel.Restore where
  f0 : (Option Gen.log_channel.LogSink)
deriving Inhabited

@[nospecialize] def Gen.log_channel.replace_log_sink {α : Type} [Num α] (sink : (Option Gen.log_channel.LogSink)) : (Option Gen.log_channel.LogSink) :=
  none

@[nospecialize] def Gen.log_channel.Restore.drop {α : Type} [Num α] (self : Gen.log_channel.Restore) : Gen.log_channel.Restore := Id.run do
  let mut self := self
  return self

end ProjModel
