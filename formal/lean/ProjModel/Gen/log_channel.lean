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

@[nospecialize] def Gen.log_channel.log_error {α : Type} [Num α] (message : String) : (Option (Int × String)) :=
  Option.map (fun (sink : Gen.log_channel.LogSink) => (sink.owner, message)) (Gen.log_channel.log_sink (α := α))

@[nospecialize] def Gen.log_channel.muted {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

@[nospecialize] def Gen.log_channel.LogSink.new {α : Type} [Num α] (owner : Int) (write : (Int → String → Unit)) : Gen.log_channel.LogSink :=
  ({ owner := owner, write := write } : Gen.log_channel.LogSink)

@[nospecialize] def Gen.log_channel.LogSink.owner' {α : Type} [Num α] (self : Gen.log_channel.LogSink) : Int :=
  self.owner

@[nospecialize] def Gen.log_channel.muted_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : ((Option Gen.log_channel.LogSink) → T')) : (T' × (Option Gen.log_channel.LogSink)) :=
  (let previous := (Gen.log_channel.SINK (α := α) : (Option Gen.log_channel.LogSink)); let answer := body none; (answer, previous))

@[nospecialize] def Gen.log_channel.replace_log_sink {α : Type} [Num α] (sink : (Option Gen.log_channel.LogSink)) : (Option Gen.log_channel.LogSink) :=
  none

@[nospecialize] def Gen.log_channel.replace_log_sink_written {α : Type} [Num α] (sink : (Option Gen.log_channel.LogSink)) : ((Option Gen.log_channel.LogSink) × (Option Gen.log_channel.LogSink)) :=
  ((Gen.log_channel.SINK (α := α) : (Option Gen.log_channel.LogSink)), sink)

end ProjModel
