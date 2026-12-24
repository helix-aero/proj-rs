-- Written by formal/extract from src/log_channel.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.log_channel.LogSink where
  owner : Int
  write : (Int → String → Unit)
deriving Inhabited

def Gen.log_channel.LogSink.new {α : Type} [Num α] (owner : Int) (write : (Int → String → Unit)) : Gen.log_channel.LogSink :=
  ({ owner := owner, write := write } : Gen.log_channel.LogSink)

def Gen.log_channel.LogSink.owner' {α : Type} [Num α] (self : Gen.log_channel.LogSink) : Int :=
  self.owner

end ProjModel
