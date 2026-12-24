-- Written by formal/extract from src/log_channel.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.log_channel

structure LogSink where
  owner : Int
  write : (Int → String → Unit)
deriving Inhabited

def LogSink.new {α : Type} [Num α] (owner : Int) (write : (Int → String → Unit)) : Gen.log_channel.LogSink :=
  ({ owner := owner, write := write } : Gen.log_channel.LogSink)

def LogSink.owner' {α : Type} [Num α] (self : Gen.log_channel.LogSink) : Int :=
  self.owner

end Gen.log_channel

end ProjModel
