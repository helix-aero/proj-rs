-- Written by formal/extract from src/bin/invproj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.proj_cli.s17
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.invproj_main.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let (t'1, t'2, t'3, t'4) := Gen.bin.proj_cli.run (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream in_stream
  out_stream := t'2
  err_stream := t'3
  in_stream := t'4
  return (t'1, out_stream, err_stream, in_stream)

end ProjModel
