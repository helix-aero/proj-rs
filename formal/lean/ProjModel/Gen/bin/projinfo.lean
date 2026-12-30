-- Written by formal/extract from src/bin/projinfo.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projinfo

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.projinfo.run_with {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  let arguments := args.map (fun (x__ : String) => x__)
  let report := (Gen.projinfo.run (α := α)) arguments
  if True then
    for warning in report.warning_bytes do
      let t'3 := Gen.outside.Sink.write_all (α := α) err_stream warning
      match t'3 with
      | .ok t'2 =>
        err_stream := t'2
      | .error _ => pure ()
      let t'6 := Gen.outside.Sink.write_all (α := α) err_stream #[(10 : Int)]
      match t'6 with
      | .ok t'5 =>
        err_stream := t'5
      | .error _ => pure ()
  if ¬ (report.output.isEmpty = true) then
    let t'8 := Gen.outside.Sink.print (α := α) out_stream (report.output ++ "\n")
    out_stream := t'8
  for error in report.errors do
    let t'10 := Gen.outside.Sink.print (α := α) err_stream (error ++ "\n")
    err_stream := t'10
  match report.status with
  | Gen.projinfo.Status.Success =>
    return ((0 : Int), out_stream, err_stream)
  | Gen.projinfo.Status.Failure =>
    return ((1 : Int), out_stream, err_stream)

@[nospecialize] def Gen.bin.projinfo.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let (t'1, t'2, t'3) := Gen.bin.projinfo.run_with (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream
  out_stream := t'2
  err_stream := t'3
  return (t'1, out_stream, err_stream)

end ProjModel
