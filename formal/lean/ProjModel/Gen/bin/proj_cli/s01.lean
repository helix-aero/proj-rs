-- Written by formal/extract from src/bin/support/proj_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.lists
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.binary_out {α : Type} [Num α] (measure : (Gen.bin.proj_cli.Measure α)) : (Array Int) := Id.run do
  let (a, b) := measure.value.getD ((Num.infinity : α), (Num.infinity : α))
  let mut out := (Gen.outside.number_bytes (α := α)) a
  out := out ++ ((Gen.outside.number_bytes (α := α)) b)
  return out

@[nospecialize] def Gen.bin.proj_cli.list_switch {α : Type} [Num α] (program : String) (list : String) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut t'1 : String := default
  match Rs.getO (Rs.chars list) 0 with
  | none | some 'p' =>
    t'1 := (Gen.bin.proj_cli.projections (α := α)) Gen.bin.proj_cli.Detail.Name
  | some 'P' =>
    t'1 := (Gen.bin.proj_cli.projections (α := α)) Gen.bin.proj_cli.Detail.Full
  | some '=' =>
    t'1 := (Gen.bin.proj_cli.projection (α := α)) (Rs.sliceStr list (1 : Int) (Rs.slen list))
  | some 'e' =>
    t'1 := Gen.bin.lists.ellipsoids (α := α)
  | some 'u' =>
    t'1 := Gen.bin.lists.units (α := α)
  | some other =>
    let t'10 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": invalid list option: l" ++ (String.singleton other) ++ "\n"))
    match t'10 with
    | .ok t'9 =>
      err_stream := t'9
    | .error _ => pure ()
    return ((1 : Int), out_stream, err_stream)
  let text := t'1
  let t'13 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes text)
  match t'13 with
  | .ok t'12 =>
    out_stream := t'12
  | .error _ => pure ()
  return ((0 : Int), out_stream, err_stream)

end ProjModel
