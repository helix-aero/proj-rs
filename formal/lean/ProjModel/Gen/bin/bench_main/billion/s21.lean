-- Written by formal/extract from src/bin/support/bench_billion.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.billion.s00
import ProjModel.Gen.bin.bench_main.billion.s01
import ProjModel.Gen.bin.bench_main.libproj_timer
import ProjModel.Gen.bin.bench_main.s20
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.billion.source {α : Type} [Num α] : (Array (α × α)) :=
  (let (geographic, _) := Gen.bin.bench_main.facade_inputs (α := α); (Rs.rangeI (0 : Int) (Gen.bin.bench_main.billion.CHUNK (α := α) : Int)).map (fun (i : Int) => Rs.idx geographic (Int.tmod i (Int.ofNat geographic.size))))

@[nospecialize] def Gen.bin.bench_main.billion.libproj {α : Type} [Num α] (err_stream : Gen.outside.Sink) : ((Option (α × α)) × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let points := Gen.bin.bench_main.billion.source (α := α)
  let mut timer := Gen.bin.bench_main.libproj_timer.Timer.start (α := α)
  let (t'1, t'2) := Gen.bin.bench_main.libproj_timer.Timer.billion (α := α) timer "EPSG:4326" "EPSG:2154" (Gen.bin.bench_main.billion.TOTAL (α := α) : Int) points
  timer := t'2
  let (one_by_one, array, first) := t'1
  let (t'3, t'4) := Gen.bin.bench_main.check_same_output (α := α) "billion_4326_2154" first points ("EPSG:4326", "EPSG:2154") err_stream
  err_stream := t'4
  if ¬ (t'3 = true) then
    return default
  return (some (one_by_one, array), err_stream)

@[nospecialize] def Gen.bin.bench_main.billion.proj_rs {α : Type} [Num α] (clock : Gen.outside.Clock) : ((α × α) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let points := Gen.bin.bench_main.billion.source (α := α)
  let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) "EPSG:4326" "EPSG:2154" none).toOption.getD default
  let (t'1, t'2) := Gen.bin.bench_main.billion.seconds (α := α) clock points (fun (buffer : (Array (α × α))) => buffer.map (fun (point : (α × α)) => (Gen.proj.Proj.convert (α := α) proj point).toOption.getD ((0.0 : α), (0.0 : α))))
  clock := t'2
  let (one_by_one, _) := t'1
  let (t'7, t'8) := Gen.bin.bench_main.billion.seconds (α := α) clock points (fun (buffer : (Array (α × α))) => (Id.run do
          let mut buffer'3 := buffer
          let t'6 := Gen.proj.Proj.convert_array (α := α) proj buffer'3
          match t'6 with
          | .ok (t'4, t'5) =>
            buffer'3 := t'5
          | .error _ => pure ()
          return buffer'3))
  clock := t'8
  let (array, _) := t'7
  return ((one_by_one, array), clock)

end ProjModel
