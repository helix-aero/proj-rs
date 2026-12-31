-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.libproj_timer
import ProjModel.Gen.bin.bench_main.s00
import ProjModel.Gen.bin.bench_main.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.check_same_output {α : Type} [Num α] (name : String) (libproj_out : (Array (α × α))) (points : (Array (α × α))) (p'3 : (String × String)) (err_stream : Gen.outside.Sink) : (Bool × Gen.outside.Sink) := Id.run do
  let (from', to) := p'3
  let mut err_stream := err_stream
  let mut ours := points
  let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) from' to none).toOption.getD default
  let t'3 := Gen.proj.Proj.convert_array (α := α) proj ours
  match t'3 with
  | .ok (t'1, t'2) =>
    ours := t'2
  | .error _ => pure ()
  let worst := ((ours.zip libproj_out).flatMap (fun ((a, b) : ((α × α) × (α × α))) => #[Num.abs (a.1 - b.1), Num.abs (a.2 - b.2)])).foldl (fun (worst : α) (gap : α) => if ((Num.isNan gap) = true) ∨ (gap > worst) then gap else worst) (0.0 : α)
  let t'5 := Gen.outside.Sink.print (α := α) err_stream (name ++ ": largest coordinate difference with libproj " ++ (Num.expo 3 worst) ++ "\n")
  err_stream := t'5
  let degrees := (decide (to = "EPSG:4326")) || (decide (to = "EPSG:4267"))
  let tolerance := if degrees = true then (1.0e-6 : α) else (1.0e-2 : α)
  return (decide (worst ≤ tolerance), err_stream)

@[nospecialize] def Gen.bin.bench_main.facade_inputs {α : Type} [Num α] : ((Array (α × α)) × (Array (α × α))) :=
  (let (lon, lat) := (Gen.bin.bench_main.grid (α := α)) (6 : Int) ((-4.5 : α), (8.0 : α)) ((41.5 : α), (51.0 : α)); let geographic := Rs.slice (lon.zip lat) 0 (Gen.bin.bench_main.FACADE_N (α := α) : Int); let to_lambert := ((Gen.proj.Proj.new_known_crs (α := α)) "EPSG:4326" "EPSG:2154" none).toOption.getD default; let lambert := geographic.map (fun (p : (α × α)) => (Gen.proj.Proj.convert (α := α) to_lambert p).toOption.getD default); (geographic, lambert))

@[nospecialize] def Gen.bin.bench_main.facade_cases {α : Type} [Num α] (clock : Gen.outside.Clock) : ((Array (String × α)) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let mut cases : (Array (String × α)) := #[]
  let (geographic, lambert) := Gen.bin.bench_main.facade_inputs (α := α)
  for (name, from', to) in (Gen.bin.bench_main.FACADE_PAIRS (α := α) : (Array (String × String × String))) do
    let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) from' to none).toOption.getD default
    let points := if from' = "EPSG:2154" then lambert else geographic
    let (t'1, t'2) := Gen.bin.bench_main.per_point (α := α) clock points (fun (p : (α × α)) => (Option.map (fun (q : (α × α)) => q.1) (Gen.proj.Proj.convert (α := α) proj p).toOption).getD (0.0 : α))
    clock := t'2
    let one_by_one := t'1
    cases := cases.push (name, one_by_one)
    let (t'6, t'7) := Gen.bin.bench_main.time_stable (α := α) clock (Int.ofNat points.size) points (fun (_ : (Array (α × α))) => (Id.run do
            let mut buffer := points
            let t'5 := Gen.proj.Proj.convert_array (α := α) proj buffer
            match t'5 with
            | .ok (t'3, t'4) =>
              buffer := t'4
            | .error _ => pure ()
            return buffer))
    clock := t'7
    let (array, _) := t'6
    cases := cases.push (Rs.replace name (Rs.pStr "convert") "convert_array", array)
  return (cases, clock)

@[nospecialize] def Gen.bin.bench_main.libproj_facade_linked {α : Type} [Num α] (err_stream : Gen.outside.Sink) : ((Array (String × α)) × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let (geographic, lambert) := Gen.bin.bench_main.facade_inputs (α := α)
  let mut timer := Gen.bin.bench_main.libproj_timer.Timer.start (α := α)
  let mut times : (Array (String × α)) := #[]
  for (name, from', to) in (Gen.bin.bench_main.FACADE_PAIRS (α := α) : (Array (String × String × String))) do
    let points := if from' = "EPSG:2154" then lambert else geographic
    let (t'1, t'2) := Gen.bin.bench_main.libproj_timer.Timer.facade (α := α) timer from' to points
    timer := t'2
    let (one_by_one, array, images) := t'1
    times := times.push (name, one_by_one)
    times := times.push (Rs.replace name (Rs.pStr "convert") "convert_array", array)
    let (t'3, t'4) := Gen.bin.bench_main.check_same_output (α := α) name images points (from', to) err_stream
    err_stream := t'4
    if ¬ (t'3 = true) then
      return default
  return (times, err_stream)

@[nospecialize] def Gen.bin.bench_main.libproj_facade {α : Type} [Num α] (err_stream : Gen.outside.Sink) : ((Array (String × α)) × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  if (Gen.outside.linked_libproj (α := α)) = true then
    let (t'1, t'2) := Gen.bin.bench_main.libproj_facade_linked (α := α) err_stream
    err_stream := t'2
    return (t'1, err_stream)
  else
    return (#[], err_stream)

end ProjModel
