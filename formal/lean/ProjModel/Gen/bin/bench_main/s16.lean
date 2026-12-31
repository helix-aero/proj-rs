-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.s00
import ProjModel.Gen.bin.bench_main.s01
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.ported

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.catalogue_cases {α : Type} [Num α] (clock : Gen.outside.Clock) : ((Array (String × α)) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let (lon, lat) := (Gen.bin.bench_main.grid (α := α)) (5 : Int) ((2.0 : α), (4.0 : α)) ((43.0 : α), (48.0 : α))
  let lon'1 := Rs.slice lon (0 : Int) (Gen.bin.bench_main.CATALOGUE_N (α := α) : Int)
  let lat'2 := Rs.slice lat (0 : Int) (Gen.bin.bench_main.CATALOGUE_N (α := α) : Int)
  let mut cases : (Array (String × α)) := #[]
  for name in (Gen.ported.PORTED (α := α) : (Array String)) do
    let definition := (Gen.ported.bench_definition (α := α)) name
    let operation : (Gen.engine.Operation α) := ((Gen.engine.Operation.create (α := α)) definition).toOption.getD default
    let points := (lon'1.zip lat'2).map (fun ((lon_deg, lat_deg) : (α × α)) => if (Gen.engine.Operation.angular_input (α := α) operation false) = true then ((Gen.engine.Coord.xy (α := α)) (Rs.toRadians lon_deg) (Rs.toRadians lat_deg)) else ((Gen.engine.Coord.xy (α := α)) lon_deg lat_deg))
    let (t'3, t'4) := Gen.bin.bench_main.per_point (α := α) clock points (fun (coord : (Gen.engine.Coord α)) => (Option.map (fun (out : (Gen.engine.Coord α)) => out.x) (Gen.engine.Operation.forward (α := α) operation coord).toOption).getD (0.0 : α))
    clock := t'4
    let ns := t'3
    cases := cases.push ("op_" ++ name, ns)
  return (cases, clock)

end ProjModel
