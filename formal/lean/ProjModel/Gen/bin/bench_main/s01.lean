-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.s00
import ProjModel.Gen.coord
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.time_stable {α : Type} [Num α] {S' : Type} [Inhabited S'] (clock : Gen.outside.Clock) (count : Int) (state : S') (run : (S' → S')) : ((α × S') × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let mut state'1 := state
  let mut trials := Array.replicate (Int.toNat (Gen.bin.bench_main.TRIALS (α := α) : Int)) (0.0 : α)
  for trial in Rs.rangeI (0 : Int) (Gen.bin.bench_main.TRIALS (α := α) : Int) do
    state'1 := run state'1
    let mut samples := Array.replicate (Int.toNat (Gen.bin.bench_main.REPEATS (α := α) : Int)) (0.0 : α)
    for sample in Rs.rangeI (0 : Int) (Gen.bin.bench_main.REPEATS (α := α) : Int) do
      let (t'2, t'3) := Gen.outside.Clock.read (α := α) clock
      clock := t'3
      let start := t'2
      state'1 := run state'1
      let (t'4, t'5) := Gen.outside.Clock.read (α := α) clock
      clock := t'5
      samples := Rs.setIdx samples sample ((((Gen.outside.seconds_of (α := α)) (t'4 - start)) * (1.0e9 : α)) / (Num.ofInt count : α))
    let (t'6, t'7) := Gen.bin.bench_main.median (α := α) samples
    samples := t'7
    trials := Rs.setIdx trials trial t'6
  let (t'8, t'9) := Gen.bin.bench_main.median (α := α) trials
  trials := t'9
  return ((t'8, state'1), clock)

@[nospecialize] def Gen.bin.bench_main.per_point {α : Type} [Num α] {T' : Type} [Inhabited T'] (clock : Gen.outside.Clock) (points : (Array T')) (op : (T' → α)) : (α × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let (t'1, t'2) := Gen.bin.bench_main.time_stable (α := α) clock (Int.ofNat points.size) (0.0 : α) (fun (_ : α) => Rs.sumF (points.map (fun (p : T') => op p)))
  clock := t'2
  return (t'1.1, clock)

@[nospecialize] def Gen.bin.bench_main.libproj_ratios {α : Type} [Num α] (grids : (Array (String × String × ((Array α) × (Array α))))) : (Array (String × α)) :=
  if (Gen.outside.linked_libproj (α := α)) = true then ((Gen.bin.bench_main.libproj_ratios_linked (α := α)) grids) else #[]

@[nospecialize] def Gen.bin.bench_main.scalar_pair {α : Type} [Num α] (clock : Gen.outside.Clock) (cases : (Array (String × α))) (name : String) (points : (Array (α × α))) (forward : ((α × α) → (Option (Gen.coord.Projected α)))) (inverse : ((Gen.coord.Projected α) → (Option α))) : (Gen.outside.Clock × (Array (String × α))) := Id.run do
  let mut clock := clock
  let mut cases := cases
  let xy := points.filterMap (fun (p : (α × α)) => forward p)
  let (t'1, t'2) := Gen.bin.bench_main.per_point (α := α) clock points (fun (p : (α × α)) => (Option.map (fun (q : (Gen.coord.Projected α)) => q.east) (forward p)).getD (0.0 : α))
  clock := t'2
  let fwd := t'1
  cases := cases.push (name ++ "_forward", fwd)
  let (t'3, t'4) := Gen.bin.bench_main.per_point (α := α) clock xy (fun (p : (Gen.coord.Projected α)) => (inverse p).getD (0.0 : α))
  clock := t'4
  let inv := t'3
  cases := cases.push (name ++ "_inverse", inv)
  return (clock, cases)

@[nospecialize] def Gen.bin.bench_main.time_batch {α : Type} [Num α] (clock : Gen.outside.Clock) (batch : ((Array α) → (Array α) → ((Array α) × (Array α)) → ((Array α) × (Array α)))) (points : ((Array α) × (Array α))) (out : ((Array α) × (Array α))) : ((α × ((Array α) × (Array α))) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let (t'2, t'3) := Gen.bin.bench_main.time_stable (α := α) clock (Int.ofNat points.1.size) out (fun (out'1 : ((Array α) × (Array α))) => batch points.1 points.2 out'1)
  clock := t'3
  return (t'2, clock)

end ProjModel
