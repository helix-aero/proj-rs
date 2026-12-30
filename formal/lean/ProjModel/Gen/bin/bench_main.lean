-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.CATALOGUE_N {α : Type} [Num α] : Int :=
  (128 : Int)

@[nospecialize] def Gen.bin.bench_main.FACADE_N {α : Type} [Num α] : Int :=
  (200000 : Int)

@[nospecialize] def Gen.bin.bench_main.FACADE_PAIRS {α : Type} [Num α] : (Array (String × String × String)) :=
  #[("facade_convert_4326_2154", "EPSG:4326", "EPSG:2154"), ("facade_convert_4326_32631", "EPSG:4326", "EPSG:32631"), ("facade_convert_4326_3857", "EPSG:4326", "EPSG:3857"), ("facade_convert_2154_32631", "EPSG:2154", "EPSG:32631"), ("facade_convert_4267_4326", "EPSG:4267", "EPSG:4326")]

@[nospecialize] def Gen.bin.bench_main.GIE_PASSES {α : Type} [Num α] : String :=
  Rs.fromUtf8Lossy ((Rs.World.files "src/bin/../../tests/gie/passing.txt").getD #[])

@[nospecialize] def Gen.bin.bench_main.N {α : Type} [Num α] : Int :=
  (1000000 : Int)

@[nospecialize] def Gen.bin.bench_main.REPEATS {α : Type} [Num α] : Int :=
  (11 : Int)

@[nospecialize] def Gen.bin.bench_main.TRIALS {α : Type} [Num α] : Int :=
  (3 : Int)

@[nospecialize] def Gen.bin.bench_main.unit {α : Type} [Num α] (state : Int) : (α × Int) := Id.run do
  let mut state := state
  state := Rs.wrapU 64 ((Rs.wrapU 64 (state * (6364136223846793005 : Int))) + (1 : Int))
  return ((Num.ofInt (Rs.shr state (11 : Int)) : α) / (9007199254740992.0 : α), state)

@[nospecialize] def Gen.bin.bench_main.grid {α : Type} [Num α] (seed : Int) (lon : (α × α)) (lat : (α × α)) : ((Array α) × (Array α)) := Id.run do
  let mut state := seed
  let mut xs : (Array α) := #[]
  let mut ys : (Array α) := #[]
  for _ in Rs.rangeI (0 : Int) (Gen.bin.bench_main.N (α := α) : Int) do
    let (t'1, t'2) := Gen.bin.bench_main.unit (α := α) state
    state := t'2
    let u := t'1
    xs := xs.push (lon.1 + (u * (lon.2 - lon.1)))
    let (t'3, t'4) := Gen.bin.bench_main.unit (α := α) state
    state := t'4
    let u'5 := t'3
    ys := ys.push (lat.1 + (u'5 * (lat.2 - lat.1)))
  return (xs, ys)

@[nospecialize] def Gen.bin.bench_main.facade_inputs {α : Type} [Num α] : ((Array (α × α)) × (Array (α × α))) :=
  (let (lon, lat) := (Gen.bin.bench_main.grid (α := α)) (6 : Int) ((-4.5 : α), (8.0 : α)) ((41.5 : α), (51.0 : α)); let geographic := Rs.slice (lon.zip lat) 0 (Gen.bin.bench_main.FACADE_N (α := α) : Int); let to_lambert := ((Gen.proj.Proj.new_known_crs (α := α)) "EPSG:4326" "EPSG:2154" none).toOption.getD default; let lambert := geographic.map (fun (p : (α × α)) => (Gen.proj.Proj.convert (α := α) to_lambert p).toOption.getD default); (geographic, lambert))

@[nospecialize] def Gen.bin.bench_main.median {α : Type} [Num α] (values : (Array α)) : (α × (Array α)) := Id.run do
  let mut values := values
  values := Rs.sortBy (fun (x__ : α) (y__ : α) => Rs.totalCmpF x__ y__) values
  return (Rs.idx values (Int.tdiv (Int.ofNat values.size) (2 : Int)), values)

end ProjModel
