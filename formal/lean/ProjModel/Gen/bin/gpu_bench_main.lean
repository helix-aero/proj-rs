-- Written by formal/extract from src/bin/gpu_bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.gpu_bench_main.BASE_POINTS {α : Type} [Num α] : Int :=
  (200000 : Int)

structure Gen.bin.gpu_bench_main.Case (α : Type) where
  label : String
  from' : String
  to : String
  way : Gen.proj.Direction
  area : (α × α × α × α)
deriving Inhabited

@[nospecialize] def Gen.bin.gpu_bench_main.FRANCE {α : Type} [Num α] : (α × α × α × α) :=
  ((-5.5 : α), (10.0 : α), (41.0 : α), (51.5 : α))

@[nospecialize] def Gen.bin.gpu_bench_main.WORLD {α : Type} [Num α] : (α × α × α × α) :=
  ((-180.0 : α), (180.0 : α), (-85.0 : α), (85.0 : α))

@[nospecialize] def Gen.bin.gpu_bench_main.ZONE_31 {α : Type} [Num α] : (α × α × α × α) :=
  ((0.0 : α), (6.0 : α), (-80.0 : α), (84.0 : α))

@[nospecialize] def Gen.bin.gpu_bench_main.CASES {α : Type} [Num α] : (Array (Gen.bin.gpu_bench_main.Case α)) :=
  #[({ label := "4326 -> 3857", from' := "EPSG:4326", to := "EPSG:3857", way := Gen.proj.Direction.Forward, area := (Gen.bin.gpu_bench_main.WORLD (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α)), ({ label := "3857 -> 4326", from' := "EPSG:4326", to := "EPSG:3857", way := Gen.proj.Direction.Inverse, area := (Gen.bin.gpu_bench_main.WORLD (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α)), ({ label := "4326 -> 32631", from' := "EPSG:4326", to := "EPSG:32631", way := Gen.proj.Direction.Forward, area := (Gen.bin.gpu_bench_main.ZONE_31 (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α)), ({ label := "32631 -> 4326", from' := "EPSG:4326", to := "EPSG:32631", way := Gen.proj.Direction.Inverse, area := (Gen.bin.gpu_bench_main.ZONE_31 (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α)), ({ label := "4326 -> 2154", from' := "EPSG:4326", to := "EPSG:2154", way := Gen.proj.Direction.Forward, area := (Gen.bin.gpu_bench_main.FRANCE (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α)), ({ label := "2154 -> 4326", from' := "EPSG:4326", to := "EPSG:2154", way := Gen.proj.Direction.Inverse, area := (Gen.bin.gpu_bench_main.FRANCE (α := α) : (α × α × α × α)) } : (Gen.bin.gpu_bench_main.Case α))]

structure Gen.bin.gpu_bench_main.CpuTimes (α : Type) where
  scalar : α
  array : α
  threads : α
  thread_count : Int
deriving Inhabited

structure Gen.bin.gpu_bench_main.Options where
  sizes : (Array Int)
  cpu_points : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.gpu_bench_main.lcg {α : Type} [Num α] (state : Int) : (α × Int) := Id.run do
  let mut state := state
  state := Rs.wrapU 64 ((Rs.wrapU 64 (state * (6364136223846793005 : Int))) + (1442695040888963407 : Int))
  return ((Num.ofInt ((if 0 ≤ (Rs.shr state (32 : Int)) ∧ (Rs.shr state (32 : Int)) ≤ (2 ^ 32 - 1) then Except.ok (Rs.shr state (32 : Int)) else Except.error ()).toOption.getD default) : α) / (4294967296.0 : α), state)

@[nospecialize] def Gen.bin.gpu_bench_main.median {α : Type} [Num α] (values : (Array α)) : (α × (Array α)) := Id.run do
  let mut values := values
  values := Rs.sortBy (fun (x__ : α) (y__ : α) => Rs.totalCmpF x__ y__) values
  return (Rs.idx values (Int.tdiv (Int.ofNat values.size) (2 : Int)), values)

@[nospecialize] def Gen.bin.gpu_bench_main.ns_per_point {α : Type} [Num α] (seconds : α) (points : Int) : α :=
  (seconds * (1.0e9 : α)) / (Num.ofInt points : α)

@[nospecialize] def Gen.bin.gpu_bench_main.parse_args {α : Type} [Num α] : Gen.bin.gpu_bench_main.Options := Id.run do
  let mut options := ({ sizes := #[(100000 : Int), (1000000 : Int), (4000000 : Int)], cpu_points := (1000000 : Int) } : Gen.bin.gpu_bench_main.Options)
  let mut args := Rs.slice (Gen.outside.arguments (α := α)) (1 : Int) (Int.ofNat (Gen.outside.arguments (α := α)).size)
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO args 0
    args := Rs.slice args 1 (Int.ofNat args.size)
    let some arg := t'1
      | break
    match arg with
    | "--quick" =>
      options := ({ options with sizes := #[(100000 : Int), (1000000 : Int)] } : Gen.bin.gpu_bench_main.Options)
      options := ({ options with cpu_points := (200000 : Int) } : Gen.bin.gpu_bench_main.Options)
    | "--big" =>
      options := ({ options with sizes := #[(1000000 : Int), (4000000 : Int), (16000000 : Int)] } : Gen.bin.gpu_bench_main.Options)
    | "--sizes" =>
      let t'5 := Rs.getO args 0
      args := Rs.slice args 1 (Int.ofNat args.size)
      options := ({ options with sizes := (Rs.split (t'5.getD default) (Rs.pChar ',')).map (fun (size : String) => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim size)).toOption.getD default) } : Gen.bin.gpu_bench_main.Options)
    | other =>
      return default
  return options

@[nospecialize] def Gen.bin.gpu_bench_main.scatter {α : Type} [Num α] (count : Int) (area : (α × α × α × α)) : (Array (α × α)) := Id.run do
  let mut state := (24301 : Int)
  let mut points : (Array (α × α)) := #[]
  for _ in Rs.rangeI (0 : Int) count do
    let (t'1, t'2) := Gen.bin.gpu_bench_main.lcg (α := α) state
    state := t'2
    let lon := area.1 + ((area.2.1 - area.1) * t'1)
    let (t'3, t'4) := Gen.bin.gpu_bench_main.lcg (α := α) state
    state := t'4
    let lat := area.2.2.1 + ((area.2.2.2 - area.2.2.1) * t'3)
    points := points.push (lon, lat)
  return points

end ProjModel
