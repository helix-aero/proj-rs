-- Written by formal/extract from src/bin/gpu_bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.array.s00
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.device.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19
import ProjModel.Gen.proj.s20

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

@[nospecialize] def Gen.bin.gpu_bench_main.cpu {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (points : (Array (α × α))) (way : Gen.proj.Direction) : (Array (α × α)) := Id.run do
  let mut points := points
  let t'3 := Gen.proj.Proj.project_array (α := α) proj points (decide (way = Gen.proj.Direction.Inverse))
  match t'3 with
  | .ok (t'1, t'2) =>
    points := t'2
  | .error _ => pure ()
  return points

@[nospecialize] def Gen.bin.gpu_bench_main.ns_per_point {α : Type} [Num α] (seconds : α) (points : Int) : α :=
  (seconds * (1.0e9 : α)) / (Num.ofInt points : α)

@[nospecialize] def Gen.bin.gpu_bench_main.cpu_times {α : Type} [Num α] (clock : Gen.outside.Clock) (proj : (Gen.proj.Proj α)) (points : (Array (α × α))) (way : Gen.proj.Direction) : (((Gen.bin.gpu_bench_main.CpuTimes α) × (Array (α × α)) × (Array (α × α))) × Gen.outside.Clock) := Id.run do
  let mut clock := clock
  let few := Rs.slice points (0 : Int) (Rs.imin (Int.ofNat points.size) (200000 : Int))
  let (t'1, t'2) := Gen.outside.Clock.read (α := α) clock
  clock := t'2
  let start := t'1
  let mut sink := (0.0 : α)
  for point in few do
    sink := sink + ((Option.map (fun (out : (α × α)) => out.1) (Gen.proj.Proj.project (α := α) proj point (decide (way = Gen.proj.Direction.Inverse))).toOption).getD (0.0 : α))
  let (t'3, t'4) := Gen.outside.Clock.read (α := α) clock
  clock := t'4
  let scalar := (Gen.bin.gpu_bench_main.ns_per_point (α := α)) ((Gen.outside.seconds_of (α := α)) (t'3 - start)) (Int.ofNat few.size)
  let mut buffer := points
  let mut best := (1.7976931348623157e308 : α)
  for _ in Rs.rangeI (0 : Int) (3 : Int) do
    buffer := points
    let (t'5, t'6) := Gen.outside.Clock.read (α := α) clock
    clock := t'6
    let start'7 := t'5
    let t'9 := Gen.bin.gpu_bench_main.cpu (α := α) proj buffer way
    buffer := t'9
    let (t'10, t'11) := Gen.outside.Clock.read (α := α) clock
    clock := t'11
    best := Num.min best ((Gen.outside.seconds_of (α := α)) (t'10 - start'7))
  let array := (Gen.bin.gpu_bench_main.ns_per_point (α := α)) best (Int.ofNat points.size)
  let thread_count := (Gen.outside.cores (α := α)).getD (1 : Int)
  let part := Int.tdiv ((Int.ofNat points.size) + thread_count - 1) thread_count
  let mut best_threads := (1.7976931348623157e308 : α)
  let mut pieces : (Array (α × α)) := #[]
  for _ in Rs.rangeI (0 : Int) (3 : Int) do
    pieces := #[]
    let (t'12, t'13) := Gen.outside.Clock.read (α := α) clock
    clock := t'13
    let start'14 := t'12
    for chunk in Rs.chunksUp points part do
      let mut chunk'15 := chunk
      let t'17 := Gen.bin.gpu_bench_main.cpu (α := α) proj chunk'15 way
      chunk'15 := t'17
      pieces := pieces ++ chunk'15
    let (t'18, t'19) := Gen.outside.Clock.read (α := α) clock
    clock := t'19
    best_threads := Num.min best_threads ((Gen.outside.seconds_of (α := α)) (t'18 - start'14))
  let times := ({ scalar := scalar, array := array, threads := (Gen.bin.gpu_bench_main.ns_per_point (α := α)) best_threads (Int.ofNat points.size), thread_count := thread_count } : (Gen.bin.gpu_bench_main.CpuTimes α))
  return ((times, buffer, pieces), clock)

@[nospecialize] def Gen.bin.gpu_bench_main.cycle {α : Type} [Num α] (points : (Array (α × α))) (count : Int) : (Array (α × α)) :=
  (Rs.rangeI (0 : Int) count).map (fun (i : Int) => Rs.idx points (Int.tmod i (Int.ofNat points.size)))

@[nospecialize] def Gen.bin.gpu_bench_main.describe {α : Type} [Num α] (gpu : Gen.gpu.device.GpuContext) : String :=
  (Gen.gpu.device.GpuContext.adapter_name (α := α) gpu) ++ " (" ++ (Gen.gpu.device.GpuContext.backend' (α := α) gpu) ++ "), " ++ (match (Gen.gpu.device.GpuContext.precision (α := α) gpu) with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ ", " ++ (match (Gen.gpu.device.GpuContext.transfer (α := α) gpu) with | Gen.gpu.device.Transfer.Mapped => "Mapped" | Gen.gpu.device.Transfer.Staged => "Staged") ++ ", " ++ (toString (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu)) ++ " points per dispatch, " ++ (toString (Gen.gpu.device.GpuContext.threads (α := α) gpu)) ++ " threads"

@[nospecialize] def Gen.bin.gpu_bench_main.lcg {α : Type} [Num α] (state : Int) : (α × Int) := Id.run do
  let mut state := state
  state := Rs.wrapU 64 ((Rs.wrapU 64 (state * (6364136223846793005 : Int))) + (1442695040888963407 : Int))
  return ((Num.ofInt ((if 0 ≤ (Rs.shr state (32 : Int)) ∧ (Rs.shr state (32 : Int)) ≤ (2 ^ 32 - 1) then Except.ok (Rs.shr state (32 : Int)) else Except.error ()).toOption.getD default) : α) / (4294967296.0 : α), state)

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

@[nospecialize] def Gen.bin.gpu_bench_main.inputs {α : Type} [Num α] (case : (Gen.bin.gpu_bench_main.Case α)) (count : Int) : (Array (α × α)) := Id.run do
  let geographic := (Gen.bin.gpu_bench_main.scatter (α := α)) count case.area
  if case.way = Gen.proj.Direction.Forward then
    return geographic
  let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) case.from' case.to none).toOption.getD default
  let mut projected := geographic
  let t'2 := Gen.bin.gpu_bench_main.cpu (α := α) proj projected Gen.proj.Direction.Forward
  projected := t'2
  return projected

@[nospecialize] def Gen.bin.gpu_bench_main.median {α : Type} [Num α] (values : (Array α)) : (α × (Array α)) := Id.run do
  let mut values := values
  values := Rs.sortBy (fun (x__ : α) (y__ : α) => Rs.totalCmpF x__ y__) values
  return (Rs.idx values (Int.tdiv (Int.ofNat values.size) (2 : Int)), values)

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

@[nospecialize] def Gen.bin.gpu_bench_main.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut clock := Gen.outside.Clock.started (α := α)
  let options := Gen.bin.gpu_bench_main.parse_args (α := α)
  let max_n := (Rs.maxBy Rs.cmpI options.sizes).getD (0 : Int)
  let mut out : String := ""
  let t'1 := out
  out := out ++ "# proj-rs GPU benchmark\n\n"
  let mut contexts : (Array Gen.gpu.device.GpuContext) := #[]
  for precision in #[Gen.gpu.device.Precision.DoubleFloat, Gen.gpu.device.Precision.Float64] do
    let options'2 : Gen.gpu.device.GpuOptions := Gen.gpu.device.GpuOptions.with_min_points (α := α) (Gen.gpu.device.GpuOptions.with_precision (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) precision) (0 : Int)
    match (Gen.gpu.device.GpuContext.with_options (α := α)) options'2 with
    | .ok gpu =>
      contexts := contexts.push gpu
    | .error error =>
      let t'3 := out
      out := out ++ ("- no " ++ (match precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ " context: " ++ ((Gen.gpu.device.GpuError.fmt (α := α) error "").toOption.getD "") ++ "\n")
  let some first := Rs.getO contexts 0
    | let t'4 := out
      out := out ++ "\nNo GPU context could be made: nothing to measure.\n"
      let t'6 := Gen.outside.Sink.print (α := α) out_stream out
      out_stream := t'6
      return (out_stream, err_stream)
  let software := Rs.lower (Gen.gpu.device.GpuContext.adapter_name (α := α) first)
  if (#["llvmpipe", "lavapipe", "warp", "basic render", "swiftshader"].any (fun (name : String) => Rs.contains software (Rs.pStr name))) = true then
    let t'7 := out
    out := out ++ "\n> **Software adapter**: accuracy is valid, the times say nothing about a GPU.\n\n"
  for gpu in contexts do
    let t'8 := out
    out := out ++ ("- " ++ ((Gen.bin.gpu_bench_main.describe (α := α)) gpu) ++ "\n")
  let t'9 := out
  out := out ++ "\n"
  let mut rows : String := ""
  let mut cpu_rows : String := ""
  let mut accuracy_rows : String := ""
  for case in (Gen.bin.gpu_bench_main.CASES (α := α) : (Array (Gen.bin.gpu_bench_main.Case α))) do
    let t'11 := Gen.outside.Sink.print (α := α) err_stream (case.label ++ "\n")
    err_stream := t'11
    let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) case.from' case.to none).toOption.getD default
    let base := (Gen.bin.gpu_bench_main.inputs (α := α)) case (Gen.bin.gpu_bench_main.BASE_POINTS (α := α) : Int)
    let cpu_input := (Gen.bin.gpu_bench_main.cycle (α := α)) base options.cpu_points
    let (t'12, t'13) := Gen.bin.gpu_bench_main.cpu_times (α := α) clock proj cpu_input case.way
    clock := t'13
    let (times, _, _) := t'12
    let t'14 := cpu_rows
    cpu_rows := cpu_rows ++ ("| " ++ case.label ++ " | " ++ (Num.fixed 1 times.scalar) ++ " | " ++ (Num.fixed 1 times.array) ++ " | " ++ (Num.fixed 1 times.threads) ++ " (" ++ (toString times.thread_count) ++ ") |\n")
    let mut reference := base
    let t'16 := Gen.bin.gpu_bench_main.cpu (α := α) proj reference case.way
    reference := t'16
    let bench := (Gen.bin.gpu_bench_main.cycle (α := α)) base max_n
    for gpu in contexts do
      let precision := Gen.gpu.device.GpuContext.precision (α := α) gpu
      let mut result := base
      let t'19 := Gen.proj.Proj.convert_array_gpu_in (α := α) proj result case.way gpu
      match t'19 with
      | .ok (t'17, t'18) =>
        result := t'18
      | .error _ => pure ()
      let covered := (Option.map (fun ((_, report) : ((Array (α × α)) × Gen.gpu.array.GpuReport)) => decide (report.cpu_points = (0 : Int))) (Except.map (fun x => x.1) t'19).toOption).getD false
      if ¬ (covered = true) then
        let t'20 := accuracy_rows
        accuracy_rows := accuracy_rows ++ ("| " ++ case.label ++ " | " ++ (match precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ " | not on the GPU | | |\n")
        continue
      let worst := ((result.zip reference).flatMap (fun ((got, want) : ((α × α) × (α × α))) => #[Num.abs (got.1 - want.1), Num.abs (got.2 - want.2)])).foldl (fun (worst : α) (gap : α) => if ((Num.isNan gap) = true) ∨ (gap > worst) then gap else worst) (0.0 : α)
      let unit := if case.way = Gen.proj.Direction.Forward then "m" else "deg"
      let t'21 := accuracy_rows
      accuracy_rows := accuracy_rows ++ ("| " ++ case.label ++ " | " ++ (match precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ " | " ++ (Num.expo 2 worst) ++ " " ++ unit ++ " | " ++ (if worst ≤ (if case.way = Gen.proj.Direction.Forward then (1.0e-6 : α) else (1.0e-11 : α)) then "within the parity rule" else "OVER the parity rule") ++ " | " ++ (toString (Int.ofNat base.size)) ++ " |\n")
      for size in options.sizes do
        let on_device := Rs.slice bench (0 : Int) (Rs.imin size (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu))
        let first'22 := (Option.map (fun ((_, seconds) : (Int × α)) => seconds) (Gen.proj.Proj.gpu_dispatch_seconds (α := α) proj on_device case.way gpu (1 : Int))).getD (0.0 : α)
        let repeats := if first'22 > (0.0 : α) then (let wanted := Rs.clampF ((0.3 : α) / first'22) (1.0 : α) (20.0 : α); let count := Rs.satInt 0 (2 ^ 32 - 1) wanted; count) else (20 : Int)
        let mut samples := ((Rs.rangeI (0 : Int) (5 : Int)).filterMap (fun (_ : Int) => Gen.proj.Proj.gpu_dispatch_seconds (α := α) proj on_device case.way gpu repeats)).map (fun ((_, seconds) : (Int × α)) => seconds)
        let mut t'23 : α := default
        if samples.isEmpty = true then
          t'23 := (Num.nan : α)
        else
          let (t'24, t'25) := Gen.bin.gpu_bench_main.median (α := α) samples
          samples := t'25
          t'23 := (Gen.bin.gpu_bench_main.ns_per_point (α := α)) t'24 (Int.ofNat on_device.size)
        let compute := t'23
        let mut whole : (Array α) := #[]
        let mut on_gpu := true
        for _ in Rs.rangeI (0 : Int) (3 : Int) do
          let mut buffer := Rs.slice bench (0 : Int) size
          let (t'26, t'27) := Gen.outside.Clock.read (α := α) clock
          clock := t'27
          let start := t'26
          let t'30 := Gen.proj.Proj.convert_array_gpu_in (α := α) proj buffer case.way gpu
          match t'30 with
          | .ok (t'28, t'29) =>
            buffer := t'29
          | .error _ => pure ()
          let alone := (Option.map (fun ((_, report) : ((Array (α × α)) × Gen.gpu.array.GpuReport)) => decide (report.cpu_points = (0 : Int))) (Except.map (fun x => x.1) t'30).toOption).getD false
          let (t'31, t'32) := Gen.outside.Clock.read (α := α) clock
          clock := t'32
          whole := whole.push ((Gen.outside.seconds_of (α := α)) (t'31 - start))
          on_gpu := on_gpu && alone
        let (t'33, t'34) := Gen.bin.gpu_bench_main.median (α := α) whole
        whole := t'34
        let end_to_end := (Gen.bin.gpu_bench_main.ns_per_point (α := α)) t'33 size
        let t'35 := rows
        rows := rows ++ ("| " ++ case.label ++ " | " ++ (match precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ " | " ++ (toString size) ++ " | " ++ (Num.fixed 2 compute) ++ " | " ++ (Num.fixed 1 ((1.0e3 : α) / compute)) ++ " | " ++ (Num.fixed 2 end_to_end) ++ " | " ++ (Num.fixed 2 (times.array / end_to_end)) ++ "x | " ++ (Num.fixed 2 (times.threads / end_to_end)) ++ "x |" ++ (if on_gpu = true then "" else " ran on the CPU") ++ "\n")
  let t'36 := out
  out := out ++ "## CPU (the same conversion, `project_array`)\n\n"
  let t'37 := out
  out := out ++ "| conversion | one point at a time ns/pt | `project_array` ns/pt | `project_array` on every core ns/pt (threads) |\n|---|---:|---:|---:|\n"
  out := out ++ cpu_rows
  let t'38 := out
  out := out ++ "\n## Accuracy against the CPU path\n\n"
  let t'39 := out
  out := out ++ "| conversion | precision | largest gap | | points |\n|---|---|---:|---|---:|\n"
  out := out ++ accuracy_rows
  let t'40 := out
  out := out ++ "\n## Speed\n\n"
  let t'41 := out
  out := out ++ "Compute: data already on the device. Whole call: `convert_array_gpu`, conversion to the device format, upload, dispatch, read-back. `vs 1 core` and `vs all cores` are the CPU time over the GPU whole-call time: above 1 the GPU wins.\n\n"
  let t'42 := out
  out := out ++ "| conversion | precision | points | compute ns/pt | compute Mpts/s | whole call ns/pt | vs 1 core | vs all cores |\n|---|---|---:|---:|---:|---:|---:|---:|\n"
  out := out ++ rows
  let t'44 := Gen.outside.Sink.print (α := α) out_stream out
  out_stream := t'44
  return (out_stream, err_stream)

end ProjModel
