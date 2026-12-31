-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.s00
import ProjModel.Gen.bin.bench_main.s01
import ProjModel.Gen.bin.bench_main.s20
import ProjModel.Gen.gpu.array.s00
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.device.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s19
import ProjModel.Gen.proj.s20

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.gpu_cases {α : Type} [Num α] (clock : Gen.outside.Clock) (err_stream : Gen.outside.Sink) : ((Array (String × α)) × Gen.outside.Clock × Gen.outside.Sink) := Id.run do
  let mut clock := clock
  let mut err_stream := err_stream
  let mut t'1 : Gen.gpu.device.GpuContext := default
  match (Gen.gpu.device.GpuContext.with_options (α := α)) (Gen.gpu.device.GpuOptions.with_min_points (α := α) (Gen.gpu.device.GpuOptions.default' (α := α)) (0 : Int)) with
  | .ok gpu =>
    t'1 := gpu
  | .error error =>
    let t'3 := Gen.outside.Sink.print (α := α) err_stream ("gpu cases skipped: " ++ ((Gen.gpu.device.GpuError.fmt (α := α) error "").toOption.getD "") ++ "\n")
    err_stream := t'3
    return (#[], clock, err_stream)
  let gpu := t'1
  let shown := "GpuContext { adapter: " ++ (Rs.quoted (Gen.gpu.device.GpuContext.adapter_name (α := α) gpu)) ++ ", backend: " ++ (Rs.quoted (Gen.gpu.device.GpuContext.backend' (α := α) gpu)) ++ ", precision: " ++ (match (Gen.gpu.device.GpuContext.precision (α := α) gpu) with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ ", transfer: " ++ (match (Gen.gpu.device.GpuContext.transfer (α := α) gpu) with | Gen.gpu.device.Transfer.Mapped => "Mapped" | Gen.gpu.device.Transfer.Staged => "Staged") ++ ", chunk_points: " ++ (toString (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu)) ++ ", .. }"
  let t'5 := Gen.outside.Sink.print (α := α) err_stream ("gpu cases on " ++ shown ++ "\n")
  err_stream := t'5
  let (geographic, lambert) := Gen.bin.bench_main.facade_inputs (α := α)
  let mut cases : (Array (String × α)) := #[]
  for (name, from', to) in (Gen.bin.bench_main.FACADE_PAIRS (α := α) : (Array (String × String × String))) do
    let proj : (Gen.proj.Proj α) := ((Gen.proj.Proj.new_known_crs (α := α)) from' to none).toOption.getD default
    let points := if from' = "EPSG:2154" then lambert else geographic
    let mut buffer := points
    let t'8 := Gen.proj.Proj.convert_array_gpu (α := α) proj buffer gpu
    match t'8 with
    | .ok (t'6, t'7) =>
      buffer := t'7
    | .error _ => pure ()
    let covered := (Option.map (fun ((_, report) : ((Array (α × α)) × Gen.gpu.array.GpuReport)) => decide (report.cpu_points = (0 : Int))) (Except.map (fun x => x.1) t'8).toOption).getD false
    if ¬ (covered = true) then
      continue
    let (t'13, t'14) := Gen.bin.bench_main.time_stable (α := α) clock (Int.ofNat points.size) buffer (fun (_ : (Array (α × α))) => (Id.run do
            let mut buffer'9 := points
            let t'12 := Gen.proj.Proj.convert_array_gpu (α := α) proj buffer'9 gpu
            match t'12 with
            | .ok (t'10, t'11) =>
              buffer'9 := t'11
            | .error _ => pure ()
            return buffer'9))
    clock := t'14
    let (ns, _) := t'13
    cases := cases.push (Rs.replace name (Rs.pStr "facade_convert") "gpu_convert_array", ns)
  return (cases, clock, err_stream)

end ProjModel
