-- Written by formal/extract from src/gpu/device.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.shader.s00
import ProjModel.Gen.gpu.shader.s01
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.device.build {α : Type} [Num α] (link : Gen.gpu.device.Link) : (Except String Gen.outside.Pipeline) := do
  let products := match link.precision with | Gen.gpu.device.Precision.DoubleFloat => #[Gen.gpu.shader.Product.Fma, Gen.gpu.shader.Product.Dekker] | Gen.gpu.device.Precision.Float64 => #[Gen.gpu.shader.Product.Dekker]
  let mut refused : (Array String) := #[]
  let mut at' := (0 : Int)
  for product in products do
    at' := at' + (1 : Int)
    let before := Gen.gpu.device.Link.failures (α := α) link "before a shader" at'
    let module' := (Gen.gpu.shader.source (α := α)) link.precision product
    if link.precision = Gen.gpu.device.Precision.DoubleFloat then
      let canary := ({ shader := module', entry := "canary" } : Gen.outside.Pipeline)
      let exact' := match Gen.gpu.device.Link.failed (α := α) link before "the self-check is compiled" at' with | .ok () => (Gen.gpu.device.double_float_exact (α := α)) link canary at' | .error why => .error why
      let why := match exact' with | .ok true => none | .ok false => some "two_sum or two_prod is not exact: the driver reassociates" | .error why => some why
      match why with
      | some why'1 =>
        refused := refused.push ((match product with | Gen.gpu.shader.Product.Fma => "Fma" | Gen.gpu.shader.Product.Dekker => "Dekker") ++ ": " ++ why'1)
        continue
      | _ =>
        pure ()
    let pipeline := ({ shader := module', entry := "main" } : Gen.outside.Pipeline)
    match Gen.gpu.device.Link.failed (α := α) link before "the interpreter is compiled" at' with
    | .ok () =>
      return pipeline
    | .error why =>
      refused := refused.push ((match product with | Gen.gpu.shader.Product.Fma => "Fma" | Gen.gpu.shader.Product.Dekker => "Dekker") ++ ": " ++ why)
  throw (Rs.join refused "; ")

@[nospecialize] def Gen.gpu.device.GpuContext.with_options {α : Type} [Num α] (options : Gen.gpu.device.GpuOptions) : (Except Gen.gpu.device.GpuError Gen.gpu.device.GpuContext) := do
  let high := match options.power with | Gen.gpu.device.Power.HighPerformance => true | Gen.gpu.device.Power.LowPower => false
  let some (name, backend, shared_memory, has_f64, can_map) := (Gen.outside.gpu_adapter (α := α)) high
    | throw (Gen.gpu.device.GpuError.NoAdapter ((Gen.outside.gpu_reason (α := α)) "adapter"))
  if (options.precision = (some Gen.gpu.device.Precision.Float64)) ∧ (¬ (has_f64 = true)) then
    throw Gen.gpu.device.GpuError.Float64Unavailable
  let want_f64 := has_f64 && (decide (options.precision ≠ (some Gen.gpu.device.Precision.DoubleFloat)))
  let mut t'1 : Gen.gpu.device.Transfer := default
  let t'2 := options.transfer
  match t'2 with
  | some Gen.gpu.device.Transfer.Mapped =>
    if (¬ (can_map = true)) then
      throw (Gen.gpu.device.GpuError.Device "the adapter cannot map the buffers a shader uses")
    else
      match t'2 with
      | some transfer =>
        t'1 := transfer
      | none =>
        if ((can_map = true) ∧ (shared_memory = true)) then
          t'1 := Gen.gpu.device.Transfer.Mapped
        else
          match t'2 with
          | none =>
            t'1 := Gen.gpu.device.Transfer.Staged
          | _ =>
            throw default
      | _ =>
        match t'2 with
        | none =>
          t'1 := Gen.gpu.device.Transfer.Staged
        | _ =>
          throw default
  | _ =>
    match t'2 with
    | some transfer =>
      t'1 := transfer
    | none =>
      if ((can_map = true) ∧ (shared_memory = true)) then
        t'1 := Gen.gpu.device.Transfer.Mapped
      else
        match t'2 with
        | none =>
          t'1 := Gen.gpu.device.Transfer.Staged
        | _ =>
          throw default
    | _ =>
      match t'2 with
      | none =>
        t'1 := Gen.gpu.device.Transfer.Staged
      | _ =>
        throw default
  let transfer := t'1
  let some (binding_size, workgroups) := (Gen.outside.gpu_device (α := α)) want_f64 (decide (transfer = Gen.gpu.device.Transfer.Mapped))
    | throw (Gen.gpu.device.GpuError.Device ((Gen.outside.gpu_reason (α := α)) "device"))
  let chunk_points := (Gen.gpu.device.fitting_points (α := α)) options.chunk_points binding_size workgroups
  if chunk_points = (0 : Int) then
    throw (Gen.gpu.device.GpuError.Unusable "the storage buffers of the device do not hold one point")
  let order := if want_f64 = true then #[Gen.gpu.device.Precision.Float64, Gen.gpu.device.Precision.DoubleFloat] else #[Gen.gpu.device.Precision.DoubleFloat]
  let threads := match options.threads with | 0 => (match Gen.outside.cores (α := α) with | some cores => Rs.imin cores (4 : Int) | none => (1 : Int)) | threads => threads
  let mut refused : (Array String) := #[]
  for precision in order do
    if ((Option.map (fun (asked : Gen.gpu.device.Precision) => decide (asked ≠ precision)) options.precision).getD false) = true then
      continue
    let link := ({ precision := precision, transfer := transfer, threads := threads } : Gen.gpu.device.Link)
    match (Gen.gpu.device.build (α := α)) link with
    | .ok pipeline =>
      return ({ link := link, pipeline := pipeline, options := options, chunk_points := chunk_points, adapter := name, backend := backend, pool := #[] } : Gen.gpu.device.GpuContext)
    | .error why =>
      refused := refused.push ((match precision with | Gen.gpu.device.Precision.Float64 => "Float64" | Gen.gpu.device.Precision.DoubleFloat => "DoubleFloat") ++ ": " ++ why)
  throw (Gen.gpu.device.GpuError.Unusable (Rs.join refused "; "))

@[nospecialize] def Gen.gpu.device.GpuContext.new {α : Type} [Num α] : (Except Gen.gpu.device.GpuError Gen.gpu.device.GpuContext) :=
  (Gen.gpu.device.GpuContext.with_options (α := α)) (Gen.gpu.device.GpuOptions.default' (α := α))

@[nospecialize] def Gen.gpu.device.GpuContext.shared {α : Type} [Num α] : (Except Gen.gpu.device.GpuError Gen.gpu.device.GpuContext) :=
  Gen.gpu.device.GpuContext.new (α := α)

end ProjModel
