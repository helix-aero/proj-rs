import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.gpu.device.s02

/-! # Opening a GPU: the adapter, the device, the shader that passes its self-check -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Open

open Gen.gpu.program Gen.gpu.device Gen.gpu.shader

variable {α : Type} [Num α]

/-- By definition: what a context tells about itself is what it was opened with. -/
theorem w1_told (c : GpuContext) :
    c.adapter_name (α := α) = c.adapter ∧ c.backend' (α := α) = c.backend ∧ c.chunk_points' (α := α) = c.chunk_points ∧ c.options' (α := α) = c.options ∧
      c.precision (α := α) = c.link.precision ∧ c.threads (α := α) = c.link.threads ∧ c.transfer (α := α) = c.link.transfer :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The name of a precision. -/
def word : Precision → String
  | .Float64 => "Float64"
  | .DoubleFloat => "DoubleFloat"

/-- By definition: the debug text of a context: the adapter and the backend in quotes, the precision, the transfer and the points of a chunk, and the mark that there is more. It never fails. -/
theorem w1_fmt (c : GpuContext) (f : String) :
    c.fmt (α := α) f = .ok (f ++ ("GpuContext { adapter: " ++ Rs.quoted c.adapter ++ ", backend: " ++ Rs.quoted c.backend ++ ", precision: " ++ word c.link.precision ++ ", transfer: " ++
      (match c.link.transfer with | .Mapped => "Mapped" | .Staged => "Staged") ++ ", chunk_points: " ++ toString c.chunk_points ++ ", .. }")) := by
  unfold GpuContext.fmt word
  rfl

/-- The one-operation program of the self-check, whose code no opcode has. -/
def check : Encoded α := ⟨#[#[2 ^ 32 - 1, 0, 0, 0]], #[0.0]⟩

/-- The slot the self-check runs in, with its program. -/
def checkSlot (link : Link) (canary : Gen.outside.Pipeline) (at' : ℤ) : Except String Slot :=
  (Slot.new (α := α) link canary (Room.of (α := α) check 2) at').map fun slot => slot.load link (check (α := α))

/-- The point sent: 1 + 2⁻³⁰ and 1 + 2⁻¹². -/
def sent : Array α := #[1.0 + Num.powi 2.0 (-30), 1.0 + Num.powi 2.0 (-12)]

/-- The point wanted back: 1 + 2⁻³⁰ and 1 + 2⁻¹¹ + 2⁻²⁴. -/
def wanted : Array α := #[1.0 + Num.powi 2.0 (-30), 1.0 + Num.powi 2.0 (-11) + Num.powi 2.0 (-24)]

/-- What the self-check says of the bytes that came back. -/
def exact (precision : Precision) : Option (Array ℤ) → Bool
  | none => false
  | some bytes => decide (16 ≤ bytes.size ∧ Num.eq (Rs.idx (decode (α := α) precision (Rs.slice bytes 0 16)) 0) (Rs.idx (wanted (α := α)) 0) ∧
      Num.eq (Rs.idx (decode (α := α) precision (Rs.slice bytes 0 16)) 1) (Rs.idx (wanted (α := α)) 1))

/-- The self-check, whole: the slot, the block sent, the block received, in this order, the error of the first that fails, and otherwise what `exact` says of the bytes. -/
theorem w1_check (link : Link) (canary : Gen.outside.Pipeline) (at' : ℤ) :
    double_float_exact (α := α) link canary at' =
      (checkSlot (α := α) link canary at').bind fun slot => (slot.send (α := α) link 1 (fun _ => sent) 1).bind fun flight =>
        (flight.receive (α := α) link (link.failures (α := α) "before the self-check" at')).map fun got => exact (α := α) link.precision got.2 := by
  unfold double_float_exact checkSlot
  simp only [bind, Except.bind, pure, Except.pure, Except.map]
  rw [show ({ instructions := #[#[((2 ^ 32 - 1) : ℤ), 0, 0, 0]], constants := #[(0.0 : α)] } : Encoded α) = check from rfl]
  cases Slot.new (α := α) link canary (Room.of (α := α) check 2) at' with
  | error e => rfl
  | ok slot =>
    dsimp only
    rw [show (fun (_ : ℤ) => #[(1.0 : α) + Num.powi 2.0 (-30), 1.0 + Num.powi 2.0 (-12)]) = fun _ => sent from rfl]
    cases (slot.load link (check (α := α))).send (α := α) link 1 (fun _ => sent) 1 with
    | error e => rfl
    | ok flight =>
      dsimp only
      cases flight.receive (α := α) link (link.failures (α := α) "before the self-check" at') with
      | error e => rfl
      | ok got =>
        obtain ⟨after, _ | bytes⟩ := got
        · rfl
        · dsimp only [exact]
          by_cases h : (Int.ofNat bytes.size) < (POINT (α := α) : ℤ)
          · rw [if_pos h]
            have : ¬ 16 ≤ bytes.size := by change (bytes.size : ℤ) < 16 at h; omega
            simp [this]
          · rw [if_neg h]
            have : 16 ≤ bytes.size := by change ¬ (bytes.size : ℤ) < 16 at h; omega
            simp [this, wanted, POINT]
            congr

/-- The self-check passes exactly when the slot, the block sent and the block received give no error, no point is flagged, at least one point came back, and its two numbers equal the two wanted. -/
theorem w1_check_true (link : Link) (canary : Gen.outside.Pipeline) (at' : ℤ) :
    double_float_exact (α := α) link canary at' = .ok true ↔
      ∃ slot flight after bytes, checkSlot (α := α) link canary at' = .ok slot ∧ slot.send (α := α) link 1 (fun _ => sent) 1 = .ok flight ∧
        flight.receive (α := α) link (link.failures (α := α) "before the self-check" at') = .ok (after, some bytes) ∧ 16 ≤ bytes.size ∧
        Num.eq (Rs.idx (decode (α := α) link.precision (Rs.slice bytes 0 16)) 0) (Rs.idx (wanted (α := α)) 0) ∧
        Num.eq (Rs.idx (decode (α := α) link.precision (Rs.slice bytes 0 16)) 1) (Rs.idx (wanted (α := α)) 1) := by
  rw [w1_check]
  cases checkSlot (α := α) link canary at' with
  | error e => simp [Except.bind]
  | ok slot =>
    cases h1 : slot.send (α := α) link 1 (fun _ => sent) 1 with
    | error e => simp [Except.bind, h1]
    | ok flight =>
      cases h2 : flight.receive (α := α) link (link.failures (α := α) "before the self-check" at') with
      | error e => simp [Except.bind, Except.map, h1, h2]
      | ok got =>
        obtain ⟨after, _ | bytes⟩ := got <;> simp [Except.bind, Except.map, h1, h2, exact]

/-- The two numbers wanted are, without rounding, the first number sent and the square of the second. -/
theorem w1_wanted : (wanted (α := ℝ)).toList = [Rs.idx (sent (α := ℝ)) 0, Rs.idx (sent (α := ℝ)) 1 ^ 2] := by
  simp [wanted, sent]
  norm_num

/-- The driver told of no error at a step since the start of the shader. -/
def quiet (link : Link) (step : String) (at' : ℤ) : Except String Unit := link.failed (α := α) (link.failures (α := α) "before a shader" at') step at'

/-- The entry `entry` of the shader for a precision and a product. -/
def entryOf (link : Link) (product : Product) (entry : String) : Gen.outside.Pipeline := ⟨source (α := α) link.precision product, entry⟩

/-- One product tried: the first error of the driver, or no pipeline when the self-check says the sums are not exact, or the pipeline. -/
def attempt (link : Link) (product : Product) (at' : ℤ) : Except String (Option Gen.outside.Pipeline) :=
  if link.precision = .DoubleFloat then
    (quiet (α := α) link "the self-check is compiled" at').bind fun _ => (double_float_exact (α := α) link (entryOf (α := α) link product "canary") at').bind fun ok =>
      if ok = true then (quiet (α := α) link "the interpreter is compiled" at').map fun _ => some (entryOf (α := α) link product "main") else .ok none
  else (quiet (α := α) link "the interpreter is compiled" at').map fun _ => some (entryOf (α := α) link product "main")

/-- The shader is built with `fma`, then, only when the self-check says the sums with it are not exact, with the product of Dekker; 64-bit floats have the second only, and no self-check. An error of
the driver ends it at once. -/
theorem w1_build (link : Link) :
    build (α := α) link = match link.precision with
      | .Float64 => (quiet (α := α) link "the interpreter is compiled" 1).map fun _ => entryOf (α := α) link .Dekker "main"
      | .DoubleFloat => (attempt (α := α) link .Fma 1).bind fun
        | some pipeline => .ok pipeline
        | none => (attempt (α := α) link .Dekker 2).bind fun
          | some pipeline => .ok pipeline
          | none => .error "two_sum or two_prod (Dekker) is not exact: the driver reassociates" := by
  obtain ⟨precision, transfer, threads⟩ := link
  have one : (0 : ℤ) + 1 = 1 := rfl
  have two : (1 : ℤ) + 1 = 2 := rfl
  cases precision
  · unfold build
    dsimp only
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, quiet, entryOf, bind, Except.bind, pure, Except.pure, Except.map, reduceCtorEq, if_false, one]
    generalize Link.failed (α := α) _ _ _ _ = a
    cases a <;> rfl
  · unfold build attempt quiet entryOf
    dsimp only
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure, Except.map, if_true, one, two]
    generalize Link.failed (α := α) _ _ "the self-check is compiled" 1 = a1
    generalize Link.failed (α := α) _ _ "the interpreter is compiled" 1 = a2
    generalize double_float_exact (α := α) _ _ 1 = a3
    rcases a1 with e | _ <;> [rfl; skip]
    rcases a3 with e | _ | _ <;> [rfl; skip; skip]
    · simp only [Bool.false_eq_true, not_false_eq_true, if_true, if_false, two]
      generalize Link.failed (α := α) _ _ "the self-check is compiled" 2 = b1
      generalize Link.failed (α := α) _ _ "the interpreter is compiled" 2 = b2
      generalize double_float_exact (α := α) _ _ 2 = b3
      rcases b1 with e | _ <;> [rfl; skip]
      rcases b3 with e | _ | _ <;> [rfl; rfl; skip]
      rcases b2 with e | _ <;> rfl
    · rcases a2 with e | _ <;> rfl

/-- What a product that was tried and gave a pipeline has passed. -/
theorem attempt_some (link : Link) (product : Product) (at' : ℤ) (pipeline : Gen.outside.Pipeline) (h : attempt (α := α) link product at' = .ok (some pipeline)) :
    pipeline = entryOf (α := α) link product "main" ∧
      (link.precision = .DoubleFloat → double_float_exact (α := α) link (entryOf (α := α) link product "canary") at' = .ok true) := by
  unfold attempt at h
  split at h
  · generalize quiet (α := α) link "the self-check is compiled" at' = a at h
    rcases a with e | _ <;> [cases h; skip]
    generalize ht : double_float_exact (α := α) link (entryOf (α := α) link product "canary") at' = t at h
    rcases t with e | _ | _ <;> [cases h; cases h; skip]
    generalize quiet (α := α) link "the interpreter is compiled" at' = b at h
    rcases b with e | _ <;> [cases h; skip]
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  · next hp =>
    generalize quiet (α := α) link "the interpreter is compiled" at' = b at h
    rcases b with e | _ <;> [cases h; skip]
    cases h
    exact ⟨rfl, fun h => absurd h hp⟩

/-- A product that was tried and gave no pipeline and no error is one that the self-check refused. -/
theorem attempt_none (link : Link) (product : Product) (at' : ℤ) (h : attempt (α := α) link product at' = .ok none) :
    double_float_exact (α := α) link (entryOf (α := α) link product "canary") at' = .ok false := by
  unfold attempt at h
  split at h
  · generalize quiet (α := α) link "the self-check is compiled" at' = a at h
    rcases a with e | _ <;> [cases h; skip]
    generalize ht : double_float_exact (α := α) link (entryOf (α := α) link product "canary") at' = t at h
    rcases t with e | _ | _ <;> [cases h; rfl; skip]
    generalize quiet (α := α) link "the interpreter is compiled" at' = b at h
    rcases b with e | _ <;> cases h
  · generalize quiet (α := α) link "the interpreter is compiled" at' = b at h
    rcases b with e | _ <;> cases h

/-- What is known of a pipeline that `build` gives: it is the `main` of the shader for the precision asked, with one of the two products; and for pairs, the self-check passed for this very product,
the one of Dekker being there only when the self-check refused `fma`. -/
theorem w1_built (link : Link) (pipeline : Gen.outside.Pipeline) (h : build (α := α) link = .ok pipeline) :
    ∃ product, pipeline = entryOf (α := α) link product "main" ∧
      (link.precision = .Float64 → product = .Dekker) ∧
      (link.precision = .DoubleFloat → double_float_exact (α := α) link (entryOf (α := α) link product "canary") (match product with | .Fma => 1 | .Dekker => 2) = .ok true ∧
        (product = .Dekker → double_float_exact (α := α) link (entryOf (α := α) link .Fma "canary") 1 = .ok false)) := by
  rw [w1_build] at h
  cases hp : link.precision with
  | Float64 =>
    rw [hp] at h
    dsimp only at h
    generalize quiet (α := α) link "the interpreter is compiled" 1 = b at h
    rcases b with e | _ <;> cases h
    exact ⟨.Dekker, rfl, fun _ => rfl, fun h => by cases h⟩
  | DoubleFloat =>
    rw [hp] at h
    dsimp only at h
    cases h1 : attempt (α := α) link .Fma 1 with
    | error e => rw [h1] at h; cases h
    | ok a =>
      rw [h1] at h
      cases a with
      | some p =>
        cases h
        have := attempt_some link .Fma 1 pipeline h1
        exact ⟨.Fma, this.1, fun h => (by cases h), fun _ => ⟨this.2 hp, fun h => by cases h⟩⟩
      | none =>
        have no := attempt_none link .Fma 1 h1
        cases h2 : attempt (α := α) link .Dekker 2 with
        | error e => rw [h2] at h; cases h
        | ok b =>
          rw [h2] at h
          cases b with
          | none => cases h
          | some p =>
            cases h
            have := attempt_some link .Dekker 2 pipeline h2
            exact ⟨.Dekker, this.1, fun h => (by cases h), fun _ => ⟨this.2 hp, fun _ => no⟩⟩

/-- How the points move: as asked, except that an adapter that cannot map its buffers refuses a mapped transfer; when nothing is asked, mapped if the adapter shares its memory with the processor and can map. -/
def transferOf (options : GpuOptions) (shared can_map : Bool) : Except GpuError Transfer :=
  match options.transfer with
  | some .Mapped => if can_map = true then .ok .Mapped else .error (.Device "the adapter cannot map the buffers a shader uses")
  | some .Staged => .ok .Staged
  | none => .ok (if can_map = true ∧ shared = true then .Mapped else .Staged)

/-- The points of a chunk: as asked, but no more than a buffer (16 bytes a point) and the groups of a dispatch (64 points each) hold, and never fewer than 64. A limit that does not fit 64 bits is none. -/
def chunkOf (options : GpuOptions) (binding workgroups : ℤ) : ℤ :=
  let fits := fun n : ℤ => if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 2 ^ 64 - 1
  Rs.imax (Rs.imin (Rs.imin options.chunk_points ((fits binding).tdiv 16)) (fits workgroups * 64)) 64

/-- The threads that fill and read the blocks: as asked, or, for 0, those of the machine up to 4, and 1 when it does not tell. -/
def threadsOf (options : GpuOptions) : ℤ :=
  if options.threads = 0 then (match Gen.outside.cores (α := α) with | some cores => Rs.imin cores 4 | none => 1) else options.threads

/-- The precisions tried, in order: the one asked, or 64-bit floats when the adapter has them, then pairs. -/
def tried (options : GpuOptions) (has_f64 : Bool) : List Precision :=
  match options.precision with
  | some precision => [precision]
  | none => if has_f64 = true then [.Float64, .DoubleFloat] else [.DoubleFloat]

/-- The first precision whose shader builds, or the reasons of all of them. -/
def firstOf (make : Precision → Except String Gen.outside.Pipeline) : List Precision → Array String → Except GpuError (Precision × Gen.outside.Pipeline)
  | [], refused => .error (.Unusable (Rs.join refused "; "))
  | precision :: rest, refused => match make precision with
    | .ok pipeline => .ok (precision, pipeline)
    | .error why => firstOf make rest (refused.push (word precision ++ ": " ++ why))

/-- What follows the choice of the transfer, as the model writes it. -/
def after (options : GpuOptions) (name backend : String) (has_f64 : Bool) (transfer : Transfer) : Except GpuError GpuContext := do
  let want_f64 := has_f64 && (decide (options.precision ≠ (some Precision.DoubleFloat)))
  let some (binding_size, workgroups) := (Gen.outside.gpu_device (α := α)) want_f64 (decide (transfer = Transfer.Mapped))
    | throw (GpuError.Device ((Gen.outside.gpu_reason (α := α)) "device"))
  let chunk_points := Rs.imax (Rs.imin (Rs.imin options.chunk_points (Int.tdiv ((if 0 ≤ binding_size ∧ binding_size ≤ (2 ^ 64 - 1) then Except.ok binding_size else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)) (POINT (α := α) : Int))) (((if 0 ≤ workgroups ∧ workgroups ≤ (2 ^ 64 - 1) then Except.ok workgroups else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int)) * (GROUP (α := α) : Int))) (GROUP (α := α) : Int)
  let order := if want_f64 = true then #[Precision.Float64, Precision.DoubleFloat] else #[Precision.DoubleFloat]
  let threads := match options.threads with | 0 => (match Gen.outside.cores (α := α) with | some cores => Rs.imin cores (4 : Int) | none => (1 : Int)) | threads => threads
  let mut refused : (Array String) := #[]
  for precision in order do
    if ((Option.map (fun (asked : Precision) => decide (asked ≠ precision)) options.precision).getD false) = true then
      continue
    let link := ({ precision := precision, transfer := transfer, threads := threads } : Link)
    match (build (α := α)) link with
    | .ok pipeline =>
      return ({ link := link, pipeline := pipeline, options := options, chunk_points := chunk_points, adapter := name, backend := backend, pool := #[] } : GpuContext)
    | .error why =>
      refused := refused.push ((match precision with | Precision.Float64 => "Float64" | Precision.DoubleFloat => "DoubleFloat") ++ ": " ++ why)
  throw (GpuError.Unusable (Rs.join refused "; "))

/-- The checks before that choice. -/
theorem before (options : GpuOptions) :
    GpuContext.with_options (α := α) options =
      match Gen.outside.gpu_adapter (α := α) (match options.power with | .HighPerformance => true | .LowPower => false) with
      | none => .error (.NoAdapter (Gen.outside.gpu_reason (α := α) "adapter"))
      | some (name, backend, shared, has_f64, can_map) =>
        if options.precision = some .Float64 ∧ has_f64 = false then .error .Float64Unavailable
        else (transferOf options shared can_map).bind (after (α := α) options name backend has_f64) := by
  unfold GpuContext.with_options
  obtain ⟨asked, power, min_points, chunk, transfer, threads⟩ := options
  dsimp only
  generalize Gen.outside.gpu_adapter (α := α) _ = adapter
  rcases adapter with _ | ⟨name, backend, shared, has_f64, can_map⟩
  · rfl
  dsimp only
  by_cases h : asked = some .Float64 ∧ has_f64 = false
  · rw [if_pos h, if_pos ⟨h.1, by simp [h.2]⟩]
    rfl
  · rw [if_neg h, if_neg (fun g => h ⟨g.1, by simpa using g.2⟩)]
    rcases transfer with _ | _ | _ <;> cases can_map <;> cases shared <;> rfl

theorem fits (n : ℤ) : (if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then Except.ok n else Except.error ()).toOption.getD ((2 ^ 64 - 1) : ℤ) = if 0 ≤ n ∧ n ≤ 2 ^ 64 - 1 then n else 2 ^ 64 - 1 := by
  split <;> rfl

/-- Whatever the driver answers, the context or the error, in the order the checks are made: no adapter, 64-bit floats asked of an adapter without them, a mapped transfer it cannot do, no device, no
shader that builds; otherwise the context of the first precision tried whose shader builds, with an empty pool. -/
theorem w1_with_options (options : GpuOptions) :
    GpuContext.with_options (α := α) options =
      match Gen.outside.gpu_adapter (α := α) (match options.power with | .HighPerformance => true | .LowPower => false) with
      | none => .error (.NoAdapter (Gen.outside.gpu_reason (α := α) "adapter"))
      | some (name, backend, shared, has_f64, can_map) =>
        if options.precision = some .Float64 ∧ has_f64 = false then .error .Float64Unavailable
        else (transferOf options shared can_map).bind fun transfer =>
          match Gen.outside.gpu_device (α := α) (has_f64 && decide (options.precision ≠ some .DoubleFloat)) (decide (transfer = .Mapped)) with
          | none => .error (.Device (Gen.outside.gpu_reason (α := α) "device"))
          | some (binding, workgroups) =>
            (firstOf (fun precision => build (α := α) ⟨precision, transfer, threadsOf (α := α) options⟩) (tried options has_f64) #[]).map fun found =>
              ⟨⟨found.1, transfer, threadsOf (α := α) options⟩, found.2, options, chunkOf options binding workgroups, name, backend, #[]⟩ := by
  rw [before]
  generalize Gen.outside.gpu_adapter (α := α) _ = adapter
  rcases adapter with _ | ⟨name, backend, shared, has_f64, can_map⟩
  · rfl
  dsimp only
  by_cases hf : options.precision = some .Float64 ∧ has_f64 = false
  · rw [if_pos hf, if_pos hf]
  rw [if_neg hf, if_neg hf]
  congr 1
  funext transfer
  unfold after
  dsimp only
  generalize Gen.outside.gpu_device (α := α) _ _ = device
  rcases device with _ | ⟨binding, workgroups⟩
  · rfl
  dsimp only
  have ht : (match options.threads with | 0 => (match Gen.outside.cores (α := α) with | some cores => Rs.imin cores (4 : Int) | none => (1 : Int)) | threads => threads) =
      threadsOf (α := α) options := by
    unfold threadsOf
    split
    · next h => rw [if_pos h]
    · next h => rw [if_neg h]
  have hc : Rs.imax (Rs.imin (Rs.imin options.chunk_points ((if 0 ≤ binding ∧ binding ≤ 2 ^ 64 - 1 then binding else 2 ^ 64 - 1).tdiv (POINT (α := α)))) ((if 0 ≤ workgroups ∧ workgroups ≤ 2 ^ 64 - 1 then workgroups else 2 ^ 64 - 1) * GROUP (α := α))) (GROUP (α := α)) =
      chunkOf options binding workgroups := rfl
  rw [ht, fits, fits, hc, ← Array.forIn_toList]
  generalize chunkOf options binding workgroups = points
  generalize threadsOf (α := α) options = threads
  obtain ⟨asked, power, min_points, chunk, moved, count⟩ := options
  dsimp only at hf ⊢
  change _ = Except.map (fun found : Precision × Gen.outside.Pipeline => (⟨⟨found.1, transfer, threads⟩, found.2, _, points, name, backend, #[]⟩ : GpuContext)) _
  generalize hd : build (α := α) ⟨.DoubleFloat, transfer, threads⟩ = d
  generalize hx : build (α := α) ⟨.Float64, transfer, threads⟩ = x
  rcases asked with _ | _ | _ <;> cases has_f64
  · cases d <;> simp [tried, firstOf, hd, hx, Except.map, bind, Except.bind, pure, Except.pure, word] <;> rfl
  · cases d <;> cases x <;> simp [tried, firstOf, hd, hx, Except.map, bind, Except.bind, pure, Except.pure, word] <;> rfl
  · simp at hf
  · cases d <;> cases x <;> simp [tried, firstOf, hd, hx, Except.map, bind, Except.bind, pure, Except.pure, word] <;> rfl
  · cases d <;> simp [tried, firstOf, hd, hx, Except.map, bind, Except.bind, pure, Except.pure, word] <;> rfl
  · cases d <;> simp [tried, firstOf, hd, hx, Except.map, bind, Except.bind, pure, Except.pure, word] <;> rfl

/-- What a precision found by `firstOf` is: one of the list whose shader builds, every one before it having failed. -/
theorem firstOf_ok (make : Precision → Except String Gen.outside.Pipeline) (l : List Precision) (refused : Array String) (found : Precision × Gen.outside.Pipeline)
    (h : firstOf make l refused = .ok found) :
    ∃ l1 l2, l = l1 ++ found.1 :: l2 ∧ make found.1 = .ok found.2 ∧ ∀ p ∈ l1, ∃ why, make p = .error why := by
  induction l generalizing refused with
  | nil => cases h
  | cons p l ih =>
    unfold firstOf at h
    cases hm : make p with
    | ok pipeline =>
      rw [hm] at h
      cases h
      exact ⟨[], l, rfl, hm, by simp⟩
    | error why =>
      rw [hm] at h
      obtain ⟨l1, l2, h1, h2, h3⟩ := ih _ h
      refine ⟨p :: l1, l2, by rw [h1]; rfl, h2, ?_⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨why, hm⟩
      · exact h3 q hq

/-- The points of a chunk are at least 64; above 64 they are no more than asked, their 16 bytes fit the largest buffer and their groups of 64 fit a dispatch. -/
theorem w1_chunk (options : GpuOptions) (binding workgroups : ℤ) (hb : 0 ≤ binding ∧ binding ≤ 2 ^ 64 - 1) (hw : 0 ≤ workgroups ∧ workgroups ≤ 2 ^ 64 - 1) :
    64 ≤ chunkOf options binding workgroups ∧ (64 < chunkOf options binding workgroups →
      chunkOf options binding workgroups ≤ options.chunk_points ∧ chunkOf options binding workgroups * 16 ≤ binding ∧ chunkOf options binding workgroups ≤ workgroups * 64) := by
  unfold chunkOf
  dsimp only
  rw [if_pos hb, if_pos hw, Int.tdiv_eq_ediv_of_nonneg hb.1]
  unfold Rs.imax Rs.imin
  refine ⟨?_, fun h => ⟨?_, ?_, ?_⟩⟩ <;> omega

/-- What holds of every context that opens. The adapter answered, and the context keeps its two names, the options and an empty pool. The precision is the one asked, or, when none is, pairs only if the
adapter has no 64-bit floats or their shader did not build; 64-bit floats are used only when the adapter has them. The transfer is the one asked, or mapped exactly when the adapter shares its memory
and can map; it is mapped only when the adapter can map. The device was given for this choice, and its limits bound the chunk (`w1_chunk`). The pipeline is what `build` gave (`w1_built`). -/
theorem w1_context (options : GpuOptions) (c : GpuContext) (h : GpuContext.with_options (α := α) options = .ok c) :
    ∃ shared has_f64 can_map binding workgroups,
      Gen.outside.gpu_adapter (α := α) (match options.power with | .HighPerformance => true | .LowPower => false) = some (c.adapter, c.backend, shared, has_f64, can_map) ∧
      c.options = options ∧ c.pool = #[] ∧ c.link.threads = threadsOf (α := α) options ∧
      (∀ p, options.precision = some p → c.link.precision = p) ∧ (c.link.precision = .Float64 → has_f64 = true) ∧
      (options.precision = none → has_f64 = true → c.link.precision = .DoubleFloat → ∃ why, build (α := α) { c.link with precision := .Float64 } = .error why) ∧
      (∀ t, options.transfer = some t → c.link.transfer = t) ∧ (options.transfer = none → (c.link.transfer = .Mapped ↔ can_map = true ∧ shared = true)) ∧
      (c.link.transfer = .Mapped → can_map = true) ∧
      Gen.outside.gpu_device (α := α) (has_f64 && decide (options.precision ≠ some .DoubleFloat)) (decide (c.link.transfer = .Mapped)) = some (binding, workgroups) ∧
      c.chunk_points = chunkOf options binding workgroups ∧ build (α := α) c.link = .ok c.pipeline := by
  rw [w1_with_options] at h
  cases ha : Gen.outside.gpu_adapter (α := α) (match options.power with | .HighPerformance => true | .LowPower => false) with
  | none => rw [ha] at h; cases h
  | some answer =>
    obtain ⟨name, backend, shared, has_f64, can_map⟩ := answer
    rw [ha] at h
    dsimp only at h
    by_cases hf : options.precision = some .Float64 ∧ has_f64 = false
    · rw [if_pos hf] at h; cases h
    rw [if_neg hf] at h
    cases ht : transferOf options shared can_map with
    | error e => rw [ht] at h; cases h
    | ok transfer =>
      rw [ht] at h
      dsimp only [Except.bind] at h
      cases hd : Gen.outside.gpu_device (α := α) (has_f64 && decide (options.precision ≠ some .DoubleFloat)) (decide (transfer = .Mapped)) with
      | none => rw [hd] at h; cases h
      | some limits =>
        obtain ⟨binding, workgroups⟩ := limits
        rw [hd] at h
        dsimp only at h
        cases hb : firstOf (fun precision => build (α := α) ⟨precision, transfer, threadsOf (α := α) options⟩) (tried options has_f64) #[] with
        | error e => rw [hb] at h; cases h
        | ok found =>
          rw [hb] at h
          cases h
          obtain ⟨l1, l2, h1, h2, h3⟩ := firstOf_ok _ _ _ _ hb
          refine ⟨shared, has_f64, can_map, binding, workgroups, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hd, rfl, h2⟩
          · intro p hp
            unfold tried at h1
            rw [hp] at h1
            rcases l1 with _ | ⟨a, _ | _⟩ <;> simp at h1
            exact h1.1.symm
          · intro hp
            dsimp only at hp
            cases has_f64 with
            | true => rfl
            | false =>
              exfalso
              unfold tried at h1
              rw [hp] at h1
              cases ho : options.precision with
              | none => rw [ho] at h1; rcases l1 with _ | ⟨a, _ | _⟩ <;> simp at h1
              | some p =>
                rw [ho] at h1
                rcases l1 with _ | ⟨a, _ | _⟩ <;> simp at h1
                exact hf ⟨by rw [ho, h1.1], rfl⟩
          · intro ho hh hp
            dsimp only at hp ⊢
            unfold tried at h1
            rw [ho, hh, hp] at h1
            rcases l1 with _ | ⟨a, l1⟩
            · simp at h1
            · simp at h1
              exact h3 .Float64 (by rw [h1.1]; simp)
          · intro t hto
            unfold transferOf at ht
            rw [hto] at ht
            cases t <;> cases can_map <;> simp at ht <;> exact ht.symm
          · intro hto
            unfold transferOf at ht
            rw [hto] at ht
            simp only [Except.ok.injEq] at ht
            dsimp only
            rw [← ht]
            by_cases g : can_map = true ∧ shared = true
            · rw [if_pos g]
              exact ⟨fun _ => g, fun _ => rfl⟩
            · rw [if_neg g]
              exact ⟨fun e => (by cases e), fun e => absurd e g⟩
          · intro hm
            dsimp only at hm
            subst hm
            unfold transferOf at ht
            cases can_map with
            | true => rfl
            | false => rcases ho : options.transfer with _ | _ | _ <;> rw [ho] at ht <;> simp at ht

/-- By definition: a context opened without options has the defaults: the first precision that builds, the fast adapter, 65 536 points at least for a call to go to the GPU, chunks of 524 288 points, the
transfer and the threads chosen by the machine. The shared context is the same one; the crate opens it once and keeps the answer. -/
theorem w1_new :
    GpuContext.new (α := α) = GpuContext.with_options (α := α) ⟨none, .HighPerformance, 65536, 524288, none, 0⟩ ∧ GpuContext.shared (α := α) = GpuContext.new (α := α) :=
  ⟨rfl, rfl⟩

end ProjModel.W1Open
