import ProjProofs.Core.W1Blocks
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s20

/-! # `convert_array_gpu_in`: every point is the answer of the device for its own block, or that of the processor -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Convert

open Gen.gpu.device Gen.gpu.program Gen.gpu.array Gen.proj W1Slot W1Send W1Session W1Flight W1Blocks

variable {α : Type} [Num α]

/-- The points of a block, as they are encoded for the device. -/
def Source (block : Array (α × α)) (i : ℤ) : Array α := #[(Rs.idx block i).1, (Rs.idx block i).2]

/-- `bytes` is the whole answer of the device of `gpu` for the points of `block` through `program`, with a status word of zero. -/
def FromDevice (gpu : GpuContext) (program : GpuProgram α) (block : Array (α × α)) (bytes : Array ℤ) : Prop :=
  Answer gpu.link.precision gpu.pipeline program.encode (Source block) block.size bytes #[0, 0, 0, 0]

/-- Point `i` is `v`, read in the answer of the device for the block that holds the point, at its own place. -/
def OnDevice (gpu : GpuContext) (program : GpuProgram α) (points : Array (α × α)) (i : ℕ) (v : α × α) : Prop :=
  ∃ start stop bytes, start ≤ i ∧ i < stop ∧ stop ≤ points.size ∧ FromDevice gpu program (points.extract start stop) bytes ∧ v = Landed gpu.link.precision bytes (i - start)

/-- Point `i` is `v`, given by `fill_array` for a run of points that holds it, at its own place. -/
def OnCpu (proj : Proj α) (direction : Direction) (points : Array (α × α)) (i : ℕ) (v : α × α) : Prop :=
  ∃ start stop out, start ≤ i ∧ i < stop ∧ stop ≤ points.size ∧ proj.fill_array (points.extract start stop) direction = .ok (out, out) ∧ out[i - start]? = some v

/-- `e` is the error of `fill_array` for a run of the points. -/
def Fails (proj : Proj α) (direction : Direction) (points : Array (α × α)) (e : ProjError) : Prop :=
  ∃ start stop, start ≤ stop ∧ stop ≤ points.size ∧ proj.fill_array (points.extract start stop) direction = .error e

/-- What holds once the first `settled` points are done. -/
structure Core (proj : Proj α) (direction : Direction) (gpu : GpuContext) (program : GpuProgram α) (points pts : Array (α × α)) (report : GpuReport)
    (narrowing : Option ProjError) (settled : ℕ) : Prop where
  size : pts.size = points.size
  bound : settled ≤ points.size
  rest : ∀ i, settled ≤ i → pts[i]? = points[i]?
  counts : report.gpu_points + report.cpu_points = settled
  positive : 0 ≤ report.gpu_points ∧ 0 ≤ report.cpu_points
  done : narrowing = none → ∀ i < settled, ∃ v, pts[i]? = some v ∧ (OnDevice gpu program points i v ∨ OnCpu proj direction points i v) ∧
    (report.fallback = none → OnDevice gpu program points i v)
  narrow : ∀ e, narrowing = some e → Fails proj direction points e

variable {proj : Proj α} {direction : Direction} {gpu : GpuContext} {program : GpuProgram α} {points pts : Array (α × α)} {report : GpuReport}
  {narrowing : Option ProjError} {settled : ℕ}

theorem Core.run (c : Core proj direction gpu program points pts report narrowing settled) (start stop : ℕ) (h : settled ≤ start) :
    Rs.slice pts (start : ℤ) (stop : ℤ) = points.extract start stop := by
  apply Array.ext_getElem?
  intro i
  show (pts.extract start stop)[i]? = _
  rw [Array.getElem?_extract, Array.getElem?_extract, c.size, c.rest _ (by omega)]

/-- A block that came back from the device. -/
theorem Core.device (c : Core proj direction gpu program points pts report narrowing settled) (stop : ℕ) (h0 : settled ≤ stop) (h : stop ≤ points.size) (bytes : Array ℤ)
    (out : Array (α × α)) (hs : out.size = stop - settled) (from_device : FromDevice gpu program (points.extract settled stop) bytes)
    (landed : ∀ k < stop - settled, out[k]? = some (Landed gpu.link.precision bytes k)) :
    Core proj direction gpu program points (Rs.blit pts (settled : ℤ) out) { report with gpu_points := report.gpu_points + ((stop : ℤ) - settled) } narrowing stop := by
  have get := fun i => w1_blit_get pts out settled i (by rw [c.size]; omega)
  have e : settled + out.size = stop := by omega
  rw [e] at get
  refine ⟨?_, h, fun i hi => ?_, ?_, ⟨by have := c.positive; dsimp only; omega, c.positive.2⟩, fun hn i hi => ?_, c.narrow⟩
  · rw [w1_blit_size pts out settled stop (by rw [c.run settled stop le_rfl]; simp; omega)]; exact c.size
  · rw [get, ite_eq_right (by omega)]; exact c.rest i (by omega)
  · have := c.counts; dsimp only; omega
  · rw [get]
    by_cases q : settled ≤ i
    · rw [ite_eq_left ⟨q, hi⟩]
      have on : OnDevice gpu program points i (Landed gpu.link.precision bytes (i - settled)) := ⟨settled, stop, bytes, q, hi, h, from_device, rfl⟩
      exact ⟨_, landed _ (by omega), .inl on, fun _ => on⟩
    · rw [ite_eq_right (by omega)]
      exact c.done hn i (by omega)

/-- A block done on the processor. -/
theorem Core.cpu (c : Core proj direction gpu program points pts report narrowing settled) (stop : ℕ) (h0 : settled ≤ stop) (h : stop ≤ points.size) (why : Fallback)
    (out : Array (α × α)) (kept : Option ProjError) (hc : cpu_block proj (points.extract settled stop) direction narrowing = .ok (out, kept)) :
    Core proj direction gpu program points (Rs.blit pts (settled : ℤ) out)
      { report with cpu_points := report.cpu_points + ((stop : ℤ) - settled), fallback := report.fallback.orElse fun _ => some why } kept stop := by
  obtain ⟨u1, u2, u3⟩ := U6Gpu.u6_cpu_block proj (points.extract settled stop) direction narrowing
  have size : (points.extract settled stop).size = stop - settled := by simp; omega
  have fb : (report.fallback.orElse fun _ => some why) ≠ none := by cases report.fallback <;> simp
  have cases3 : (proj.fill_array (points.extract settled stop) direction = .ok (out, out) ∧ kept = narrowing ∧ out.size = stop - settled) ∨
      (proj.fill_array (points.extract settled stop) direction = .error .FloatConversion ∧ kept = some (narrowing.getD .FloatConversion) ∧ out.size = stop - settled) := by
    cases hf : proj.fill_array (points.extract settled stop) direction with
    | ok r =>
      obtain ⟨a, b⟩ := r
      obtain ⟨e1, e2⟩ := w1_fill_size proj _ a b direction hf
      rw [u1 a b hf] at hc
      injection hc with hc
      injection hc with h1 h2
      subst h1 h2 e1
      exact .inl ⟨rfl, rfl, e2.trans size⟩
    | error e =>
      by_cases q : e = .FloatConversion
      · subst q
        rw [u2 hf] at hc
        injection hc with hc
        injection hc with h1 h2
        subst h1 h2
        exact .inr ⟨rfl, rfl, size⟩
      · rw [(u3 e).2 ⟨hf, q⟩] at hc
        cases hc
  have hs : out.size = stop - settled := by rcases cases3 with h | h <;> exact h.2.2
  have get := fun i => w1_blit_get pts out settled i (by rw [c.size]; omega)
  have e : settled + out.size = stop := by omega
  rw [e] at get
  refine ⟨?_, h, fun i hi => ?_, ?_, ⟨c.positive.1, by have := c.positive; dsimp only; omega⟩, fun hn i hi => ?_, fun e he => ?_⟩
  · rw [w1_blit_size pts out settled stop (by rw [c.run settled stop le_rfl, size, hs])]; exact c.size
  · rw [get, ite_eq_right (by omega)]; exact c.rest i (by omega)
  · have := c.counts; dsimp only; omega
  · rcases cases3 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
    · rw [get]
      by_cases q : settled ≤ i
      · rw [ite_eq_left ⟨q, hi⟩]
        obtain ⟨v, hv⟩ : ∃ v, out[i - settled]? = some v := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
        exact ⟨v, hv, .inr ⟨settled, stop, out, q, hi, h, f1, hv⟩, fun z => absurd z fb⟩
      · rw [ite_eq_right (by omega)]
        obtain ⟨v, v1, v2, -⟩ := c.done (f2 ▸ hn) i (by omega)
        exact ⟨v, v1, v2, fun z => absurd z fb⟩
    · rw [f2] at hn; cases hn
  · rcases cases3 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
    · exact c.narrow e (f2 ▸ he)
    · rw [f2] at he
      injection he with he
      cases hq : narrowing with
      | some x => rw [hq] at he; exact he ▸ c.narrow x hq
      | none => rw [hq] at he; exact ⟨settled, stop, h0, h, he ▸ f1⟩

theorem w1_cpu_error (points : Array (α × α)) (start stop : ℕ) (h0 : start ≤ stop) (h : stop ≤ points.size) (e : ProjError) (narrowing : Option ProjError)
    (hc : cpu_block proj (points.extract start stop) direction narrowing = .error e) : Fails proj direction points e :=
  ⟨start, stop, h0, h, (((U6Gpu.u6_cpu_block proj _ direction narrowing).2.2 e).1 hc).1⟩

/-- What a call gives. When it succeeds: as many points, counted once each on the device or on the processor, the caller's slots are the points given back, and every point is the answer of the
device for its own block or that of the processor; without a reason in the report every point comes from the device. When it fails, it is with an error of the processor on a run of the points. -/
def Given (proj : Proj α) (direction : Direction) (gpu : GpuContext) (program : GpuProgram α) (points : Array (α × α)) :
    Except ProjError ((Array (α × α) × GpuReport) × Array (α × α)) → Prop
  | .ok ((out, report), slots) => slots = out ∧ out.size = points.size ∧ report.gpu_points + report.cpu_points = points.size ∧ 0 ≤ report.gpu_points ∧ 0 ≤ report.cpu_points ∧
      ∀ i < points.size, ∃ v, out[i]? = some v ∧ (OnDevice gpu program points i v ∨ OnCpu proj direction points i v) ∧ (report.fallback = none → OnDevice gpu program points i v)
  | .error e => Fails proj direction points e

/-- The blocks in flight, from point `a` to point `b`, the oldest first. -/
def Queue (gpu : GpuContext) (program : GpuProgram α) (points : Array (α × α)) (chunk : ℕ) : List (ℤ × Flight) → ℕ → ℕ → Prop
  | [], a, b => a = b
  | (start, f) :: l, a, b => start = a ∧ a < points.size ∧
      (∃ room : Room, (chunk : ℤ) ≤ room.points ∧
        Sent gpu.link.precision gpu.pipeline program.encode (Source (points.extract a (min (a + chunk) points.size))) (min (a + chunk) points.size - a) room f) ∧
      Queue gpu program points chunk l (min (a + chunk) points.size) b

theorem w1_queue_push (chunk : ℕ) (l : List (ℤ × Flight)) (a b : ℕ) (f : Flight) (q : Queue gpu program points chunk l a b) (hb : b < points.size)
    (hf : ∃ room : Room, (chunk : ℤ) ≤ room.points ∧
        Sent gpu.link.precision gpu.pipeline program.encode (Source (points.extract b (min (b + chunk) points.size))) (min (b + chunk) points.size - b) room f) :
    Queue gpu program points chunk (l ++ [((b : ℤ), f)]) a (min (b + chunk) points.size) := by
  induction l generalizing a with
  | nil =>
    have : a = b := q
    subst this
    exact ⟨rfl, hb, hf, rfl⟩
  | cons x l ih => exact ⟨q.1, q.2.1, q.2.2.1, ih _ q.2.2.2⟩

theorem w1_queue_le (chunk : ℕ) (l : List (ℤ × Flight)) (a b : ℕ) (q : Queue gpu program points chunk l a b) : a ≤ b := by
  induction l generalizing a with
  | nil => exact le_of_eq q
  | cons x l ih =>
    have := ih _ q.2.2.2
    have := q.2.1
    omega

/-- The state of the loop: the points settled, the blocks in flight, the next point to send. -/
structure Going (proj : Proj α) (direction : Direction) (gpu : GpuContext) (program : GpuProgram α) (points : Array (α × α)) (chunk slots : ℕ)
    (s : Array (α × α) × GpuReport × Session × Array (ℤ × Flight) × Option ProjError × ℤ × ℤ × Option String) (settled next : ℕ) : Prop where
  upto : s.2.2.2.2.2.1 = settled
  sent : s.2.2.2.2.2.2.1 = next
  bound : next ≤ points.size
  core : Core proj direction gpu program points s.1 s.2.1 s.2.2.2.2.1 settled
  queue : Queue gpu program points chunk s.2.2.2.1.toList settled next
  ready : Open program.encode s.2.2.1
  context : s.2.2.1.context = { gpu with pool := #[] }
  capacity : s.2.2.1.capacity = chunk
  tally : s.2.2.1.free.size + s.2.2.2.1.size = slots
  failed : s.2.2.2.2.2.2.2 = none

theorem w1_each (points : Array (α × α)) :
    (forIn points PUnit.unit fun point _ => (pure (ForInStep.yield PUnit.unit) : Except ProjError (ForInStep PUnit))) = .ok PUnit.unit := by
  rw [← Array.forIn_toList]
  induction points.toList with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons]; exact ih

/-- When the whole call goes to the processor, and with which reason: too few points, no program for the device or only an affine one, no session. -/
theorem w1_convert_cpu (points : Array (α × α)) :
    ((points.size : ℤ) < gpu.options.min_points → proj.convert_array_gpu_in points direction gpu = all_on_cpu proj points direction default .TooFewPoints) ∧
    (gpu.options.min_points ≤ (points.size : ℤ) → (∀ p, proj.gpu_program direction = some p → p.has_projection = false) →
      proj.convert_array_gpu_in points direction gpu = all_on_cpu proj points direction default .Unsupported) ∧
    ∀ p why, gpu.options.min_points ≤ (points.size : ℤ) → proj.gpu_program direction = some p → p.has_projection = true →
      gpu.session p.encode points.size (min (Int.tdiv (points.size + gpu.chunk_points - 1) gpu.chunk_points) 2) = .error why →
      proj.convert_array_gpu_in points direction gpu = all_on_cpu proj points direction default (.Device why) := by
  refine ⟨fun h => ?_, fun h hp => ?_, fun p why h hp hq hs => ?_⟩
  · unfold Proj.convert_array_gpu_in
    dsimp only
    rw [ite_eq_left (show Int.ofNat points.size < (gpu.options' (α := α)).min_points from h)]
    generalize all_on_cpu proj points direction default .TooFewPoints = r
    cases r <;> rfl
  · unfold Proj.convert_array_gpu_in
    dsimp only
    rw [ite_eq_right (show ¬ Int.ofNat points.size < (gpu.options' (α := α)).min_points from not_lt.2 h)]
    cases hg : proj.gpu_program direction with
    | none =>
      dsimp only
      generalize all_on_cpu proj points direction default .Unsupported = r
      cases r <;> rfl
    | some p =>
      dsimp only
      rw [ite_eq_right (by rw [hp p hg]; simp)]
      generalize all_on_cpu proj points direction default .Unsupported = r
      cases r <;> rfl
  · unfold Proj.convert_array_gpu_in
    dsimp only
    rw [ite_eq_right (show ¬ Int.ofNat points.size < (gpu.options' (α := α)).min_points from not_lt.2 h)]
    rw [hp]
    dsimp only
    rw [ite_eq_left hq]
    simp only [bind, Except.bind]
    rw [w1_each]
    dsimp only
    rw [show gpu.session p.encode (Int.ofNat points.size) (Rs.imin (Int.tdiv (Int.ofNat points.size + gpu.chunk_points' (α := α) - 1) (gpu.chunk_points' (α := α))) (IN_FLIGHT (α := α))) = .error why from hs]
    dsimp only
    generalize all_on_cpu proj points direction default (.Device why) = r
    cases r <;> rfl

/-- The call that opens a session. -/
theorem w1_convert (points : Array (α × α)) (chunk : 1 ≤ gpu.chunk_points) (long : (points.size : ℤ) ≤ 499999 * gpu.chunk_points)
    (h : gpu.options.min_points ≤ (points.size : ℤ)) (hp : proj.gpu_program direction = some program) (hq : program.has_projection = true)
    (session : Session) (hs : gpu.session program.encode points.size (min (Int.tdiv (points.size + gpu.chunk_points - 1) gpu.chunk_points) 2) = .ok session)
    (ready : Open program.encode session) (context : session.context = { gpu with pool := #[] }) (capacity : session.capacity = max 1 (min (points.size : ℤ) gpu.chunk_points))
    (free : (session.free.size : ℤ) = min (Int.tdiv (points.size + gpu.chunk_points - 1) gpu.chunk_points) 2) :
    Given proj direction gpu program points (proj.convert_array_gpu_in points direction gpu) := by
  unfold Proj.convert_array_gpu_in
  dsimp only
  rw [ite_eq_right (show ¬ Int.ofNat points.size < (gpu.options' (α := α)).min_points from not_lt.2 h)]
  rw [hp]
  dsimp only
  rw [ite_eq_left hq]
  simp only [bind, Except.bind]
  rw [w1_each]
  dsimp only
  rw [show gpu.session program.encode (Int.ofNat points.size) (Rs.imin (Int.tdiv (Int.ofNat points.size + gpu.chunk_points' (α := α) - 1) (gpu.chunk_points' (α := α))) (IN_FLIGHT (α := α))) = .ok session from hs]
  dsimp only
  obtain ⟨size, hsize⟩ : ∃ size : ℕ, session.capacity = size := ⟨session.capacity.toNat, by have := ready.capacity; omega⟩
  have size1 : 1 ≤ size := by have := ready.capacity; omega
  have rounds : 2 * ((points.size + size - 1) / size) < 999999 := by
    have : (points.size : ℤ) ≤ 499999 * size := by rw [← hsize, capacity]; omega
    have : (points.size + size - 1) / size < 499999 + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      omega
    omega
  have some_slot : 0 < points.size → 0 < session.free.size := by
    intro z
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at free
    have : 1 ≤ ((points.size : ℤ) + gpu.chunk_points - 1) / gpu.chunk_points := by
      rw [Int.le_ediv_iff_mul_le (by omega)]; omega
    omega
  have start : Core proj direction gpu program points points default none 0 :=
    ⟨rfl, by omega, fun _ _ => rfl, rfl, ⟨le_rfl, le_rfl⟩, fun _ i hi => by omega, fun e he => (by cases he)⟩
  refine w1_while_bind (Given proj direction gpu program points) _ _ _ _ (fun s => ∃ settled next, Going proj direction gpu program points size session.free.size s settled next)
    (fun s => ∃ settled : ℕ, s.2.2.2.2.2.1 = settled ∧ Core proj direction gpu program points s.1 s.2.1 s.2.2.2.2.1 settled ∧ (s.2.2.2.2.2.2.2 = none → settled = points.size))
    (Fails proj direction points) (fun s => 2 * ((points.size - s.2.2.2.2.2.2.1.toNat + size - 1) / size) + s.2.2.2.1.size)
    ⟨0, 0, rfl, rfl, by omega, start, rfl, ready, context, hsize, by simp, rfl⟩ (by simp [Rs.loopFuel]; omega) ?_ (fun e he => he) ?_
  · rintro ⟨pts, report, session', flights, narrowing, settled', next', failed⟩ ⟨settled, e1, core, e2⟩
    dsimp only at e1 core e2 ⊢
    subst e1
    cases failed with
    | none =>
      have := e2 rfl
      subst this
      cases narrowing with
      | some e => exact core.narrow e rfl
      | none => exact ⟨rfl, core.size, core.counts, core.positive.1, core.positive.2, core.done rfl⟩
    | some why =>
      dsimp only
      rw [show Rs.slice pts (settled : ℤ) (Int.ofNat pts.size) = points.extract settled points.size from by rw [core.size]; exact core.run settled points.size le_rfl]
      cases hc : cpu_block proj (points.extract settled points.size) direction narrowing with
      | error e => exact w1_cpu_error points settled points.size core.bound le_rfl e narrowing hc
      | ok q =>
        obtain ⟨w, kept⟩ := q
        have last := core.cpu points.size core.bound le_rfl (.Device why) w kept hc
        dsimp only
        cases kept with
        | some e => exact last.narrow e rfl
        | none => exact ⟨rfl, last.size, last.counts, last.positive.1, last.positive.2, last.done rfl⟩
  · rintro i ⟨pts, report, session', flights, narrowing, settled', next', failed⟩ ⟨settled, next, g⟩
    obtain ⟨g1, g2, g3, core, queue, rdy, ctx, cap, slots, g4⟩ := g
    dsimp only at g1 g2 g3 core queue rdy ctx cap slots g4 ⊢
    subst g1 g2 g4
    have le := w1_queue_le _ _ _ _ queue
    have capa : session.capacity' (α := α) = size := hsize
    rw [capa]
    by_cases c : (next : ℤ) < Int.ofNat points.size ∧ session'.has_room (α := α) = true
    · rw [ite_eq_left c]
      obtain ⟨stop, hstop⟩ : ∃ stop, stop = min (next + size) points.size := ⟨_, rfl⟩
      have c1 : next < points.size := by have := c.1; simpa using this
      have s1 : Rs.imin ((next : ℤ) + size) (Int.ofNat points.size) = (stop : ℤ) := by unfold Rs.imin; rw [hstop]; simp
      have s2 : (stop : ℤ) - next = ((stop - next : ℕ) : ℤ) := by omega
      rw [s1, s2, core.run next stop le]
      simp only [Except.toOption, Option.getD]
      rw [show (fun i : ℤ => #[(Rs.idx (points.extract next stop) i).1, (Rs.idx (points.extract next stop) i).2]) = Source (points.extract next stop) from rfl]
      cases hsend : session'.send (Source (points.extract next stop)) ((stop - next : ℕ) : ℤ) with
      | error why => exact ⟨settled, rfl, core, fun z => by cases z⟩
      | ok q =>
        obtain ⟨f, r⟩ := q
        obtain ⟨t1, t2, t3, room, t4, t5⟩ := (w1_send session' program.encode _ _ rdy).2.2 f r hsend
        dsimp only [Except.map]
        have pl : session'.context.link.precision = gpu.link.precision ∧ session'.context.pipeline = gpu.pipeline := by rw [ctx]; exact ⟨rfl, rfl⟩
        rw [pl.1, pl.2] at t5
        refine ⟨⟨settled, stop, rfl, rfl, by omega, core, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
        · rw [Array.toList_push, hstop]
          exact w1_queue_push size _ _ _ f queue c1 ⟨room, by rw [← cap]; exact t4, by rw [← hstop]; exact t5⟩
        · rw [t3]; exact w1_open_pop session' _ rdy
        · rw [t3]; exact ctx
        · rw [t3]; exact cap
        · rw [t3]; simp; omega
        · simp only [Int.toNat_natCast, Array.size_push]
          have : (points.size - stop + size - 1) / size + 1 ≤ (points.size - next + size - 1) / size := by
            rcases le_total (next + size) points.size with d | d
            · rw [show points.size - next + size - 1 = (points.size - stop + size - 1) + size by omega, Nat.add_div_right _ (by omega)]
            · rw [show points.size - stop + size - 1 = size - 1 by omega, Nat.div_eq_of_lt (by omega), Nat.le_div_iff_mul_le (by omega)]
              omega
          omega
    · rw [ite_eq_right c]
      by_cases z : flights.size = 0
      · have e := Array.eq_empty_of_size_eq_zero z
        subst e
        rw [ite_eq_left (by rfl)]
        refine ⟨settled, rfl, core, fun _ => ?_⟩
        have q : settled = next := queue
        by_contra w
        refine c ⟨by simp; omega, (w1_has_room session').2 ?_⟩
        have := some_slot (by omega)
        simp at slots
        omega
      · rw [ite_eq_right (by simpa [Array.isEmpty_iff] using fun q => z (by rw [q]; rfl))]
        obtain ⟨⟨first, f⟩, others, hl⟩ : ∃ x l, flights.toList = x :: l := by
          cases hl : flights.toList with
          | nil => exact absurd (by rw [← Array.length_toList, hl]; rfl) z
          | cons x l => exact ⟨x, l, rfl⟩
        rw [hl] at queue
        obtain ⟨q1, q2, ⟨room, q3, q4⟩, q5⟩ := queue
        subst q1
        have i0 : Rs.idx flights 0 = ((settled : ℤ), f) := by
          have : flights = (((settled : ℤ), f) :: others).toArray := by rw [← hl]
          rw [this]; rfl
        have er : (flights.eraseIdxIfInBounds (Int.toNat 0)).toList = others := by
          have : flights = (((settled : ℤ), f) :: others).toArray := by rw [← hl]
          rw [this]; simp
        rw [i0]
        dsimp only
        obtain ⟨stop, hstop⟩ : ∃ stop, stop = min (settled + size) points.size := ⟨_, rfl⟩
        have s1 : Rs.imin ((settled : ℤ) + size) (Int.ofNat points.size) = (stop : ℤ) := by unfold Rs.imin; rw [hstop]; simp
        rw [← hstop] at q4 q5
        have pl : session'.context.link.precision = gpu.link.precision ∧ session'.context.pipeline = gpu.pipeline := by rw [ctx]; exact ⟨rfl, rfl⟩
        rw [s1, core.run settled stop le_rfl]
        have es : (flights.eraseIdxIfInBounds (Int.toNat 0)).size + 1 = flights.size := by
          rw [← Array.length_toList, er, ← Array.length_toList (xs := flights), hl]; simp
        cases hrec : session'.receive (α := α) f with
        | error why => exact ⟨settled, rfl, core, fun z => by cases z⟩
        | ok q =>
          obtain ⟨⟨block, bytes⟩, r⟩ := q
          obtain ⟨t1, t2, -, t3, t4⟩ := w1_receive session' program.encode _ _ room f rdy (by rw [cap]; exact q3) (by rw [pl.1, pl.2]; exact q4) block bytes r hrec
          rw [pl.1, pl.2] at t3
          dsimp only [Except.map]
          have goes : ∀ (pts' : Array (α × α)) (report' : GpuReport) (narrowing' : Option ProjError), Core proj direction gpu program points pts' report' narrowing' stop →
              (∃ a b, Going proj direction gpu program points size session.free.size
                (pts', report', r, flights.eraseIdxIfInBounds (Int.toNat 0), narrowing', (stop : ℤ), (next : ℤ), none) a b) := by
            intro pts' report' narrowing' core'
            refine ⟨stop, next, rfl, rfl, g3, core', by rw [er]; exact q5, t1, by rw [t2]; exact ctx, by rw [t2]; exact cap, ?_, rfl⟩
            rw [t2]
            simp only [Array.size_push]
            omega
          cases block with
          | Done =>
            obtain ⟨t5, t6⟩ := t3 rfl
            have ext : (points.extract settled stop).size = stop - settled := by simp; omega
            have pr : session'.precision (α := α) = gpu.link.precision := pl.1
            rw [pr]
            obtain ⟨out, o1, o2, o3⟩ := w1_land (points.extract settled stop) bytes gpu.link.precision (share (α := α) (gpu.threads (α := α)) ((stop : ℤ) - settled)) (by rw [t5, ext])
            dsimp only
            rw [o1]
            dsimp only
            refine ⟨goes _ _ _ (core.device stop (by omega) (by omega) bytes out (by omega) ?_ (fun k hk => o3 k (by omega))), by dsimp only; omega⟩
            unfold FromDevice
            rw [ext]; exact t6
          | Flagged =>
            dsimp only
            cases hc : cpu_block proj (points.extract settled stop) direction narrowing with
            | error e => exact w1_cpu_error points settled stop (by omega) (by omega) e narrowing hc
            | ok q =>
              obtain ⟨w, kept⟩ := q
              exact ⟨goes _ _ _ (core.cpu stop (by omega) (by omega) .Flagged w kept hc), by dsimp only; omega⟩

theorem w1_encode_four (program : GpuProgram α) : ∀ i ∈ program.encode.instructions, i.size = 4 := by
  unfold GpuProgram.encode
  dsimp only
  refine LotC.array_inv program.ops (#[], #[]) _ (fun _ s => ∀ i ∈ s.1, Array.size i = 4) (fun s => ∀ i ∈ s.1, Array.size i = 4) (by simp) (fun s h => h) ?_
  intro k hk s h
  refine .inr ⟨_, rfl, fun i hi => ?_⟩
  rcases Array.mem_push.1 hi with q | q
  · exact h i q
  · rw [q]; rfl

/-- The whole call, for any answers of the device: errors reported, dispatches refused, buffers that do not map, blocks flagged. The pool of the context holds slots whose buffers are what they say,
as a new context does and as a session leaves it. The points are fewer than half a million blocks, the bound of the loops of the model.
Either the whole call is that of the processor, with its reason, or every point is the answer of the device for its own block or that of the processor (`Given`). -/
theorem w1_convert_in (points : Array (α × α)) (pool : Clean gpu.pool gpu.pipeline) (chunk : 1 ≤ gpu.chunk_points) (long : (points.size : ℤ) ≤ 499999 * gpu.chunk_points) :
    (∃ why, proj.convert_array_gpu_in points direction gpu = all_on_cpu proj points direction default why) ∨
      ∃ program, proj.gpu_program direction = some program ∧ program.has_projection = true ∧ gpu.options.min_points ≤ (points.size : ℤ) ∧
        Given proj direction gpu program points (proj.convert_array_gpu_in points direction gpu) := by
  obtain ⟨c1, c2, c3⟩ := w1_convert_cpu (proj := proj) (direction := direction) (gpu := gpu) points
  by_cases h : (points.size : ℤ) < gpu.options.min_points
  · exact .inl ⟨_, c1 h⟩
  · by_cases hp : ∀ p, proj.gpu_program direction = some p → p.has_projection = false
    · exact .inl ⟨_, c2 (not_lt.1 h) hp⟩
    · simp only [not_forall, Bool.not_eq_false] at hp
      obtain ⟨program, h1, h2⟩ := hp
      have slots : 0 ≤ min (Int.tdiv ((points.size : ℤ) + gpu.chunk_points - 1) gpu.chunk_points) 2 := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
        exact le_min (Int.ediv_nonneg (by omega) (by omega)) (by norm_num)
      have := w1_session gpu program.encode points.size (min (Int.tdiv (points.size + gpu.chunk_points - 1) gpu.chunk_points) 2) pool slots
        (lt_of_le_of_lt (min_le_right _ _) (by simp [Rs.loopFuel])) (w1_encode_four program)
      cases hs : gpu.session program.encode points.size (min (Int.tdiv (points.size + gpu.chunk_points - 1) gpu.chunk_points) 2) with
      | error why => exact .inl ⟨_, c3 program why (not_lt.1 h) h1 h2 hs⟩
      | ok session =>
        rw [hs] at this
        obtain ⟨s1, s2, s3, s4, -⟩ := this
        exact .inr ⟨program, h1, h2, not_lt.1 h, w1_convert points chunk long (not_lt.1 h) h1 h2 session hs s1 s4 s2 s3⟩

/-- A point done on the processor is what the transform gives for that point alone, when the batch of the transform does what the transform does on a point alone. -/
theorem w1_on_cpu (points : Array (α × α)) (same : T6Convert.T6BatchSame proj direction) (i : ℕ) (v p : α × α) (h : OnCpu proj direction points i v) (hp : points[i]? = some p) :
    T6Convert.T6One proj direction p = .ok v := by
  obtain ⟨start, stop, out, h1, h2, h3, h4, h5⟩ := h
  have := T6Convert.t6_fill_array proj (points.extract start stop) direction (.inr same)
  rw [h4] at this
  obtain ⟨q, q1, q2⟩ := this.2.2 (i - start) p (by
    rw [Array.getElem?_extract, ite_eq_left (by omega), show start + (i - start) = i by omega]; exact hp)
  dsimp only at q2
  rw [h5] at q2
  injection q2 with q2
  rw [q2]; exact q1

/-- By definition: `convert_array_gpu` is the forward way of `convert_array_gpu_in`. -/
theorem w1_convert_forward (points : Array (α × α)) : proj.convert_array_gpu points gpu = proj.convert_array_gpu_in points .Forward gpu := by
  unfold Proj.convert_array_gpu
  dsimp only
  generalize proj.convert_array_gpu_in points .Forward gpu = r
  cases r <;> rfl

/-- The time of the dispatches. There is one only when the transform has a program for the device and a session opens; the points are the first ones, at most the block of the context;
the time is that of the clock, in seconds from milliseconds, shared between the repeats. -/
theorem w1_dispatch_seconds (points : Array (α × α)) (repeats count : ℤ) (seconds : α) (pool : Clean gpu.pool gpu.pipeline)
    (h : proj.gpu_dispatch_seconds points direction gpu repeats = some (count, seconds)) :
    ∃ program session, proj.gpu_program direction = some program ∧ count = min (points.size : ℤ) gpu.chunk_points ∧ gpu.session program.encode count 1 = .ok session ∧
      seconds = ((Num.ofInt (Gen.outside.elapsed (α := α) 1) : α) / (1000.0 : α)) / (Num.ofInt repeats : α) := by
  unfold Proj.gpu_dispatch_seconds at h
  dsimp only at h
  cases hp : proj.gpu_program direction with
  | none => rw [hp] at h; cases h
  | some program =>
    rw [hp] at h
    simp only [bind, Option.bind] at h
    have e : Rs.imin (Int.ofNat points.size) (gpu.chunk_points' (α := α)) = min (points.size : ℤ) gpu.chunk_points := rfl
    rw [e] at h
    have op := w1_session gpu program.encode (min (points.size : ℤ) gpu.chunk_points) 1 pool (by norm_num) (by simp [Rs.loopFuel]) (w1_encode_four program)
    cases hs : gpu.session program.encode (min (points.size : ℤ) gpu.chunk_points) 1 with
    | error why => rw [hs] at h; cases h
    | ok session =>
      rw [hs] at h op
      dsimp only [Except.toOption] at h
      generalize Array.map _ (Rs.slice points 0 (min (points.size : ℤ) gpu.chunk_points)) = block at h
      cases h1 : session.time_dispatches block 1 with
      | error why => rw [h1] at h; cases h
      | ok a =>
        obtain ⟨a, s1⟩ := a
        rw [h1] at h
        dsimp only [Except.map] at h
        obtain ⟨-, -, o1, -⟩ := w1_time_dispatches session program.encode block 1 op.1 a s1 h1
        cases h2 : s1.time_dispatches block repeats with
        | error why => rw [h2] at h; cases h
        | ok b =>
          obtain ⟨b, s2⟩ := b
          rw [h2] at h
          obtain ⟨-, -, -, -, -, o2⟩ := w1_time_dispatches s1 program.encode block repeats o1 b s2 h2
          injection h with h
          injection h with h3 h4
          exact ⟨program, session, rfl, h3.symm, by rw [← h3]; exact hs, by rw [← h4, o2]⟩

end ProjModel.W1Convert
