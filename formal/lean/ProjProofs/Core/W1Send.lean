import ProjProofs.Core.W1Slot

/-! # A slot of the device: its buffers always hold what it says they hold -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Send

open Gen.gpu.device Gen.gpu.program Gen.gpu.shader Gen.outside W1Slot

variable {α : Type} [Num α]

/-- The buffers of a slot have the sizes of its room, and begin with the constants, the instructions and the header it says it has loaded. -/
structure Fit (s : Slot) : Prop where
  points : 0 ≤ s.room.points
  room_params : 0 ≤ s.room.params
  room_program : 0 ≤ s.room.program
  input : (s.input.size : ℤ) = s.room.points * 16
  output : (s.output.size : ℤ) = s.room.points * 16
  params : (s.params.size : ℤ) = s.room.params
  instructions : (s.instructions.size : ℤ) = s.room.program
  count : s.count.size = 16
  constants : Front s.loaded.constants s.params
  program : Front (Listing s.loaded.instructions) s.instructions
  header : Front (Words s.loaded.header) s.count

theorem w1_failed (link : Link) (before : ℤ) (step : String) (work : ℤ) :
    Link.failed (α := α) link before step work = if (Rs.World.gpuReports step work).1 > before then .error (Rs.World.gpuReports step work).2 else .ok () := by
  unfold Link.failed gpu_reports
  rfl

theorem w1_failures (link : Link) (step : String) (work : ℤ) : Link.failures (α := α) link step work = (Rs.World.gpuReports step work).1 := rfl

/-- The wait for a submission gives the error of the device, and nothing without a submission. -/
theorem w1_wait (link : Link) (submission : Option ℤ) :
    Link.wait (α := α) link submission = match submission.bind Rs.World.gpuWaited with | some e => .error e | none => .ok () := by
  unfold Link.wait gpu_waited
  cases submission with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    cases Rs.World.gpuWaited n <;> rfl

theorem w1_mapped (answer : Option String) : mapped (α := α) answer = .ok () ↔ answer = none := by
  unfold mapped
  cases answer <;> simp

/-- A new slot: buffers of zeros of the sizes asked, a buffer to read back exactly when the output does not map, nothing loaded.
It fails exactly when the device reported an error while it was built, and with that error. -/
theorem w1_slot_new (link : Link) (pipeline : Pipeline) (room : Room) (work : ℤ) (h0 : 0 ≤ room.points) (h1 : 0 ≤ room.params) (h2 : 0 ≤ room.program) :
    (∀ s, Slot.new (α := α) link pipeline room work = .ok s → Fit s ∧ s.room = room ∧ s.pipeline = pipeline ∧ s.remap = none ∧ s.scratch = #[] ∧
        (s.read = none ↔ link.transfer = .Mapped) ∧ ∀ r, s.read = some r → r.size = s.output.size) ∧
      ∀ e, Slot.new (α := α) link pipeline room work = .error e ↔
        (Rs.World.gpuReports "a slot" work).1 > (Rs.World.gpuReports "before a slot" work).1 ∧ e = (Rs.World.gpuReports "a slot" work).2 := by
  unfold Slot.new
  dsimp only
  rw [w1_failed, w1_failures]
  by_cases c : (Rs.World.gpuReports "a slot" work).1 > (Rs.World.gpuReports "before a slot" work).1
  · rw [if_pos c]
    refine ⟨fun s h => (by cases h), fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h; exact ⟨c, rfl⟩
    · rw [h.2]; rfl
  · rw [if_neg c]
    refine ⟨fun s h => ?_, fun e => ⟨fun h => (by cases h), fun h => absurd h.1 c⟩⟩
    have b0 : ∀ n : ℤ, (buffer (α := α) n) = Array.replicate n.toNat 0 := fun n => rfl
    injection h with h
    subst h
    refine ⟨⟨h0, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [b0, POINT]; omega
    · simp [b0, POINT]; omega
    · simp [b0]; omega
    · simp [b0]; omega
    · simp [b0]
    · simp [Front]
    · simp [Front, Listing]
    · have w : Words #[0, 0, 0, 0] = Array.replicate 16 0 := by apply Array.toList_inj.1; simp [Words, Word, Rs.wrapU, List.replicate]
      show Front (Words #[0, 0, 0, 0]) (Array.replicate 16 0)
      rw [w]
      simp [Front]
    · cases link with
      | mk p t n => cases t <;> simp
    · intro r hr
      cases link with
      | mk p t n =>
        cases t
        · simp at hr
        · simp at hr; subst hr; rfl

theorem w1_load_eq (s : Slot) (link : Link) (program : Encoded α) :
    let bytes := Constants link.precision program.constants
    let s1 : Slot := if s.loaded.constants ≠ bytes then { s with params := uploaded (α := α) s.params bytes, loaded := { s.loaded with constants := bytes } } else s
    Slot.load s link program =
      if s1.loaded.instructions ≠ program.instructions then
        { s1 with instructions := uploaded (α := α) s1.instructions (Listing program.instructions), loaded := { s1.loaded with instructions := program.instructions } }
      else s1 := by
  intro bytes s1
  unfold Slot.load
  dsimp only
  have e1 : ∀ body, (∀ v b, body v b = ForInStep.yield (b ++ Constant link.precision v)) → (forIn (m := Id) program.constants (#[] : Array ℤ) body) = bytes := by
    intro body hb
    rw [← Array.forIn_toList]
    refine (w1_append program.constants.toList (Constant link.precision) #[] body hb).trans ?_
    simp [bytes, Constants]
  have e2 : ∀ body, (∀ v b, body v b = ForInStep.yield (b ++ Words v)) → (forIn (m := Id) program.instructions (#[] : Array ℤ) body) = Listing program.instructions := by
    intro body hb
    rw [← Array.forIn_toList]
    refine (w1_append program.instructions.toList Words #[] body hb).trans ?_
    simp [Listing]
    rfl
  rw [Id.run, e1 _ (by
    intro v b
    cases link with
    | mk p t n =>
      cases p
      · rfl
      · show ForInStep.yield (b ++ single_bytes _ ++ single_bytes _) = _
        rw [Array.append_assoc]; rfl)]
  show (if s.loaded.constants ≠ bytes then _ else _) = _
  rw [e2 _ (by intro v b; rw [w1_word_bytes]; rfl)]
  by_cases c : s.loaded.constants = bytes
  · have q : s1 = s := by simp [s1, c]
    rw [q, if_neg (by simpa using c)]
    by_cases d : s.loaded.instructions = program.instructions
    · simp [d]; rfl
    · simp [d]; rfl
  · rw [if_pos c]
    have q : s1 = { s with params := uploaded (α := α) s.params bytes, loaded := { s.loaded with constants := bytes } } := by simp [s1, c]
    rw [q]
    by_cases d : s.loaded.instructions = program.instructions
    · simp [d]; rfl
    · simp [d]; rfl

/-- After a program is loaded, the buffers begin with its constants and instructions, sent only when they were not there already; the rest of the slot is as before. -/
theorem w1_load (s : Slot) (link : Link) (program : Encoded α) (fit : Fit s) (four : ∀ i ∈ program.instructions, i.size = 4)
    (h1 : (program.constants.size : ℤ) * 8 ≤ s.room.params) (h2 : (program.instructions.size : ℤ) * 16 ≤ s.room.program) :
    let r := Slot.load s link program
    Fit r ∧ r.loaded.constants = Constants link.precision program.constants ∧ r.loaded.instructions = program.instructions ∧
      r.room = s.room ∧ r.pipeline = s.pipeline ∧ r.input = s.input ∧ r.output = s.output ∧ r.read = s.read ∧ r.count = s.count ∧ r.remap = s.remap ∧ r.scratch = s.scratch := by
  intro r
  have key := w1_load_eq s link program
  dsimp only at key
  have u1 := w1_uploaded (α := α) s.params (Constants link.precision program.constants) (by rw [w1_constants_size]; have := fit.params; omega)
  have u2 := w1_uploaded (α := α) s.instructions (Listing program.instructions) (by rw [w1_instructions_size _ four]; have := fit.instructions; omega)
  show Fit r ∧ _
  have hr : r = _ := key
  rw [hr]
  clear key hr r
  by_cases c : s.loaded.constants = Constants link.precision program.constants
  · rw [if_neg (show ¬ s.loaded.constants ≠ Constants link.precision program.constants from not_not.2 c)]
    by_cases d : s.loaded.instructions = program.instructions
    · rw [if_neg (by simpa using d)]
      exact ⟨fit, c, d, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_pos d]
      exact ⟨{ fit with instructions := by rw [u2.1]; exact fit.instructions, program := u2.2 }, c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_pos (show s.loaded.constants ≠ Constants link.precision program.constants from c)]
    by_cases d : s.loaded.instructions = program.instructions
    · rw [if_neg (by simpa using d)]
      exact ⟨{ fit with params := by rw [u1.1]; exact fit.params, constants := u1.2 }, rfl, d, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_pos d]
      exact ⟨{ fit with params := by rw [u1.1]; exact fit.params, constants := u1.2, instructions := by rw [u2.1]; exact fit.instructions, program := u2.2 },
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The error, if any, that stops the write of `bytes` bytes. -/
def WriteError (link : Link) (s : Slot) (size : ℤ) : Option String :=
  if link.transfer = .Mapped then
    (match s.remap with
      | some answer => (Rs.World.gpuPolled s.input).or answer
      | none => none).or (Rs.World.gpuViewed s.input)
  else if size = 0 then some "an empty block" else if Rs.World.gpuUploads size = true then none else some "the device refused the upload"

/-- What a write does: it fails exactly with `WriteError`; else the input begins with the bytes of the points, in order, and nothing else of the buffers moves. -/
theorem w1_write (s : Slot) (link : Link) (source : ℤ → Array α) (count : ℕ) :
    s.write link source count = match WriteError link s (count * 16) with
      | some e => .error e
      | none => .ok { s with scratch := Points link.precision source count, remap := (if link.transfer = .Mapped then none else s.remap), input := uploaded (α := α) s.input (Points link.precision source count) } := by
  unfold Slot.write WriteError gpu_polled gpu_viewed gpu_uploads
  dsimp only
  rw [w1_fill]
  by_cases c : link.transfer = .Mapped
  · rw [if_pos c, if_pos c, if_pos c]
    cases hm : s.remap with
    | none =>
      cases hv : Rs.World.gpuViewed s.input with
      | none => simp [hv]; rfl
      | some e => simp [hv]; rfl
    | some answer =>
      cases hp : Rs.World.gpuPolled s.input with
      | some e => simp [hp]; rfl
      | none =>
        cases answer with
        | some e => simp [hp]; rfl
        | none =>
          cases hv : Rs.World.gpuViewed s.input with
          | none => simp [hp, hv]; rfl
          | some e => simp [hp, hv]; rfl
  · rw [if_neg c, if_neg c, if_neg c]
    have p : (POINT (α := α)) = 16 := rfl
    rw [p]
    by_cases z : (count : ℤ) * 16 = 0
    · rw [if_pos z, if_pos z]; rfl
    · rw [if_neg z, if_neg z]
      by_cases u : Rs.World.gpuUploads ((count : ℤ) * 16) = true
      · simp only [u]; rfl
      · simp only [u]; rfl

/-- A write that succeeds: the slot still holds what it says, and its input begins with the bytes of the points. -/
theorem w1_write_fit (s r : Slot) (link : Link) (source : ℤ → Array α) (count : ℕ) (fit : Fit s) (h : (count : ℤ) ≤ s.room.points)
    (hr : s.write link source count = .ok r) :
    Fit r ∧ Front (Points link.precision source count) r.input ∧ r.room = s.room ∧ r.loaded = s.loaded ∧ r.pipeline = s.pipeline ∧
      r.params = s.params ∧ r.instructions = s.instructions ∧ r.read = s.read ∧ r.output = s.output ∧ r.count = s.count := by
  rw [w1_write] at hr
  cases hw : WriteError link s (count * 16) with
  | some e => rw [hw] at hr; cases hr
  | none =>
    rw [hw] at hr
    injection hr with hr
    subst hr
    have u := w1_uploaded (α := α) s.input (Points link.precision source count) (by rw [w1_points_size]; have := fit.input; omega)
    exact ⟨{ fit with input := by rw [u.1]; exact fit.input }, u.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The header of a block: number of points, the canary that no instruction matches, number of instructions, zero. -/
def Header (instructions count : ℤ) : Array ℤ := #[count, 2 ^ 32 - 1, instructions, 0]

/-- A dispatch that succeeds. The groups of 64 points cover the block and none is started for nothing; the device was given exactly the constants, the instructions, the input
and the header of the slot; the output, the buffer read back and the status word are its answer. -/
theorem w1_dispatch (s r : Slot) (link : Link) (instructions count repeats submission : ℤ) (fit : Fit s)
    (hr : s.dispatch (α := α) link instructions count repeats = .ok (submission, r)) :
    Fit r ∧ 0 ≤ count ∧ count ≤ 2 ^ 32 - 1 ∧ (count ≤ Int.tdiv (count + 64 - 1) 64 * 64 ∧ Int.tdiv (count + 64 - 1) 64 * 64 < count + 64 ∧ Int.tdiv (count + 64 - 1) 64 ≤ 2 ^ 32 - 1) ∧
      r.room = s.room ∧ r.loaded.constants = s.loaded.constants ∧ r.loaded.instructions = s.loaded.instructions ∧ r.pipeline = s.pipeline ∧
      r.params = s.params ∧ r.instructions = s.instructions ∧ r.input = s.input ∧
      Front (Words (Header instructions count)) r.count ∧ Rs.World.gpuSubmitted r.input r.count = some submission ∧
      r.output = sized (α := α) (Rs.World.gpuComputed s.pipeline.shader s.pipeline.entry r.params r.instructions r.input r.count repeats).1 s.output.size ∧
      r.status_read = sized (α := α) (Rs.World.gpuComputed s.pipeline.shader s.pipeline.entry r.params r.instructions r.input r.count repeats).2 16 ∧
      r.read = s.read.map (fun _ => r.output) := by
  unfold Slot.dispatch at hr
  dsimp only at hr
  by_cases c : 0 ≤ count ∧ count ≤ 2 ^ 32 - 1
  · rw [if_pos c] at hr
    have g : (GROUP (α := α)) = 64 := rfl
    have p : (POINT (α := α)) = 16 := rfl
    have t : 0 ≤ Int.tdiv (count + 64 - 1) 64 ∧ Int.tdiv (count + 64 - 1) 64 ≤ 2 ^ 32 - 1 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      omega
    rw [g, p, if_pos t] at hr
    obtain ⟨s1, h1, f1, w1⟩ : ∃ s1 : Slot, s1 = (if s.loaded.header ≠ Header instructions count then
        { s with count := uploaded (α := α) s.count (word_bytes (α := α) (Header instructions count)), loaded := { s.loaded with header := Header instructions count } } else s) ∧
        Fit s1 ∧ Front (Words (Header instructions count)) s1.count := by
      refine ⟨_, rfl, ?_⟩
      by_cases d : s.loaded.header = Header instructions count
      · rw [if_neg (not_not.2 d)]
        exact ⟨fit, d ▸ fit.header⟩
      · rw [if_pos d]
        have u := w1_uploaded (α := α) s.count (word_bytes (α := α) (Header instructions count)) (by rw [w1_word_size, fit.count]; rfl)
        have v : Front (Words (Header instructions count)) (uploaded (α := α) s.count (word_bytes (α := α) (Header instructions count))) := by
          have := u.2
          rw [w1_word_bytes] at this ⊢
          exact this
        exact ⟨{ fit with count := by rw [u.1]; exact fit.count, header := v }, v⟩
    have same : s1.room = s.room ∧ s1.loaded.constants = s.loaded.constants ∧ s1.loaded.instructions = s.loaded.instructions ∧ s1.pipeline = s.pipeline ∧ s1.params = s.params ∧
        s1.instructions = s.instructions ∧ s1.input = s.input ∧ s1.output = s.output ∧ s1.read = s.read := by
      rw [h1]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := same
    have hr' : (do
        let t ← Rs.okOr (Rs.World.gpuSubmitted s1.input s1.count) "the device refused the dispatch"
        let answer := Rs.World.gpuComputed s1.pipeline.shader s1.pipeline.entry s1.params s1.instructions s1.input s1.count repeats
        let output := sized (α := α) answer.1 (Int.ofNat s1.output.size)
        pure (t, ({ s1 with output := output, status_read := sized (α := α) answer.2 16, read := s1.read.map (fun _ => output), remap := (if link.transfer = .Mapped then some (map (α := α) s1.input "write" (s1.room.points * 16)) else s1.remap) } : Slot)) : Except String (ℤ × Slot)) = .ok (submission, r) := by
      rw [← hr, h1]
      by_cases d : s.loaded.header = Header instructions count
      · rw [if_neg (not_not.2 d)]
        have d' : ¬ s.loaded.header ≠ #[count, 2 ^ 32 - 1, instructions, 0] := not_not.2 d
        simp only [Except.mapError, bind, Except.bind, if_neg d', gpu_submitted, gpu_computed]
        cases Rs.World.gpuSubmitted s.input s.count with
        | none => rfl
        | some n =>
          cases hq : s.read <;> by_cases e : link.transfer = .Mapped <;> simp [Rs.okOr, hq, e, pure, Except.pure]
      · rw [if_pos d]
        have d' : s.loaded.header ≠ #[count, 2 ^ 32 - 1, instructions, 0] := d
        simp only [Except.mapError, bind, Except.bind, if_pos d', gpu_submitted, gpu_computed, Header]
        cases Rs.World.gpuSubmitted s.input (uploaded (α := α) s.count (word_bytes (α := α) #[count, 2 ^ 32 - 1, instructions, 0])) with
        | none => rfl
        | some n =>
          cases hq : s.read <;> by_cases e : link.transfer = .Mapped <;> simp [Rs.okOr, hq, e, pure, Except.pure]
    clear hr
    cases hs : Rs.World.gpuSubmitted s1.input s1.count with
    | none => rw [hs] at hr'; cases hr'
    | some n =>
      rw [hs] at hr'
      injection hr' with hr'
      injection hr' with e1 e2
      subst e1 e2
      refine ⟨{ f1 with output := ?_ }, c.1, c.2, ?_, m1, m2, m3, m4, m5, m6, m7, w1, hs, ?_, ?_, ?_⟩
      · show ((sized (α := α) _ ((s1.output.size : ℕ) : ℤ)).size : ℤ) = _
        rw [w1_sized]; exact f1.output
      · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
        omega
      · dsimp only
        rw [m4, m8]; rfl
      · rw [m4]
      · rw [m9]
  · rw [if_neg c] at hr
    cases hr

/-! ## A block from the caller to the device and back -/

/-- `bytes` is the answer of the device for `count` points: it ran the interpreter `pipeline` on buffers that begin with the constants and the instructions of `program`,
the points `source 0`, …, `source (count - 1)` and the header of the block, and `raw` is what it left in its output, cut or filled with zeros to the size of the output. -/
def Answer (precision : Precision) (pipeline : Pipeline) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (output status : Array ℤ) : Prop :=
  ∃ (params instructions input header : Array ℤ) (room : ℕ),
    Front (Constants precision program.constants) params ∧ Front (Listing program.instructions) instructions ∧ Front (Points precision source count) input ∧
    Front (Words (Header program.instructions.size count)) header ∧ count * 16 ≤ room ∧
    output = (sized (α := α) (Rs.World.gpuComputed pipeline.shader pipeline.entry params instructions input header 1).1 room).extract 0 (count * 16) ∧
    status = (sized (α := α) (Rs.World.gpuComputed pipeline.shader pipeline.entry params instructions input header 1).2 16).extract 0 4

/-- What `send` leaves in flight for a block. -/
structure Sent (precision : Precision) (pipeline : Pipeline) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (room : Room) (f : Flight) : Prop where
  fit : Fit f.slot
  room : f.slot.room = room
  shader : f.slot.pipeline = pipeline
  constants : f.slot.loaded.constants = Constants precision program.constants
  instructions : f.slot.loaded.instructions = program.instructions
  size : f.size = count * 16
  read : ∀ b, f.slot.read = some b → b = f.slot.output
  bound : (count : ℤ) ≤ 2 ^ 32 - 1
  answer : Answer precision pipeline program source count (f.slot.output.extract 0 (count * 16)) (f.slot.status_read.extract 0 4)

/-- A block sent: the device got the program loaded in the slot and the points of the block, in order. -/
theorem w1_slot_send (s : Slot) (link : Link) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (f : Flight) (fit : Fit s) (hc : (count : ℤ) ≤ s.room.points)
    (l1 : s.loaded.constants = Constants link.precision program.constants) (l2 : s.loaded.instructions = program.instructions)
    (h : s.send link program.instructions.size source count = .ok f) : Sent link.precision s.pipeline program source count s.room f := by
  unfold Slot.send at h
  dsimp only at h
  cases hw : s.write link source count with
  | error e => rw [hw] at h; cases h
  | ok a =>
    rw [hw] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := w1_write_fit s a link source count fit hc hw
    cases hd : a.dispatch (α := α) link program.instructions.size count 1 with
    | error e =>
      simp only [bind, Except.bind] at h
      rw [hd] at h; cases h
    | ok q =>
      obtain ⟨n, b⟩ := q
      simp only [bind, Except.bind] at h
      rw [hd] at h
      injection h with h
      subst h
      obtain ⟨b1, b2, b3, -, b4, b5, b6, b7, b8, b9, b10, b11, -, b12, b13, b14⟩ := w1_dispatch a b link _ _ _ _ a1 hd
      refine ⟨b1, b4.trans a3, b7.trans a5, ?_, ?_, rfl, ?_, b3, ?_⟩
      · show b.loaded.constants = _
        rw [b5, a4, l1]
      · show b.loaded.instructions = _
        rw [b6, a4, l2]
      · intro r hr
        rw [show (Flight.mk b n _ _ _).slot.read = b.read from rfl, b14] at hr
        cases hq : a.read with
        | none => rw [hq] at hr; cases hr
        | some x => rw [hq] at hr; injection hr with hr; exact hr.symm
      · refine ⟨b.params, b.instructions, b.input, b.count, s.output.size, ?_, ?_, ?_, b11, ?_, ?_, ?_⟩
        · rw [b8, a6, ← l1]; exact fit.constants
        · rw [b9, a7, ← l2]; exact fit.program
        · rw [b10]; exact a2
        · have := fit.output; omega
        · show b.output.extract _ _ = _
          rw [b12, a5, a9]
        · show b.status_read.extract _ _ = _
          rw [b13, a5]

theorem w1_receive_eq (f : Flight) (link : Link) (before : ℤ) : f.receive (α := α) link before =
    match Rs.World.gpuWaited f.submission with
    | some e => .error e
    | none => if (Rs.World.gpuReports "a block" f.submission).1 > before then .error (Rs.World.gpuReports "a block" f.submission).2 else
      match f.data with
      | some e => .error e
      | none => match f.flag with
        | some e => .error e
        | none => match Rs.World.gpuViewed f.slot.status_read with
          | some e => .error e
          | none => if f.slot.status_read.extract 0 4 ≠ #[0, 0, 0, 0] then .ok (f.slot, none) else
            match Rs.World.gpuViewed (Rs.slice (f.slot.read.getD f.slot.output) 0 f.size) with
            | some e => .error e
            | none => .ok (f.slot, some (Rs.slice (f.slot.read.getD f.slot.output) 0 f.size)) := by
  unfold Flight.receive
  dsimp only
  rw [w1_wait, w1_failed]
  simp only [Option.bind_some, gpu_viewed, mapped, bind, Except.bind, pure, Except.pure]
  have e4 : Rs.slice f.slot.status_read 0 4 = f.slot.status_read.extract 0 4 := rfl
  rw [e4]
  cases Rs.World.gpuWaited f.submission with
  | some e => rfl
  | none =>
    by_cases c : (Rs.World.gpuReports "a block" f.submission).1 > before
    · simp only [if_pos c]
    · simp only [if_neg c]
      cases f.data with
      | some e => rfl
      | none =>
        cases f.flag with
        | some e => rfl
        | none =>
          cases Rs.World.gpuViewed f.slot.status_read with
          | some e => rfl
          | none =>
            by_cases z : f.slot.status_read.extract 0 4 = #[0, 0, 0, 0]
            · simp only [z]
              cases f.slot.read with
              | none =>
                cases hv : Rs.World.gpuViewed (Rs.slice f.slot.output 0 f.size) <;> simp [hv, throw, throwThe, MonadExceptOf.throw]
              | some b =>
                cases hv : Rs.World.gpuViewed (Rs.slice b 0 f.size) <;> simp [hv, throw, throwThe, MonadExceptOf.throw]
            · simp [z]

/-- What a flight gives back. It succeeds only when the wait ended, the device had reported no new error, and both buffers mapped. Then the bytes are the answer of the device, whole,
and the status word is zero; without bytes the status word is not zero. The slot comes back as it was. -/
theorem w1_flight_receive (f : Flight) (link : Link) (before : ℤ) (precision : Precision) (pipeline : Pipeline) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (room : Room)
    (sent : Sent precision pipeline program source count room f) (s : Slot) (got : Option (Array ℤ)) (h : f.receive (α := α) link before = .ok (s, got)) :
    s = f.slot ∧ Rs.World.gpuWaited f.submission = none ∧ (Rs.World.gpuReports "a block" f.submission).1 ≤ before ∧ f.data = none ∧ f.flag = none ∧
      ∃ status, (∀ bytes, got = some bytes → status = #[0, 0, 0, 0] ∧ bytes.size = count * 16 ∧ Answer precision pipeline program source count bytes status) ∧
        (got = none → status ≠ #[0, 0, 0, 0] ∧ ∃ output, Answer precision pipeline program source count output status) := by
  rw [w1_receive_eq] at h
  have e5 : Rs.slice (f.slot.read.getD f.slot.output) 0 f.size = f.slot.output.extract 0 (count * 16) := by
    have : f.slot.read.getD f.slot.output = f.slot.output := by
      cases hq : f.slot.read with
      | none => rfl
      | some b => exact sent.read b hq
    rw [this, sent.size]
    show f.slot.output.extract _ _ = _
    congr 1
  rw [e5] at h
  cases hw : Rs.World.gpuWaited f.submission with
  | some e => rw [hw] at h; cases h
  | none =>
    rw [hw] at h
    dsimp only at h
    split at h
    · cases h
    · next c =>
      cases hd : f.data with
      | some e => rw [hd] at h; cases h
      | none =>
        cases hf : f.flag with
        | some e => rw [hd, hf] at h; cases h
        | none =>
          rw [hd, hf] at h
          dsimp only at h
          cases v1 : Rs.World.gpuViewed f.slot.status_read with
          | some e => rw [v1] at h; cases h
          | none =>
            rw [v1] at h
            dsimp only at h
            split at h
            · next z =>
              injection h with h
              injection h with h1 h2
              subst h1 h2
              exact ⟨rfl, rfl, by omega, rfl, rfl, _, fun _ hb => (by cases hb), fun _ => ⟨z, _, sent.answer⟩⟩
            · next z =>
              cases v2 : Rs.World.gpuViewed (f.slot.output.extract 0 (count * 16)) with
              | some e => rw [v2] at h; cases h
              | none =>
                rw [v2] at h
                injection h with h
                injection h with h1 h2
                subst h1 h2
                refine ⟨rfl, rfl, by omega, rfl, rfl, _, fun bytes hb => ⟨not_not.1 z, ?_, ?_⟩, fun hn => (by cases hn)⟩
                · injection hb with hb
                  obtain ⟨_, _, _, _, rm, _, _, _, _, q, e, -⟩ := sent.answer
                  rw [← hb, e]
                  simp [w1_sized]
                  omega
                · injection hb with hb
                  rw [← hb]; exact sent.answer

end ProjModel.W1Send
