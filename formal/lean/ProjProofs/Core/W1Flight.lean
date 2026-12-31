import ProjProofs.Core.W1Session

/-! # Blocks through a session, timed dispatches, and the pool given back -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Flight

open Gen.gpu.device Gen.gpu.program Gen.gpu.shader Gen.outside W1Slot W1Send W1Session

variable {α : Type} [Num α]

/-- By definition: a session has room exactly when a slot is free. -/
theorem w1_has_room (s : Session) : s.has_room (α := α) = true ↔ 0 < s.free.size := by
  unfold Session.has_room
  simp [Array.size_pos_iff]

theorem w1_back {s : Session} (h : 0 < s.free.size) : s.free.back? = some (s.free[s.free.size - 1]'(by omega)) := by
  simp [Array.back?, h]

/-- What a session sends. A block larger than its capacity, or without a free slot, is refused. Otherwise the last free slot leaves with the block, and holds the program and the points. -/
theorem w1_send (session : Session) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (o : Open program session) :
    ((count : ℤ) > session.capacity → session.send source count = .error "block larger than the session") ∧
    ((count : ℤ) ≤ session.capacity → session.free.size = 0 → session.send source count = .error "no free slot") ∧
    ∀ f r, session.send source count = .ok (f, r) → (count : ℤ) ≤ session.capacity ∧ 0 < session.free.size ∧ r = { session with free := session.free.pop } ∧
      ∃ room : Room, session.capacity ≤ room.points ∧ Sent session.context.link.precision session.context.pipeline program source count room f := by
  unfold Session.send
  dsimp only
  refine ⟨fun h => by rw [if_pos h]; rfl, fun h z => ?_, fun f r hr => ?_⟩
  · rw [if_neg (by omega)]
    rw [Array.eq_empty_of_size_eq_zero z]
    rfl
  · by_cases c : (count : ℤ) > session.capacity
    · rw [if_pos c] at hr; cases hr
    · rw [if_neg c] at hr
      by_cases z : session.free.size = 0
      · rw [Array.eq_empty_of_size_eq_zero z] at hr
        cases hr
      · rw [w1_back (by omega)] at hr
        simp only [bind, Except.bind, pure, Except.pure] at hr
        have rdy := o.free _ (Array.getElem_mem (h := by omega) : session.free[session.free.size - 1]'(by omega) ∈ session.free)
        generalize session.free[session.free.size - 1]'(by omega) = s at hr rdy
        cases hs : s.send session.context.link session.instructions source count with
        | error e => rw [hs] at hr; cases hr
        | ok g =>
          rw [hs] at hr
          injection hr with hr
          injection hr with h1 h2
          subst h1
          rw [o.instructions] at hs
          have := w1_slot_send s session.context.link program source count g rdy.fit (by have := rdy.room; omega) rdy.constants rdy.instructions hs
          rw [rdy.shader] at this
          exact ⟨by omega, by omega, h2.symm, s.room, rdy.room, this⟩

theorem w1_open_pop (session : Session) (program : Encoded α) (o : Open program session) : Open program { session with free := session.free.pop } := by
  refine ⟨o.instructions, o.capacity, fun s hs => ?_⟩
  refine o.free s ?_
  obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.1 hs
  rw [Array.getElem_pop] at e
  exact Array.mem_iff_getElem.2 ⟨j, by simp at hj ⊢; omega, e⟩

/-- What a session receives. The slot is free again and still ready for the program. `Done` comes with the whole answer of the device and a zero status word;
`Flagged` comes without bytes, and the status word was not zero. -/
theorem w1_receive (session : Session) (program : Encoded α) (source : ℤ → Array α) (count : ℕ) (room : Room) (f : Flight) (o : Open program session) (hr : session.capacity ≤ room.points)
    (sent : Sent session.context.link.precision session.context.pipeline program source count room f) (block : Block) (bytes : Array ℤ) (r : Session)
    (h : session.receive (α := α) f = .ok ((block, bytes), r)) :
    Open program r ∧ r = { session with free := session.free.push f.slot } ∧
      (Rs.World.gpuReports "a block" f.submission).1 ≤ session.before ∧
      (block = .Done → bytes.size = count * 16 ∧ Answer session.context.link.precision session.context.pipeline program source count bytes #[0, 0, 0, 0]) ∧
      (block = .Flagged → bytes = #[] ∧ ∃ output status, status ≠ #[0, 0, 0, 0] ∧ Answer session.context.link.precision session.context.pipeline program source count output status) := by
  unfold Session.receive at h
  dsimp only at h
  cases hq : f.receive (α := α) session.context.link session.before with
  | error e => rw [hq] at h; cases h
  | ok q =>
    obtain ⟨s, got⟩ := q
    rw [hq] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    injection h with h
    injection h with h1 h2
    obtain ⟨r1, -, r2, -, -, status, r3, r4⟩ := w1_flight_receive f _ _ _ _ program source count room sent s got hq
    subst r1
    refine ⟨?_, h2.symm, r2, ?_, ?_⟩
    · rw [← h2]
      refine ⟨o.instructions, o.capacity, fun x hx => ?_⟩
      rcases Array.mem_push.1 hx with c | c
      · exact o.free x c
      · rw [c]
        exact ⟨sent.fit, sent.shader, sent.constants, sent.instructions, by rw [sent.room]; exact hr⟩
    · intro hb
      cases got with
      | none => injection h1 with h1 _; rw [← h1] at hb; cases hb
      | some b =>
        injection h1 with _ h1
        subst h1
        obtain ⟨a1, a2, a3⟩ := r3 _ rfl
        subst a1
        exact ⟨a2, a3⟩
    · intro hb
      cases got with
      | some b => injection h1 with h1 _; rw [← h1] at hb; cases hb
      | none =>
        injection h1 with _ h1
        obtain ⟨a1, output, a2⟩ := r4 rfl
        exact ⟨h1.symm, output, status, a1, a2⟩

/-- Timed dispatches: the block fits the session and a slot is free; the program runs `repeats` times on the block; the time is that of the clock, in seconds from milliseconds;
the slot is free again and still ready. -/
theorem w1_time_dispatches (session : Session) (program : Encoded α) (points : Array (Array α)) (repeats : ℤ) (o : Open program session) (seconds : α) (r : Session)
    (h : session.time_dispatches points repeats = .ok (seconds, r)) :
    (points.size : ℤ) ≤ session.capacity ∧ 0 < session.free.size ∧ Open program r ∧ r.free.size = session.free.size ∧ r.context = session.context ∧
      seconds = (Num.ofInt (elapsed (α := α) 1) : α) / (1000.0 : α) := by
  unfold Session.time_dispatches at h
  dsimp only at h
  by_cases c : Int.ofNat points.size > session.capacity
  · rw [if_pos c] at h; cases h
  · rw [if_neg c] at h
    by_cases z : session.free.size = 0
    · rw [Array.eq_empty_of_size_eq_zero z] at h
      cases h
    · rw [w1_back (by omega)] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      have rdy := o.free _ (Array.getElem_mem (h := by omega) : session.free[session.free.size - 1]'(by omega) ∈ session.free)
      generalize session.free[session.free.size - 1]'(by omega) = s at h rdy
      have c' : (points.size : ℤ) ≤ session.capacity := by simpa using c
      cases hw : s.write session.context.link (fun i => Rs.idx points i) (Int.ofNat points.size) with
      | error e => rw [hw] at h; cases h
      | ok a =>
        rw [hw] at h
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := w1_write_fit s a _ _ points.size rdy.fit (by have := rdy.room; omega) hw
        dsimp only at h
        cases hd : a.dispatch (α := α) session.context.link session.instructions (Int.ofNat points.size) repeats with
        | error e => rw [hd] at h; cases h
        | ok q =>
          obtain ⟨n, b⟩ := q
          rw [hd] at h
          dsimp only at h
          rw [w1_wait, w1_failed] at h
          simp only [Option.bind_some] at h
          obtain ⟨b1, -, -, -, b4, b5, b6, b7, -⟩ := w1_dispatch a b _ _ _ _ _ a1 hd
          cases hg : Rs.World.gpuWaited n with
          | some e => rw [hg] at h; cases h
          | none =>
            rw [hg] at h
            by_cases y : (Rs.World.gpuReports "a block" n).1 > session.before
            · rw [if_pos y] at h; cases h
            · rw [if_neg y] at h
              injection h with h
              injection h with h1 h2
              refine ⟨c', by omega, ?_, ?_, ?_, h1.symm⟩
              · rw [← h2]
                refine ⟨o.instructions, o.capacity, fun x hx => ?_⟩
                rcases Array.mem_push.1 hx with d | d
                · exact (w1_open_pop session program o).free x d
                · rw [d]
                  exact ⟨b1, by rw [b7, a5]; exact rdy.shader, by rw [b5, a4]; exact rdy.constants, by rw [b6, a4]; exact rdy.instructions, by rw [b4, a3]; exact rdy.room⟩
              · rw [← h2]
                simp
                omega
              · rw [← h2]

theorem w1_sort {β : Type} (key : β → ℤ) (l : List β) :
    let r := l.mergeSort fun x y => Rs.cmpI (key y) (key x) != .gt
    r.Perm l ∧ r.Pairwise fun x y => key y ≤ key x := by
  have e : ∀ x y : β, (Rs.cmpI (key y) (key x) != .gt) = decide (key y ≤ key x) := by
    intro x y
    unfold Rs.cmpI
    rw [Bool.eq_iff_iff]
    simp [compare_le_iff_le]
  simp only [e]
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  refine (List.pairwise_mergeSort (le := fun x y => decide (key y ≤ key x)) (fun a b c h1 h2 => ?_) (fun a b => ?_) l).imp (fun h => by simpa using h)
  · simp at *; omega
  · simp; omega

/-- The end of a session: the context keeps two slots at most, taken among those of its pool and the free ones of the session, and none left out is larger than one it keeps. -/
theorem w1_drop (session : Session) :
    let kept := (session.drop (α := α)).1
    kept.size = min 2 (session.context.pool.size + session.free.size) ∧ (session.drop (α := α)).2 = session ∧
      ∃ out : List Slot, (kept.toList ++ out).Perm (session.context.pool.toList ++ session.free.toList) ∧ ∀ a ∈ kept, ∀ b ∈ out, b.room.points ≤ a.room.points := by
  have e : session.drop (α := α) = (Rs.slice (Rs.sortBy (fun a b : Slot => Rs.cmpI b.room.points a.room.points) (session.context.pool ++ session.free)) 0 2, session) := rfl
  obtain ⟨p, q⟩ := w1_sort (fun s : Slot => s.room.points) (session.context.pool ++ session.free).toList
  rw [e]
  have k : (Rs.slice (Rs.sortBy (fun a b : Slot => Rs.cmpI b.room.points a.room.points) (session.context.pool ++ session.free)) 0 2).toList =
      ((session.context.pool ++ session.free).toList.mergeSort fun x y => Rs.cmpI y.room.points x.room.points != .gt).take 2 := by
    simp [Rs.slice, Rs.sortBy]
  generalize ((session.context.pool ++ session.free).toList.mergeSort fun x y => Rs.cmpI y.room.points x.room.points != .gt) = l at k p q
  refine ⟨?_, rfl, l.drop 2, ?_, ?_⟩
  · rw [← Array.length_toList, k, List.length_take, p.length_eq]
    simp
  · rw [k, List.take_append_drop]
    simpa using p
  · intro a ha b hb
    rw [← Array.mem_toList_iff, k] at ha
    rw [← List.take_append_drop 2 l, List.pairwise_append] at q
    exact q.2.2 a ha b hb

/-- The slots a session gives back keep their buffers true, so the pool stays clean. -/
theorem w1_drop_clean (session : Session) (program : Encoded α) (o : Open program session) (h : Clean session.context.pool session.context.pipeline) :
    Clean (session.drop (α := α)).1 session.context.pipeline := by
  obtain ⟨-, -, out, p, -⟩ := w1_drop (α := α) session
  intro s hs
  have : s ∈ session.context.pool.toList ++ session.free.toList := p.subset (List.mem_append_left _ (Array.mem_toList_iff.2 hs))
  rcases List.mem_append.1 this with c | c
  · exact h s (Array.mem_toList_iff.1 c)
  · have r := o.free s (Array.mem_toList_iff.1 c)
    exact ⟨r.fit, r.shader⟩

/-- The bytes a slot counts are those of its buffers: points in, points out, points read back when it has that buffer, constants, instructions, and the copy it writes from.
The 32 bytes of the header and of the status word are not counted. -/
theorem w1_slot_bytes (s : Slot) (fit : Fit s) (read : ∀ b, s.read = some b → b.size = s.output.size) :
    s.bytes (α := α) = s.input.size + s.output.size + ((s.read.map Array.size).getD 0 : ℕ) + s.params.size + s.instructions.size + s.scratch.size := by
  unfold Slot.bytes POINT
  have h1 := fit.input
  have h2 := fit.output
  have h3 := fit.params
  have h4 := fit.instructions
  cases hr : s.read with
  | none => simp; omega
  | some b =>
    have := read b hr
    simp [this]
    omega

/-- By definition: the bytes held are the sum over the pool; released, the pool is empty, holds nothing, and the rest of the context is as before. -/
theorem w1_held (self : GpuContext) :
    self.held_bytes (α := α) = (self.pool.toList.map (Slot.bytes (α := α))).sum ∧ self.release_buffers (α := α) = { self with pool := #[] } ∧
      (self.release_buffers (α := α)).held_bytes (α := α) = 0 := by
  refine ⟨?_, rfl, by simp [GpuContext.release_buffers, GpuContext.held_bytes, GpuContext.pool', Rs.sumI, Id.run]; rfl⟩
  unfold GpuContext.held_bytes GpuContext.pool' Rs.sumI
  rw [← Array.foldl_toList, Array.toList_map, List.sum_eq_foldl]

/-- By definition: small parts. A buffer is that many zeros; an entry pairs a buffer with its place; mapping asks for the first bytes of the buffer; a session reads its capacity and its precision. -/
theorem w1_small (n binding : ℤ) (bytes : Array ℤ) (mode : String) (s : Session) (c : GpuContext) :
    buffer (α := α) n = Array.replicate n.toNat 0 ∧ entry (α := α) binding bytes = (binding, bytes) ∧ map (α := α) bytes mode n = Rs.World.gpuMapped (bytes.extract 0 n.toNat) mode ∧
      s.capacity' (α := α) = s.capacity ∧ s.precision (α := α) = s.context.link.precision ∧ c.pool' (α := α) = c.pool := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.W1Flight
