import ProjProofs.Core.W1Send

/-! # A session: slots ready for a program, blocks sent and received, the pool given back -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Session

open Gen.gpu.device Gen.gpu.program Gen.gpu.shader Gen.outside W1Slot W1Send

variable {α : Type} [Num α]

/-- A `while` that can fail: `Q` when it ends, `E` for its error. -/
theorem w1_while {ε σ : Type} (n : Nat) (init : σ) (f : Nat → σ → Except ε (ForInStep σ)) (P Q : σ → Prop) (E : ε → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → match f i s with | .error e => E e | .ok (.done t) => Q t | .ok (.yield t) => P t ∧ m t < m s) :
    match (forIn [0:n] init f : Except ε σ) with | .error e => E e | .ok r => Q r := by
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → match (forIn l s f : Except ε σ) with | .error e => E e | .ok r => Q r := by
    intro l
    induction l with
    | nil => intro s _ hl; simp at hl
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      have st := step a s hs
      cases ht : f a s with
      | error e => rw [ht] at st; exact st
      | ok t =>
        rw [ht] at st
        cases t with
        | done t => exact st
        | yield t => exact ih t st.1 (by simp at hl; have := st.2; omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact this _ _ h0 (by simpa using hm)

theorem w1_while_bind {ε σ γ : Type} (R : Except ε γ → Prop) (n : Nat) (init : σ) (f : Nat → σ → Except ε (ForInStep σ)) (k : σ → Except ε γ) (P Q : σ → Prop)
    (E : ε → Prop) (m : σ → Nat) (h0 : P init) (hm : m init < n) (hk : ∀ s, Q s → R (k s)) (he : ∀ e, E e → R (.error e))
    (step : ∀ i s, P s → match f i s with | .error e => E e | .ok (.done t) => Q t | .ok (.yield t) => P t ∧ m t < m s) : R (forIn [0:n] init f >>= k) := by
  have := w1_while n init f P Q E m h0 hm step
  cases h : (forIn [0:n] init f : Except ε σ) with
  | error e => rw [h] at this; exact he e this
  | ok r => rw [h] at this; exact hk r this

/-- A slot ready for blocks of up to `capacity` points of `program`. -/
structure Ready (context : GpuContext) (program : Encoded α) (capacity : ℤ) (s : Slot) : Prop where
  fit : Fit s
  shader : s.pipeline = context.pipeline
  constants : s.loaded.constants = Constants context.link.precision program.constants
  instructions : s.loaded.instructions = program.instructions
  room : capacity ≤ s.room.points

/-- Every slot kept from one call to the next has buffers that hold what it says, and the interpreter of the context. A new context keeps none. -/
def Clean (pool : Array Slot) (pipeline : Pipeline) : Prop := ∀ s ∈ pool, Fit s ∧ s.pipeline = pipeline

/-- A session open on `program`. -/
structure Open (program : Encoded α) (session : Session) : Prop where
  instructions : session.instructions = program.instructions.size
  capacity : 1 ≤ session.capacity
  free : ∀ s ∈ session.free, Ready session.context program session.capacity s

theorem w1_set_mem {β : Type} {a : Array β} {i : ℕ} {v x : β} (h : x ∈ (a.setIfInBounds i v).pop) : x ∈ a ∨ x = v := by
  have h1 : x ∈ a.setIfInBounds i v := by
    obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.1 h
    rw [Array.getElem_pop] at e
    exact Array.mem_iff_getElem.2 ⟨j, by simp at hj ⊢; omega, e⟩
  obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.1 h1
  rw [Array.getElem_setIfInBounds (by simpa using hj)] at e
  split at e
  · exact .inr e.symm
  · exact .inl (Array.mem_iff_getElem.2 ⟨j, by simpa using hj, e⟩)

/-- A session is opened. Its capacity is what was asked, at most the block of the context and at least one point; it has the slots asked, each taken from the pool or new, each with the room
and with the program loaded. It fails only when the device reported an error while a slot was built, or when the instructions do not fit 32 bits. -/
theorem w1_session (self : GpuContext) (program : Encoded α) (capacity slots : ℤ) (pool : Clean self.pool self.pipeline) (h0 : 0 ≤ slots) (h1 : slots < Rs.loopFuel)
    (four : ∀ i ∈ program.instructions, i.size = 4) :
    match self.session program capacity slots with
    | .ok s => Open program s ∧ s.capacity = max 1 (min capacity self.chunk_points) ∧ (s.free.size : ℤ) = slots ∧ s.context = { self with pool := #[] } ∧
        s.before = (Rs.World.gpuReports "before a session" 0).1
    | .error e => (∃ k : ℕ, (k : ℤ) < slots ∧ (Rs.World.gpuReports "a slot" k).1 > (Rs.World.gpuReports "before a slot" k).1 ∧ e = (Rs.World.gpuReports "a slot" k).2) ∨
        (2 ^ 32 - 1 < program.instructions.size ∧ e = "out of range integral type conversion attempted") := by
  unfold GpuContext.session
  dsimp only
  have ecap : Rs.imax 1 (Rs.imin capacity self.chunk_points) = max 1 (min capacity self.chunk_points) := rfl
  rw [ecap]
  obtain ⟨cap, hcap⟩ : ∃ cap, cap = max 1 (min capacity self.chunk_points) := ⟨_, rfl⟩
  rw [← hcap]
  have cap1 : 1 ≤ cap := by rw [hcap]; exact le_max_left _ _
  obtain ⟨need, hneed⟩ : ∃ need, need = Room.of program cap := ⟨_, rfl⟩
  rw [← hneed]
  have n1 : need.points = cap := by rw [hneed]; rfl
  have n2 : (program.constants.size : ℤ) * 8 ≤ need.params ∧ 0 ≤ need.params := by
    rw [hneed]; unfold Room.of PARAMS_BYTES Rs.imax; dsimp only; constructor <;> simp
  have n3 : (program.instructions.size : ℤ) * 16 ≤ need.program ∧ 0 ≤ need.program := by
    rw [hneed]; unfold Room.of PROGRAM_BYTES Rs.imax; dsimp only; constructor <;> simp
  have loaded : ∀ s : Slot, Fit s → s.pipeline = self.pipeline → cap ≤ s.room.points → need.params ≤ s.room.params → need.program ≤ s.room.program →
      Ready self program cap (s.load self.link program) := by
    intro s f p r1 r2 r3
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := w1_load s self.link program f four (by omega) (by omega)
    exact ⟨a1, a5.trans p, a2, a3, by rw [a4]; exact r1⟩
  refine w1_while_bind (fun r : Except String Session => match r with
    | .ok s => Open program s ∧ s.capacity = cap ∧ (s.free.size : ℤ) = slots ∧ s.context = { self with pool := #[] } ∧ s.before = (Rs.World.gpuReports "before a session" 0).1
    | .error e => (∃ k : ℕ, (k : ℤ) < slots ∧ (Rs.World.gpuReports "a slot" k).1 > (Rs.World.gpuReports "before a slot" k).1 ∧ e = (Rs.World.gpuReports "a slot" k).2) ∨
        (2 ^ 32 - 1 < program.instructions.size ∧ e = "out of range integral type conversion attempted")) _ _ _ _
    (fun s => Clean s.1 self.pipeline ∧ (∀ x ∈ s.2, Ready self program cap x) ∧ (s.2.size : ℤ) ≤ slots)
    (fun s => (∀ x ∈ s.2, Ready self program cap x) ∧ (s.2.size : ℤ) = slots)
    (fun e => ∃ k : ℕ, (k : ℤ) < slots ∧ (Rs.World.gpuReports "a slot" k).1 > (Rs.World.gpuReports "before a slot" k).1 ∧ e = (Rs.World.gpuReports "a slot" k).2)
    (fun s => (slots - s.2.size).toNat) ⟨pool, by simp, by simpa using h0⟩ (by simp; omega) ?_ (fun e h => .inl h) ?_
  · rintro ⟨kept, taken⟩ ⟨t1, t2⟩
    dsimp only at t1 t2 ⊢
    by_cases b : (program.instructions.size : ℤ) ≤ 2 ^ 32 - 1
    · rw [if_pos (show 0 ≤ Int.ofNat program.instructions.size ∧ Int.ofNat program.instructions.size ≤ 2 ^ 32 - 1 from ⟨by simp, b⟩)]
      refine ⟨⟨rfl, cap1, fun x hx => ?_⟩, rfl, t2, rfl, rfl⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := t1 x hx
      exact ⟨a1, a2, a3, a4, a5⟩
    · rw [if_neg (show ¬ (0 ≤ Int.ofNat program.instructions.size ∧ Int.ofNat program.instructions.size ≤ 2 ^ 32 - 1) from fun c => b c.2)]
      exact .inr ⟨by omega, rfl⟩
  · rintro i ⟨kept, taken⟩ ⟨s1, s2, s3⟩
    dsimp only at s1 s2 s3 ⊢
    by_cases c : Int.ofNat taken.size < slots
    · rw [if_neg (not_not.2 c)]
      have push : ∀ x : Slot, Ready self program cap x → (∀ y ∈ taken.push x, Ready self program cap y) ∧ ((taken.push x).size : ℤ) ≤ slots ∧
          (slots - (taken.push x).size).toNat < (slots - taken.size).toNat := by
        intro x hx
        have c' : (taken.size : ℤ) < slots := c
        refine ⟨fun y hy => ?_, by simp; omega, by simp; omega⟩
        rcases Array.mem_push.1 hy with h | h
        · exact s2 y h
        · rw [h]; exact hx
      cases hf : kept.findIdx? (fun slot => Room.holds (α := α) slot.room need) with
      | some at' =>
        simp only [hf, Option.map_some]
        obtain ⟨hi, hh, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
        have mem : ∀ j : ℕ, j < kept.size → Rs.idx kept (Int.ofNat j) ∈ kept := by
          intro j hj
          simp [Rs.idx, Array.getD, hj]
        have last : Rs.idx kept (Int.ofNat kept.size - 1) ∈ kept := by
          have := mem (kept.size - 1) (by omega)
          rwa [show Int.ofNat (kept.size - 1) = Int.ofNat kept.size - 1 by simp; omega] at this
        have e : Rs.idx kept (Int.ofNat at') = kept[at'] := by simp [Rs.idx, Array.getD, hi]
        obtain ⟨g1, g2⟩ := s1 _ (mem at' hi)
        have hold : cap ≤ (Rs.idx kept (Int.ofNat at')).room.points ∧ need.params ≤ (Rs.idx kept (Int.ofNat at')).room.params ∧ need.program ≤ (Rs.idx kept (Int.ofNat at')).room.program := by
          rw [e, ← n1]
          simpa [Room.holds, and_assoc] using hh
        obtain ⟨p1, p2, p3⟩ := push _ (loaded _ g1 g2 hold.1 hold.2.1 hold.2.2)
        refine ⟨⟨fun x hx => ?_, p1, p2⟩, p3⟩
        rcases w1_set_mem hx with h | h
        · exact s1 x h
        · rw [h]; exact s1 _ last
      | none =>
        simp only [hf, Option.map_none]
        obtain ⟨w1, w2⟩ := w1_slot_new (α := α) self.link self.pipeline need (Int.ofNat taken.size) (by omega) n2.2 n3.2
        cases hn : Slot.new (α := α) self.link self.pipeline need (Int.ofNat taken.size) with
        | error e =>
          exact ⟨taken.size, c, (w2 e).1 hn⟩
        | ok x =>
          obtain ⟨x1, x2, x3, -⟩ := w1 x hn
          obtain ⟨p1, p2, p3⟩ := push _ (loaded x x1 x3 (by rw [x2]; omega) (by rw [x2]) (by rw [x2]))
          exact ⟨⟨s1, p1, p2⟩, p3⟩
    · rw [if_pos c]
      exact ⟨s2, le_antisymm s3 (by simpa using c)⟩

end ProjModel.W1Session
