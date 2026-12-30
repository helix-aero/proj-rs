import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.tiles.s05

/-! # A chunk of a grid read once and kept, as the source writes it -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Load

open Gen.projections.gridshift Gen.projections.gridshift.tiles

variable {α : Type} [Num α]

/-! ## A chunk loaded once -/

/-- What reads a chunk of the file, by the kind of image. -/
def u6_read (self : LazyIfd α) (chunk : ℤ) : Except Unit (Array α) :=
  match self.reading with
  | .Raw => self.read_raw chunk
  | .Decoded => self.read_decoded chunk
  | .Coded coded => self.read_coded chunk coded

/-- By definition: the stand-in reads the chunk each time. -/
theorem u6_load_plain (self : LazyIfd α) (chunk : ℤ) : self.load chunk = u6_read self chunk := by
  unfold LazyIfd.load u6_read
  cases self.reading with
  | Raw => cases self.read_raw chunk <;> rfl
  | Decoded => cases self.read_decoded chunk <;> rfl
  | Coded coded => dsimp only; cases self.read_coded chunk coded <;> rfl

theorem u6_drops (l : List ℤ) (body : ℤ → LazyIfd α → Except Unit (ForInStep (LazyIfd α)))
    (hb : ∀ old s, body old s = if old < Int.ofNat s.tiles.size then .ok (.yield { s with tiles := Rs.setIdx s.tiles old none }) else .ok (.yield s)) (s : LazyIfd α) :
    ∃ tiles, forIn l s body = .ok { s with tiles := tiles } ∧ tiles.size = s.tiles.size ∧
      ∀ j : ℕ, tiles[j]? = if j < s.tiles.size ∧ ∃ old ∈ l, old < (s.tiles.size : ℤ) ∧ old.toNat = j then some none else s.tiles[j]? := by
  induction l generalizing s with
  | nil => exact ⟨s.tiles, rfl, rfl, fun j => by simp⟩
  | cons a l ih =>
    rw [List.forIn_cons, hb]
    have c : (Int.ofNat s.tiles.size) = (s.tiles.size : ℤ) := rfl
    rw [c]
    by_cases h : a < (s.tiles.size : ℤ)
    · rw [ite_eq_left h]
      obtain ⟨tiles, h1, h2, h3⟩ := ih { s with tiles := Rs.setIdx s.tiles a none }
      have sz : (Rs.setIdx s.tiles a none).size = s.tiles.size := by simp [Rs.setIdx]
      dsimp only at h2 h3
      rw [sz] at h2 h3
      refine ⟨tiles, h1, h2, fun j => ?_⟩
      rw [h3 j]
      by_cases q : j < s.tiles.size ∧ ∃ old ∈ l, old < (s.tiles.size : ℤ) ∧ old.toNat = j
      · obtain ⟨q1, old, q2, q3⟩ := q
        rw [ite_eq_left ⟨q1, old, q2, q3⟩, ite_eq_left ⟨q1, old, by simp [q2], q3⟩]
      · rw [ite_eq_right q]
        unfold Rs.setIdx
        rw [Array.getElem?_setIfInBounds]
        by_cases e : a.toNat = j
        · by_cases q1 : j < s.tiles.size
          · rw [ite_eq_left e, ite_eq_left (by omega), ite_eq_left ⟨q1, a, by simp, h, e⟩]
          · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_right (fun x => q1 x.1), Array.getElem?_eq_none (by omega)]
        · rw [ite_eq_right e, ite_eq_right ?_]
          rintro ⟨q1, old, q2, q3, q4⟩
          rcases List.mem_cons.1 q2 with rfl | q2
          · exact e q4
          · exact q ⟨q1, old, q2, q3, q4⟩
    · rw [ite_eq_right h]
      obtain ⟨tiles, h1, h2, h3⟩ := ih s
      refine ⟨tiles, h1, h2, fun j => ?_⟩
      rw [h3 j]
      congr 1
      apply propext
      refine and_congr_right fun _ => ⟨fun ⟨old, q2, q3⟩ => ⟨old, by simp [q2], q3⟩, fun ⟨old, q2, q3, q4⟩ => ?_⟩
      rcases List.mem_cons.1 q2 with rfl | q2
      · exact absurd q3 h
      · exact ⟨old, q2, q3, q4⟩

/-- A chunk already held is given as it is and nothing changes. -/
theorem u6_load_held (self : LazyIfd α) (chunk : ℤ) (held : Array α) (h : Rs.getO self.tiles chunk = some (some held)) : self.load_written chunk = .ok (held, self) := by
  unfold LazyIfd.load_written
  rw [h]; rfl

/-- What a chunk just read leaves: the file after the read, and, unless it has changed meanwhile, the chunk kept, some others put out to hold the budget of 24 MiB. -/
def U6After (self : LazyIfd α) (chunk : ℤ) (v : Array α) (after : LazyIfd α) : Prop :=
  let file := self.lock.chunk_read
  let kept := self.resident.admit (α := α) chunk (Int.ofNat v.size * 4) (CHUNK_BUDGET (α := α))
  after.file = file ∧ after.geo = self.geo ∧ after.places = self.places ∧ after.tiles.size = self.tiles.size ∧
    (file.has_changed = true → after.tiles = self.tiles ∧ after.resident = self.resident) ∧
    (file.has_changed = false → after.resident = kept.2 ∧ ∀ j : ℕ, after.tiles[j]? =
      if j < self.tiles.size ∧ ∃ old ∈ kept.1, old < (self.tiles.size : ℤ) ∧ old.toNat = j then some none else if chunk.toNat = j then (if j < self.tiles.size then some (some v) else none) else self.tiles[j]?)

theorem u6_tail (self : LazyIfd α) (chunk : ℤ) (v : Array α) :
    ∃ after, (if self.lock.chunk_read.has_changed = true then (pure (v, { self with file := self.lock.chunk_read }) : Except Unit (Array α × LazyIfd α)) else do
      let s ← forIn (self.resident.admit (α := α) chunk (Int.ofNat v.size * 4) (CHUNK_BUDGET (α := α))).1
        ({ self with file := self.lock.chunk_read, tiles := Rs.setIdx self.tiles chunk (some v), resident := (self.resident.admit (α := α) chunk (Int.ofNat v.size * 4) (CHUNK_BUDGET (α := α))).2 } : LazyIfd α)
        fun old s => if old < Int.ofNat s.tiles.size then pure (ForInStep.yield { s with tiles := Rs.setIdx s.tiles old none }) else pure (ForInStep.yield s)
      pure (v, s)) = .ok (v, after) ∧ U6After self chunk v after := by
  by_cases h : self.lock.chunk_read.has_changed = true
  · rw [ite_eq_left h]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun c => by rw [h] at c; cases c⟩
  · rw [ite_eq_right h, ← Array.forIn_toList]
    obtain ⟨tiles, h1, h2, h3⟩ := u6_drops (self.resident.admit (α := α) chunk (Int.ofNat v.size * 4) (CHUNK_BUDGET (α := α))).1.toList
      (fun old s => if old < Int.ofNat s.tiles.size then pure (ForInStep.yield { s with tiles := Rs.setIdx s.tiles old none }) else pure (ForInStep.yield s)) (fun _ _ => rfl)
      ({ self with file := self.lock.chunk_read, tiles := Rs.setIdx self.tiles chunk (some v), resident := (self.resident.admit (α := α) chunk (Int.ofNat v.size * 4) (CHUNK_BUDGET (α := α))).2 } : LazyIfd α)
    have sz : (Rs.setIdx self.tiles chunk (some v)).size = self.tiles.size := by simp [Rs.setIdx]
    dsimp only at h1 h2 h3
    rw [sz] at h2 h3
    rw [h1]
    refine ⟨_, rfl, rfl, rfl, rfl, h2, fun c => absurd c h, fun _ => ⟨rfl, fun j => ?_⟩⟩
    refine (h3 j).trans ?_
    simp only [Array.mem_toList_iff]
    congr 1
    unfold Rs.setIdx
    rw [Array.getElem?_setIfInBounds]
    by_cases e : chunk.toNat = j
    · simp [e]
    · simp [e]

/-- A chunk not held: the answer is that of the read the stand-in does each time, its error included, and the image is then as `U6After` says. -/
theorem u6_load_new (self : LazyIfd α) (chunk : ℤ) (h : Rs.getO self.tiles chunk = some none) :
    (self.load chunk = .error () → self.load_written chunk = .error ()) ∧ ∀ v, self.load chunk = .ok v → ∃ after, self.load_written chunk = .ok (v, after) ∧ U6After self chunk v after := by
  rw [u6_load_plain]
  unfold u6_read LazyIfd.load_written
  rw [h]
  cases hr : self.reading with
  | Raw =>
    dsimp only
    cases self.read_raw chunk with
    | error e => exact ⟨fun _ => rfl, fun v hv => (by cases hv)⟩
    | ok w => exact ⟨fun c => (by cases c), fun v hv => by injection hv with hv; subst hv; exact u6_tail self chunk w⟩
  | Decoded =>
    dsimp only
    cases self.read_decoded chunk with
    | error e => exact ⟨fun _ => rfl, fun v hv => (by cases hv)⟩
    | ok w => exact ⟨fun c => (by cases c), fun v hv => by injection hv with hv; subst hv; exact u6_tail self chunk w⟩
  | Coded coded =>
    dsimp only
    cases self.read_coded chunk coded with
    | error e => exact ⟨fun _ => rfl, fun v hv => (by cases hv)⟩
    | ok w => exact ⟨fun c => (by cases c), fun v hv => by injection hv with hv; subst hv; exact u6_tail self chunk w⟩

/-- The load fails exactly when the number is past the last chunk, or when the chunk is not held and cannot be read. -/
theorem u6_load_refused (self : LazyIfd α) (chunk : ℤ) :
    self.load_written chunk = .error () ↔ Rs.getO self.tiles chunk = none ∨ (Rs.getO self.tiles chunk = some none ∧ self.load chunk = .error ()) := by
  rcases h : Rs.getO self.tiles chunk with _ | _ | held
  · refine ⟨fun _ => .inl rfl, fun _ => ?_⟩
    unfold LazyIfd.load_written
    rw [h]; rfl
  · obtain ⟨h1, h2⟩ := u6_load_new self chunk h
    refine ⟨fun c => .inr ⟨rfl, ?_⟩, fun c => h1 (by simpa using c)⟩
    cases hl : self.load chunk with
    | error e => rfl
    | ok v =>
      obtain ⟨after, h3, _⟩ := h2 v hl
      rw [h3] at c; cases c
  · rw [u6_load_held self chunk held h]
    simp

end ProjModel.U6Load
