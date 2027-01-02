import ProjProofs.LemmasC
import ProjModel.Gen.engine.s00

/-! # `engine`: the parameters of a definition

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Engine

open Gen.engine LotC

variable {α : Type} [Num α]

/-- What `hide` does to one parameter. -/
def veil (k : String) (i : Item) : Item := if i.key = k then { i with visible := false } else i

theorem hide_items (p : Params) (k : String) : (Params.hide (α := α) p k).items = p.items.map (veil k) := by
  unfold Params.hide
  simp only [id_run, id_pure, id_bind]
  refine range_inv 0 _ (by simp) _ _
    (fun i (s : Params) => ∀ j : ℕ, s.items[j]? = if (j : Int) < i then (p.items[j]?).map (veil k) else p.items[j]?)
    (fun (s : Params) => s.items = p.items.map (veil k)) ?_ ?_ ?_
  · intro j; rw [ite_eq_right (by omega)]
  · intro s hs
    apply Array.ext_getElem?
    intro j
    rw [hs j, Array.getElem?_map]
    split
    · rfl
    · next c => rw [Array.getElem?_eq_none (by simp at c; omega)]; rfl
  · intro i s h0 hi hs
    right
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < p.items.size := by simpa using hi
    have h1 : s.items[n]? = some p.items[n] := by
      rw [hs n, ite_eq_right (by omega), Array.getElem?_eq_getElem hn]
    have h2 : Rs.idx s.items (n : Int) = p.items[n] := by
      unfold Rs.idx; rw [Int.toNat_natCast, Array.getD_eq_getD_getElem?, h1]; rfl
    simp only [h2]
    have rest : ∀ j : ℕ, j ≠ n → s.items[j]? = if (j : Int) < n + 1 then (p.items[j]?).map (veil k) else p.items[j]? := by
      intro j hj
      rw [hs j]
      by_cases c : (j : Int) < n
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]
    by_cases hk : p.items[n].key = k
    · rw [ite_eq_left hk]
      refine ⟨_, rfl, fun j => ?_⟩
      by_cases hj : j = n
      · subst hj
        have hs2 : j < s.items.size := by
          by_contra c; rw [Array.getElem?_eq_none (by omega)] at h1; cases h1
        rw [ite_eq_left (by omega), Array.getElem?_eq_getElem hn]
        unfold Rs.setIdx
        rw [Int.toNat_natCast, Array.getElem?_setIfInBounds_self_of_lt hs2]
        simp [veil, hk]
      · rw [← rest j hj]
        unfold Rs.setIdx
        rw [Int.toNat_natCast, Array.getElem?_setIfInBounds_ne (Ne.symm hj)]
    · rw [ite_eq_right hk]
      refine ⟨_, rfl, fun j => ?_⟩
      by_cases hj : j = n
      · subst hj
        rw [ite_eq_left (by omega), h1, Array.getElem?_eq_getElem hn]
        simp [veil, hk]
      · exact rest j hj

/-- A hidden key is no longer found, a repeated one neither; every other key is still found with the value it had. -/
theorem m6_hide (p : Params) (k : String) :
    Params.lookup (α := α) (Params.hide (α := α) p k) k = none ∧
      ∀ u, u ≠ k → Params.lookup (α := α) (Params.hide (α := α) p k) u = Params.lookup (α := α) p u := by
  unfold Params.lookup
  rw [hide_items]
  constructor
  · rw [Array.find?_eq_none]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Array.mem_map.1 hx
    unfold veil
    split
    · simp
    · next h => simp [h]
  · intro u hu
    rw [Array.find?_map]
    have e : (fun i : Item => i.visible && decide (i.key = u)) ∘ veil k = fun i => i.visible && decide (i.key = u) := by
      funext i
      unfold veil
      dsimp only [Function.comp]
      split
      · next h => simp [h, Ne.symm hu]
      · rfl
    rw [e]
    cases h : p.items.find? (fun i => i.visible && decide (i.key = u)) with
    | none => rfl
    | some i =>
      have := Array.find?_some h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp [veil, this.2, hu]

/-- `hide` keeps the list of the words as it was written: same texts, same marks. -/
theorem m6_listing (p : Params) (k : String) :
    Params.listing (α := α) (Params.hide (α := α) p k) = Params.listing (α := α) p ∧
      (Params.listing (α := α) p).size = p.items.size := by
  unfold Params.listing
  rw [hide_items]
  refine ⟨?_, by simp⟩
  rw [Array.map_map]
  congr 1
  funext i
  simp only [Function.comp, veil]
  split <;> rfl

theorem text_none (p : Params) (k : String) (h : Params.contains (α := α) p k = false) : Params.text (α := α) p k = none := by
  unfold Params.contains at h
  have : Params.lookup (α := α) p k = none := by simpa using h
  unfold Params.text Params.read
  rw [this]; rfl

/-- A key that is not in the definition is not on, has no text, no number and no angle, and this is no error. -/
theorem m6_absent (p : Params) (k : String) (h : Params.contains (α := α) p k = false) :
    Params.flag (α := α) p k = false ∧ Params.is_on (α := α) p k = false ∧ Params.text (α := α) p k = none ∧
      Params.number (α := α) p k = .ok none ∧ Params.radians (α := α) p k = .ok none := by
  have t := text_none (α := α) p k h
  have r : Params.read (α := α) p k = none := by
    unfold Params.text at t; simpa using t
  refine ⟨by unfold Params.flag; rw [r]; rfl, by unfold Params.is_on Params.switch; rw [r]; rfl, t, ?_, ?_⟩
  · unfold Params.number; rw [t]; rfl
  · unfold Params.radians; rw [t]; rfl

/-- A key is present exactly when it has a text, and exactly when it is a flag. -/
theorem m6_present (p : Params) (k : String) :
    Params.flag (α := α) p k = Params.contains (α := α) p k ∧ (Params.text (α := α) p k).isSome = Params.contains (α := α) p k := by
  unfold Params.flag Params.text Params.contains Params.read
  cases Params.lookup (α := α) p k <;> simp <;> rfl

/-- A key written with nothing after it is the number 0 and the angle 0. -/
theorem m6_empty (p : Params) (k : String) (h : Params.text (α := α) p k = some "") :
    Params.number (α := α) p k = .ok (some 0.0) ∧ Params.radians (α := α) p k = .ok (some 0.0) := by
  constructor
  · unfold Params.number; rw [h]; rfl
  · unfold Params.radians; rw [h]
    have : (Rs.trim "").isEmpty = true := by decide
    dsimp only
    rw [ite_eq_left this]; rfl

/-- A number read from a definition is finite, or it is the 0 of an empty text; one with a `_` in it is refused. -/
theorem m6_number (p : Params) (k t : String) (v : α) (h : Params.text (α := α) p k = some t) (h2 : Params.number (α := α) p k = .ok (some v)) :
    (t = "" ∧ v = 0.0) ∨ (Num.isFinite v = true ∧ Rs.contains t (Rs.pChar '_') = false ∧ proj_number t = some v) := by
  unfold Params.number at h2
  rw [h] at h2
  dsimp only at h2
  by_cases e : t.isEmpty = true
  · rw [ite_eq_left e] at h2
    left
    exact ⟨by simpa using e, (Option.some.inj (Except.ok.inj h2)).symm⟩
  · rw [ite_eq_right e] at h2
    right
    cases c : (proj_number (α := α) t).filter (fun value => Num.isFinite value && !(Rs.contains t (Rs.pChar '_'))) with
    | none => rw [c] at h2; cases h2
    | some w =>
      rw [c] at h2
      have : w = v := Option.some.inj (Except.ok.inj h2)
      subst this
      obtain ⟨c1, c2⟩ := Option.filter_eq_some_iff.1 c
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at c2
      exact ⟨c2.1, c2.2, c1⟩

/-- An angle read from a definition is finite, or it is the 0 of an empty text. -/
theorem m6_radians (p : Params) (k t : String) (v : α) (h : Params.text (α := α) p k = some t) (h2 : Params.radians (α := α) p k = .ok (some v)) :
    ((Rs.trim t).isEmpty = true ∧ v = 0.0) ∨ (Num.isFinite v = true ∧ v = (Gen.dms.dmstor_with_end (α := α) (Rs.bytes (Rs.trim t))).1) := by
  unfold Params.radians at h2
  rw [h] at h2
  dsimp only at h2
  by_cases e : (Rs.trim t).isEmpty = true
  · rw [ite_eq_left e] at h2
    exact .inl ⟨e, (Option.some.inj (Except.ok.inj h2)).symm⟩
  · rw [ite_eq_right e] at h2
    right
    have key : ∀ (c : Prop) [Decidable c] (w : α) (e : CreateError),
        (if c then (Except.ok (some w) : Except CreateError (Option α)) else .error e) = .ok (some v) → c ∧ w = v := by
      intro c _ w e h
      by_cases hc : c
      · rw [ite_eq_left hc] at h; exact ⟨hc, Option.some.inj (Except.ok.inj h)⟩
      · rw [ite_eq_right hc] at h; cases h
    obtain ⟨c, rfl⟩ := key _ _ _ h2
    exact ⟨c.2, rfl⟩

/-- No `+pm`: Greenwich. An empty one is refused. -/
theorem m6_prime_meridian (p : Params) :
    (Params.contains (α := α) p "pm" = false → prime_meridian (α := α) p = .ok 0.0) ∧
      (Params.text (α := α) p "pm" = some "" → ∃ e, prime_meridian (α := α) p = .error e) := by
  constructor
  · intro h; unfold prime_meridian; rw [text_none p _ h]; rfl
  · intro h; unfold prime_meridian; rw [h]
    refine ⟨CreateError.illegal (α := α) "Invalid value for pm", ?_⟩
    simp [Rs.okOr]

/-- A definition that gives its own size or shape is left as it is; another one gets `+ellps=GRS80`, out of sight. -/
theorem m6_default_ellipsoid (p : Params) :
    append_default_ellipsoid (α := α) p =
      if (DEFAULTS_INHIBITED (α := α)).any (fun k => Params.flag (α := α) p k) = true then p
      else (Params.append (α := α) p "ellps=GRS80" false).2 := by
  unfold append_default_ellipsoid
  simp only [id_run, id_pure, id_bind]
  split
  · rfl
  · split <;> rfl

end ProjModel.M6Engine
