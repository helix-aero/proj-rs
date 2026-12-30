import ProjProofs.LemmasC
import ProjModel.Gen.gie
import ProjModel.Gen.errno

/-! # `gie`: what a test file counts

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Gie

open Gen.gie LotC

variable {α : Type} [Num α]

/-- One test more, in one of the three boxes, and the notes there are kept, with one more at most. -/
def OneMore (c c' : Counts) (n n' : Array String) : Prop :=
  ((c'.passed = c.passed + 1 ∧ c'.failed = c.failed ∧ c'.skipped = c.skipped ∧ n' = n) ∨
    (c'.passed = c.passed ∧ c'.failed = c.failed + 1 ∧ c'.skipped = c.skipped ∧ (n' = n ∨ ∃ t, n' = n.push t)) ∨
    (c'.passed = c.passed ∧ c'.failed = c.failed ∧ c'.skipped = c.skipped + 1 ∧ n' = n))

theorem one_pass (c : Counts) (n : Array String) : OneMore c { c with passed := c.passed + 1 } n n := .inl ⟨rfl, rfl, rfl, rfl⟩
theorem one_fail (c : Counts) (n : Array String) : OneMore c { c with failed := c.failed + 1 } n n := .inr (.inl ⟨rfl, rfl, rfl, .inl rfl⟩)
theorem one_note (c : Counts) (n : Array String) (t : String) : OneMore c { c with failed := c.failed + 1 } n (n.push t) :=
  .inr (.inl ⟨rfl, rfl, rfl, .inr ⟨t, rfl⟩⟩)
theorem one_skip (c : Counts) (n : Array String) : OneMore c { c with skipped := c.skipped + 1 } n n := .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- An `expect` line is counted once, as passed, failed or skipped; the notes there are kept, and only a failure adds one. -/
theorem n6_score_expect (args : String) (s : OpState α) (c : Counts) (n : Array String) :
    OneMore c (score_expect args s c n).1 n (score_expect args s c n).2 := by
  unfold score_expect
  simp only [id_run, id_pure]
  repeat' split
  all_goals first | exact one_pass c n | exact one_fail c n | exact one_note c n _ | exact one_skip c n

/-- The same, of a pair. -/
def OneMoreOf (c : Counts) (n : Array String) (r : Counts × Array String) : Prop := OneMore c r.1 n r.2

theorem one_ite (c : Counts) (n : Array String) {p : Prop} [Decidable p] {a b : Counts × Array String} (ha : OneMore c a.1 n a.2)
    (hb : OneMore c b.1 n b.2) : OneMoreOf c n (if p then a else b) := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

/-- A `roundtrip` line is counted once, as passed, failed or skipped, whatever the number of trips. -/
theorem n6_score_roundtrip (args : String) (s : OpState α) (c : Counts) (n : Array String) :
    OneMore c (score_roundtrip args s c n).1 n (score_roundtrip args s c n).2 := by
  show OneMoreOf c n _
  unfold score_roundtrip
  simp only [id_run, id_pure, id_bind]
  split
  case h_2 => rw [if_pos (.inr (by decide))]; exact one_skip c n
  split
  · exact one_skip c n
  split
  case h_2 => exact one_skip c n
  split
  case h_2 => exact one_note c n _
  generalize hr : (forIn (Rs.rangeI 0 _) ((none, c, _) : Option (Counts × Array String) × Counts × Gen.engine.Coord α) _ : Id (Option (Counts × Array String) × Counts × Gen.engine.Coord α)) = r
  have key : (r.1 = none ∧ r.2.1 = c) ∨ r.1 = some ({ passed := c.passed, failed := c.failed + 1, skipped := c.skipped }, n) := by
    rw [← hr]
    refine array_inv _ _ _ (fun _ (s : Option (Counts × Array String) × Counts × Gen.engine.Coord α) => s.1 = none ∧ s.2.1 = c)
      (fun (s : Option (Counts × Array String) × Counts × Gen.engine.Coord α) => (s.1 = none ∧ s.2.1 = c) ∨ s.1 = some ({ passed := c.passed, failed := c.failed + 1, skipped := c.skipped }, n))
      ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
    rintro i hi s ⟨h1, h2⟩
    split
    · split
      · right; exact ⟨_, rfl, rfl, h2⟩
      · left; exact ⟨_, rfl, .inr (by rw [h2])⟩
    · left; exact ⟨_, rfl, .inr (by rw [h2])⟩
  clear hr
  rcases key with ⟨h1, h2⟩ | h1
  · rw [h1, h2]
    dsimp only
    split
    · exact one_ite c n (one_pass c n) (one_note c n _)
    · exact one_fail c n
  · rw [h1]; exact one_fail c n

/-- A line of a test file: only `expect` and `roundtrip` count something, once, and they leave the operation, its
tolerance and the point as they are; every other line leaves the counts and the notes as they are. -/
theorem n6_dispatch (tag args : String) (s : OpState α) (c : Counts) (n : Array String) :
    (tag = "expect" ∨ tag = "roundtrip" → (dispatch tag args s c n).1 = s ∧ OneMore c (dispatch tag args s c n).2.1 n (dispatch tag args s c n).2.2) ∧
    (tag ≠ "expect" → tag ≠ "roundtrip" → (dispatch tag args s c n).2 = (c, n)) := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨rfl, n6_score_expect args s c n⟩
    · exact ⟨rfl, n6_score_roundtrip args s c n⟩
  · intro h1 h2
    unfold dispatch
    simp only [id_run, id_pure]
    split
    all_goals first
      | with_reducible rfl
      | (exfalso; exact h1 rfl)
      | (exfalso; exact h2 rfl)
      | (split <;> with_reducible rfl)

/-- Both CRS of a pair are needed: with one of them nothing changes; with both, the pair is taken and forgotten, the
operation is ready exactly when the pair has one or several, which are kept with the side that swaps the axes. -/
theorem n6_open_crs (s : OpState α) :
    ((s.crs_src = "" ∨ s.crs_dst = "") → open_crs s = s) ∧
    (s.crs_src ≠ "" → s.crs_dst ≠ "" → (open_crs s).crs_src = "" ∧ (open_crs s).crs_dst = "" ∧ (open_crs s).inverse = false ∧
      (open_crs s).tolerance = 5.0e-4 ∧ (open_crs s).skip_rest = false ∧ (open_crs s).accepted = s.accepted ∧
      match crs_transform (α := α) s.crs_src s.crs_dst with
      | .ok p => (open_crs s).readiness = .Ready ∧ (open_crs s).operation = p.operation ∧ (open_crs s).candidates = p.candidates ∧ (open_crs s).crs_pair = true ∧
          (open_crs s).swap_xy = p.lat_or_northing_first
      | .error _ => (open_crs s).readiness ≠ .Ready ∧ (open_crs s).operation = none ∧ (open_crs s).candidates = none ∧ (open_crs s).crs_pair = false ∧ (open_crs s).swap_xy = false) := by
  have e0 : ∀ t : String, t.isEmpty = true ↔ t = "" := fun t => String.isEmpty_iff
  constructor
  · intro h
    unfold open_crs
    simp only [id_run, id_pure]
    rw [if_pos (by rw [e0, e0]; exact h)]
  · intro h1 h2
    unfold open_crs
    simp only [id_run, id_pure]
    rw [if_neg (by rw [e0, e0]; exact not_or.2 ⟨h1, h2⟩)]
    cases crs_transform (α := α) s.crs_src s.crs_dst with
    | ok p => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | error e => cases e <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => (nomatch h), rfl, rfl, rfl, rfl⟩

theorem all_named : ∀ t ∈ (#["operation", "accept", "expect", "roundtrip", "direction", "tolerance",
    "require_grid", "ignore", "skip", "banner", "verbose", "echo",
    "crs_src", "crs_dst", "use_proj4_init_rules"] : Array String), t ≠ "" := by decide

/-- A line is cut in a known word and what follows it without its blanks, or has no word and is kept whole. -/
theorem n6_split_tag (line : String) :
    (split_tag (α := α) line = ("", line)) ∨
      ∃ tag, split_tag (α := α) line = (tag, Rs.trim (Rs.sliceStr line (Rs.slen tag) (Rs.slen line))) ∧ tag ≠ "" ∧
        (line = tag ∨ Rs.startsWith line (Rs.pStr (tag ++ " ")) = true ∨ Rs.startsWith line (Rs.pStr (tag ++ "\t")) = true) := by
  unfold split_tag
  simp only [id_run, id_pure, id_bind]
  generalize hr : (forIn (_ : Array String) ((none, ()) : Option (String × String) × Unit) _ : Id (Option (String × String) × Unit)) = r
  have key : r.1 = none ∨ ∃ tag, r.1 = some (tag, Rs.trim (Rs.sliceStr line (Rs.slen tag) (Rs.slen line))) ∧ tag ≠ "" ∧
        (line = tag ∨ Rs.startsWith line (Rs.pStr (tag ++ " ")) = true ∨ Rs.startsWith line (Rs.pStr (tag ++ "\t")) = true) := by
    rw [← hr]
    refine array_inv _ _ _ (fun _ (s : Option (String × String) × Unit) => s.1 = none)
      (fun (s : Option (String × String) × Unit) => s.1 = none ∨ ∃ tag, s.1 = some (tag, Rs.trim (Rs.sliceStr line (Rs.slen tag) (Rs.slen line))) ∧ tag ≠ "" ∧
        (line = tag ∨ Rs.startsWith line (Rs.pStr (tag ++ " ")) = true ∨ Rs.startsWith line (Rs.pStr (tag ++ "\t")) = true)) rfl (fun _ h => .inl h) ?_
    intro i hi s hs
    split
    · next h => left; exact ⟨_, rfl, .inr ⟨_, rfl, all_named _ (Array.getElem_mem hi), by rw [← or_assoc]; exact h⟩⟩
    · right; exact ⟨_, rfl, rfl⟩
  clear hr
  rcases key with h | ⟨tag, h, k⟩
  · left; rw [h]
  · right; rw [h]; exact ⟨tag, rfl, k⟩

/-- A line of decoration starts with five times the same sign, which is no letter, no digit, no `+` and no `<`. -/
theorem n6_decorative (line : String) (h : decorative (α := α) line = true) :
    ∃ c, 5 ≤ line.toList.length ∧ line.toList.take 5 = List.replicate 5 c ∧ Rs.isAlnum (Rs.cp c) = false ∧ c ≠ '+' ∧ c ≠ '<' := by
  unfold decorative at h
  simp only [id_run, id_pure] at h
  split at h
  · next c hc =>
    split at h
    · cases h
    · next k =>
      rw [not_or, not_or] at k
      have h := of_decide_eq_true h
      have e : Rs.slice (Rs.chars line) 0 5 = (line.toList.take 5).toArray := by
        apply Array.toList_inj.mp
        simp [Rs.slice, Rs.chars, List.extract_eq_take_drop]
      rw [e] at h
      have h' : 5 ≤ ((line.toList.take 5).filter fun ch => decide (ch = c)).length := by simpa using h
      have l1 := List.length_filter_le (fun ch => decide (ch = c)) (line.toList.take 5)
      have l2 : (line.toList.take 5).length = min 5 line.toList.length := List.length_take
      have l3 : (line.toList.take 5).length = 5 := by omega
      have l4 : ∀ x ∈ line.toList.take 5, x = c := by
        have := List.length_filter_eq_length_iff.1 (show ((line.toList.take 5).filter fun ch => decide (ch = c)).length = (line.toList.take 5).length by omega)
        intro x hx; exact of_decide_eq_true (this x hx)
      refine ⟨c, by omega, ?_, by simpa using k.1.1, k.1.2, k.2⟩
      exact List.eq_replicate_iff.2 ⟨l3, l4⟩
  · cases h

theorem text_ite {c : Prop} [Decidable c] {a b : Option String} (ha : ∀ t, a = some t → t ≠ "") (hb : ∀ t, b = some t → t ≠ "") :
    ∀ t, (if c then a else b) = some t → t ≠ "" := by
  split
  · exact ha
  · exact hb

theorem text_some {a : String} (h : a ≠ "") : ∀ t, some a = some t → t ≠ "" := by
  intro t e; cases e; exact h

/-- Every error has a text, the absence of error (0) has none. -/
theorem n6_error_string (code : Int) :
    (Gen.errno.error_string (α := α) code = none ↔ code = 0) ∧ ∀ t, Gen.errno.error_string (α := α) code = some t → t ≠ "" := by
  unfold Gen.errno.error_string
  simp only [id_run, id_pure]
  by_cases h0 : code = 0
  · rw [if_pos h0]; exact ⟨⟨fun _ => h0, fun _ => rfl⟩, fun t h => by cases h⟩
  · rw [if_neg h0]
    refine ⟨⟨fun h => ?_, fun h => absurd h h0⟩, fun t h => ?_⟩
    · exfalso
      split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · split at h
      · next listed hl =>
        cases h
        refine (?_ : ∀ t, _ = some t → t ≠ "") _ hl
        repeat' first | exact text_some (by decide) | (intro t e; cases e; done) | apply text_ite
      · split at h
        · cases h; decide
        · split at h
          · cases h; decide
          · cases h
            intro h
            have := congrArg String.toList h
            simp at this

end ProjModel.N6Gie
