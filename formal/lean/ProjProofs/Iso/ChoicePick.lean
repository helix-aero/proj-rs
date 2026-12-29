import ProjProofs.Iso.Alternatives

/-! # `iso19111::alternatives`: the accuracy of the candidate `pick` keeps -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- The item `k` passes the tests of `pick` that do not depend on the choice so far. -/
def Elig (self : Alternatives ℝ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (k : ℤ) : Prop :=
  Alternatives.covers (boxOf way (Rs.idx self.items k)).1 (boxOf way (Rs.idx self.items k)).2 point (self.axes way) = true ∧
    ex.contains (some k) = false ∧ (inst = .InstantiableOnly → (Rs.idx self.items k).instantiable = true)

/-- What holds after the first `n` candidates of `l`, with the choice `r`. -/
structure PickInv (alt : Alternatives ℝ) (l : Array ℤ) (E : ℤ → Prop) (n : ℕ) (r : Option ℤ × ℝ) : Prop where
  seen : r.1 ≠ none → ∃ k, ∃ h : k < l.size, k < n ∧ E l[k]
  empty : r.1 = none → ∀ k, (h : k < l.size) → k < n → ¬ E l[k]
  acc : ∀ i, r.1 = some i → r.2 = (Rs.idx alt.items i).accuracy
  first : r.1 ≠ none → ∀ k, (h : k < l.size) → k < n → E l[k] → (∀ k', (h' : k' < l.size) → k' < k → ¬ E l[k']) →
    0 ≤ (Rs.idx alt.items l[k]).accuracy → 0 ≤ r.2 ∧ r.2 ≤ (Rs.idx alt.items l[k]).accuracy
  best : r.1 ≠ none → 0 ≤ r.2 → ∀ k, (h : k < l.size) → k < n → E l[k] → (Rs.idx alt.items l[k]).offshore = false →
    0 ≤ (Rs.idx alt.items l[k]).accuracy → r.2 ≤ (Rs.idx alt.items l[k]).accuracy

theorem pickInv_step {self l E n r r'} (h : PickInv self l E n r) (hn : n < l.size)
    (c : (r' = r ∧ (¬ E l[n] ∨ (r.1 ≠ none ∧ ((Rs.idx self.items l[n]).offshore = true ∨
            ¬ (0 ≤ (Rs.idx self.items l[n]).accuracy ∧ (Rs.idx self.items l[n]).accuracy < r.2))))) ∨
         (r' = (some l[n], (Rs.idx self.items l[n]).accuracy) ∧ E l[n] ∧
            (r.1 = none ∨ (0 ≤ (Rs.idx self.items l[n]).accuracy ∧ (Rs.idx self.items l[n]).accuracy < r.2) ∨
              (Rs.idx self.items l[n]).accuracy = r.2))) :
    PickInv self l E (n + 1) r' := by
  have split : ∀ k, k < n + 1 → k < n ∨ k = n := fun k hk => by omega
  rcases c with ⟨rfl, c⟩ | ⟨rfl, en, c⟩
  · refine ⟨fun e => by obtain ⟨m, hm, mn, em⟩ := h.seen e; exact ⟨m, hm, by omega, em⟩, fun e k hk hkn => ?_, h.acc, fun e k hk hkn ek fk ak => ?_, fun e a0 k hk hkn ek o ak => ?_⟩
    · rcases split k hkn with hkn | rfl
      · exact h.empty e k hk hkn
      · rcases c with c | ⟨c, _⟩
        · exact c
        · exact absurd e c
    · rcases split k hkn with hkn | rfl
      · exact h.first e k hk hkn ek fk ak
      · rcases c with c | _
        · exact absurd ek c
        · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp e
          obtain ⟨m, hm, mk, em⟩ := h.seen e
          exact absurd em (fk m hm mk)
    · rcases split k hkn with hkn | rfl
      · exact h.best e a0 k hk hkn ek o ak
      · rcases c with c | ⟨_, c | c⟩
        · exact absurd ek c
        · rw [o] at c; cases c
        · push_neg at c; exact c ak
  · refine ⟨fun _ => ⟨n, hn, by omega, en⟩, fun e => (by cases e), fun i e => (by cases e; rfl), fun _ k hk hkn ek fk ak => ?_, fun _ a0 k hk hkn ek o ak => ?_⟩
    · rcases split k hkn with hkn | rfl
      · rcases c with c | ⟨c0, c⟩ | c
        · exact absurd ek (h.empty c k hk hkn)
        · cases e : r.1 with
          | none => exact absurd ek (h.empty e k hk hkn)
          | some j =>
            have := h.first (by simp [e]) k hk hkn ek fk ak
            exact ⟨c0, by dsimp only; linarith [this.2]⟩
        · cases e : r.1 with
          | none => exact absurd ek (h.empty e k hk hkn)
          | some j =>
            have := h.first (by simp [e]) k hk hkn ek fk ak
            dsimp only; rw [c]; exact this
      · exact ⟨ak, le_refl _⟩
    · rcases split k hkn with hkn | rfl
      · dsimp only at a0 ⊢
        cases e : r.1 with
        | none => exact absurd ek (h.empty e k hk hkn)
        | some j =>
          rcases c with c | ⟨c0, c⟩ | c
          · rw [e] at c; cases c
          · have := h.best (by simp [e]) (by linarith) k hk hkn ek o ak
            linarith
          · rw [c] at a0 ⊢
            exact h.best (by simp [e]) a0 k hk hkn ek o ak
      · exact le_refl _

/-- The invariant at the end of the loop of `pick`. -/
theorem pick_inv (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) : ∃ r, r.1 = self.pick l point ex inst way ∧ PickInv self l (Elig self point ex inst way) l.size r := by
  unfold Alternatives.pick
  simp only [id_bind]
  generalize hr : Id.run (forIn l _ _) = r
  refine ⟨r, rfl, ?_⟩
  rw [← hr]
  refine array_inv l _ _ (fun n (r : Option ℤ × ℝ) => PickInv self l (Elig self point ex inst way) n r)
    (fun r : Option ℤ × ℝ => PickInv self l (Elig self point ex inst way) l.size r) ?_ (fun _ h => h) ?_
  · exact ⟨fun h => absurd rfl h, fun _ k _ h => by omega, fun i h => (by cases h), fun h => absurd rfl h, fun h => absurd rfl h⟩
  rintro n hn ⟨best, acc⟩ hp
  refine Or.inr ?_
  have keep : (¬ Elig self point ex inst way l[n] ∨ (best ≠ none ∧ ((Rs.idx self.items l[n]).offshore = true ∨
      ¬ (0 ≤ (Rs.idx self.items l[n]).accuracy ∧ (Rs.idx self.items l[n]).accuracy < acc)))) →
      PickInv self l (Elig self point ex inst way) (n + 1) (best, acc) :=
    fun c => pickInv_step hp hn (Or.inl ⟨rfl, c⟩)
  by_cases c1 : ex.contains (some l[n]) = true
  · exact ⟨_, by rw [if_pos c1]; rfl, keep (Or.inl fun e => by rw [e.2.1] at c1; cases c1)⟩
  rw [if_neg c1]
  by_cases c2 : Alternatives.covers (boxOf way (Rs.idx self.items l[n])).1 (boxOf way (Rs.idx self.items l[n])).2 point (self.axes way) = true
  swap
  · exact ⟨_, by rw [if_pos (by cases way <;> exact c2)]; rfl, keep (Or.inl fun e => c2 e.1)⟩
  rw [if_neg (by cases way <;> exact not_not.mpr c2)]
  split_ifs with c3
  · refine ⟨_, rfl, keep ?_⟩
    rcases c3 with c3 | ⟨q, d⟩
    swap
    · exact Or.inl fun e => d (e.2.2 q)
    cases best with
    | none => exact absurd rfl c3
    | some j =>
      refine Or.inr ⟨by simp, ?_⟩
      by_cases o : (Rs.idx self.items l[n]).offshore = true
      · exact Or.inl o
      refine Or.inr fun ⟨a, b⟩ => c3 ?_
      simp [o, a, b, zero_lit]
  · have en : Elig self point ex inst way l[n] := ⟨c2, by simpa using c1, fun q => by_contra fun d => c3 (Or.inr ⟨q, d⟩)⟩
    refine ⟨_, rfl, pickInv_step hp hn (Or.inr ⟨rfl, en, ?_⟩)⟩
    cases best with
    | none => exact Or.inl rfl
    | some j =>
      refine Or.inr ?_
      have a := not_not.mp (fun a => c3 (Or.inl a))
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at a
      rcases a.1 with a | a
      · exact Or.inl ⟨by simpa [zero_lit] using a.1, by simpa using a.2⟩
      · exact Or.inr (by simpa using a.1.1.1)

/-- A choice whose accuracy is known is at least as accurate as every other eligible candidate of known accuracy that
is not offshore. -/
theorem pick_known_is_most_accurate (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ))
    (inst : Instantiability) (way : Gen.proj.Direction) (i j : ℤ) (h : self.pick l point ex inst way = some i)
    (hi : 0 ≤ (Rs.idx self.items i).accuracy) (hj : j ∈ l) (ej : Elig self point ex inst way j)
    (o : (Rs.idx self.items j).offshore = false) (aj : 0 ≤ (Rs.idx self.items j).accuracy) :
    (Rs.idx self.items i).accuracy ≤ (Rs.idx self.items j).accuracy := by
  obtain ⟨r, e, inv⟩ := pick_inv self l point ex inst way
  rw [h] at e
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hj
  have a := inv.acc i e
  have := inv.best (by simp [e]) (by rw [a]; exact hi) k hk hk ej o aj
  rwa [a] at this

/-- When the first eligible candidate of the list has a known accuracy, the choice has a known accuracy too, and is no
worse: an operation of unknown accuracy never takes its place. -/
theorem pick_never_replaces_known_by_unknown (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ))
    (ex : Array (Option ℤ)) (inst : Instantiability) (way : Gen.proj.Direction) (k : ℕ) (hk : k < l.size)
    (ek : Elig self point ex inst way l[k]) (first : ∀ k', (h' : k' < l.size) → k' < k → ¬ Elig self point ex inst way l[k'])
    (ak : 0 ≤ (Rs.idx self.items l[k]).accuracy) :
    ∃ i, self.pick l point ex inst way = some i ∧ 0 ≤ (Rs.idx self.items i).accuracy ∧
      (Rs.idx self.items i).accuracy ≤ (Rs.idx self.items l[k]).accuracy := by
  obtain ⟨r, e, inv⟩ := pick_inv self l point ex inst way
  cases g : r.1 with
  | none => exact absurd ek (inv.empty g k hk hk)
  | some i =>
    have := inv.first (by simp [g]) k hk hk ek first ak
    rw [inv.acc i g] at this
    exact ⟨i, e ▸ g, this⟩

/-- `pick` gives nothing only when no candidate of the list is eligible. -/
theorem pick_none (self : Alternatives ℝ) (l : Array ℤ) (point : Option (ℝ × ℝ)) (ex : Array (Option ℤ)) (inst : Instantiability)
    (way : Gen.proj.Direction) (h : self.pick l point ex inst way = none) (j : ℤ) (hj : j ∈ l) :
    ¬ Elig self point ex inst way j := by
  obtain ⟨r, e, inv⟩ := pick_inv self l point ex inst way
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hj
  exact inv.empty (e.trans h) k hk hk

end ProjModel.Gen.iso19111.alternatives
