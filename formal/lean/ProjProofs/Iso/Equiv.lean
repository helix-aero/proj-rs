import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.equiv.s02

/-! # `iso19111::equiv`: names, measures, ellipsoids -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv

open LotC

/-! ## Names -/

theorem same_name_refl (a : String) : same_name (α := ℝ) a a = true := by simp [same_name, Rs.eqIgnoreCase]

theorem same_name_comm (a b : String) : same_name (α := ℝ) a b = same_name (α := ℝ) b a := by
  simp [same_name, Rs.eqIgnoreCase, eq_comm]

/-! ## Numbers -/

theorem close_si_eq (l r e : ℝ) : close_si l r e = decide (|l - r| ≤ e * max |l| |r|) := by
  simp [close_si]

theorem close_si_refl (l e : ℝ) (h : 0 ≤ e) : close_si l l e = true := by
  rw [close_si_eq]; simp; positivity

/-- The error is relative to the larger of the two, so their order does not count. `Measure::_isEquivalentTo` of PROJ 9.9.1 takes
the left one, and can answer yes one way and no the other. -/
theorem close_si_comm (l r e : ℝ) : close_si l r e = close_si r l e := by
  rw [close_si_eq, close_si_eq, abs_sub_comm, max_comm]

/-- What was close relative to the left value alone still is. -/
theorem close_si_of_left (l r e : ℝ) (h0 : 0 ≤ e) (h : |l - r| ≤ e * |l|) : close_si l r e = true := by
  rw [close_si_eq, decide_eq_true_eq]
  exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)

/-- And nothing much more: the values are within an error barely greater of either of them. -/
theorem close_si_left (l r e : ℝ) (h0 : 0 ≤ e) (h1 : e < 1) (h : close_si l r e = true) : |l - r| ≤ e / (1 - e) * |l| := by
  rw [close_si_eq, decide_eq_true_eq] at h
  have p : 0 < 1 - e := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  have a := abs_sub_abs_le_abs_sub r l
  rw [abs_sub_comm] at a
  rcases max_cases |l| |r| with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m] at h <;> nlinarith [abs_nonneg l, abs_nonneg (l - r)]

/-- Against zero, only zero is close, in both directions. -/
theorem close_si_zero (r e : ℝ) (h1 : e < 1) : (close_si 0 r e = true ↔ r = 0) ∧ (close_si r 0 e = true ↔ r = 0) := by
  have k : close_si r 0 e = true ↔ r = 0 := by
    rw [close_si_eq, decide_eq_true_eq, sub_zero, abs_zero, max_eq_left (abs_nonneg r)]
    constructor
    · intro h
      by_contra c
      nlinarith [abs_pos.mpr c]
    · rintro rfl; simp
  exact ⟨by rw [close_si_comm]; exact k, k⟩

theorem measure_equivalent_refl (m : Gen.iso19111.model.Measure ℝ) (c : Gen.iso19111.equiv.Equivalence) : measure_equivalent m m c = true := by
  unfold measure_equivalent
  split_ifs with h
  · simp [Gen.iso19111.model.Measure.beq, Gen.iso19111.model.UnitOfMeasure.eq]
    positivity
  · exact close_si_refl _ _ (by norm_num)

/-- An ellipsoid is equivalent to itself, whatever its name and its axes. -/
theorem ellipsoid_equivalent_refl (e : Gen.iso19111.model.Ellipsoid ℝ) (c : Gen.iso19111.equiv.Equivalence) :
    ellipsoid_equivalent_criterion e e c = true := by
  unfold ellipsoid_equivalent_criterion
  simp only [same_name_refl, measure_equivalent_refl, id_run, id_pure, not_true, and_false, if_false, or_self, CLARKE_1880_MOD, id_bind]
  by_cases k : c = .Strict
  · simp only [k, decide_true, not_true, false_and, if_false, if_true, Bool.and_self]
    cases Gen.iso19111.model.Ellipsoid.semi_minor_axis e <;> cases Gen.iso19111.model.Ellipsoid.declared_inverse_flattening e <;>
      simp only [measure_equivalent_refl, not_true, if_false]
  · simp only [k, decide_false, Bool.false_eq_true, not_false_eq_true, true_and, if_false]
    split_ifs with n
    · rw [close_si_refl _ _ (by norm_num), close_si_refl _ _ (by norm_num), Bool.and_self]
    · cases Gen.iso19111.model.Ellipsoid.semi_minor_axis e <;> cases Gen.iso19111.model.Ellipsoid.declared_inverse_flattening e <;>
        simp only [measure_equivalent_refl, not_true, if_false]

/-- Two dynamic datums that are taken as one name the same deformation model, no name counting as an empty one, in every
criterion (PROJ 9.9.1 does the same). -/
theorem frame_compares_deformation_model (f g : Gen.iso19111.model.GeodeticReferenceFrame ℝ) (c : Gen.iso19111.equiv.Equivalence)
    (hf : f.frame_epoch.isSome) (hg : g.frame_epoch.isSome) (h : frame_equivalent_by f g c = true) :
    equivalent_name_bigger_differences (α := ℝ) (f.deformation_model.getD "") (g.deformation_model.getD "") = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hg
  unfold frame_equivalent_by at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, m⟩, -⟩, -⟩ := h
  simpa [models_equivalent, geodetic_motion, Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch,
    Gen.iso19111.model.GeodeticReferenceFrame.deformation_model', he, he'] using m

/-! ## `equivalent_name_with` on one text

The two sides of the loop do not move together: they meet again only where a pair of letters is compared. -/

/-- What one side of the loop skips without a comparison. -/
noncomputable def skipped (c : NameComparison) (a : Array Char) (x : ℤ × Char) : Option (ℤ × Char) :=
  let ca := lower_ascii (α := ℝ) ((Rs.getO a x.1).getD '\x00')
  if ((ca = ' ' ∧ (Rs.getO a (x.1 + 1)).getD '\x00' = '+') ∧ (Rs.getO a (x.1 + 2)).getD '\x00' = ' ') ∧ (Rs.getO a (x.1 + 3)).getD '\x00' ≠ '\x00' then
    some (x.1 + 3, x.2)
  else if is_ignored_char (α := ℝ) ca = true then some (x.1 + 1, x.2)
  else if (((ca = '1' ∧ ¬ Rs.isDigit (Rs.cp x.2) = true) ∧ (Rs.getO a (x.1 + 1)).getD '\x00' = '9') ∧ is_digit_at (α := ℝ) a (x.1 + 2) = true) ∧
      is_digit_at (α := ℝ) a (x.1 + 3) = true then some (x.1 + 2, '9')
  else if decide (c = NameComparison.BiggerDifferences) = true then
    if (skip_word (α := ℝ) ca a x.1 "zone").1 = true then some (x.1 + 4, x.2)
    else if (skip_word (α := ℝ) ca a x.1 "height").1 = true then some (x.1 + 6, x.2)
    else none
  else none

abbrev Way (c : NameComparison) (a : Array Char) := Relation.ReflTransGen fun x y => skipped c a x = some y

def Meet (c : NameComparison) (a : Array Char) (x y : ℤ × Char) : Prop := Way c a x y ∨ Way c a y x

theorem Meet.symm {c a x y} (h : Meet c a x y) : Meet c a y x := Or.symm h

theorem Meet.move {c a x y x'} (h : Meet c a x y) (e : skipped c a x = some x') : Meet c a x' y := by
  rcases h with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, h1, h2⟩
    · exact Or.inr (Relation.ReflTransGen.single e)
    · rw [e] at h1; cases h1; exact Or.inl h2
  · exact Or.inr (h.tail e)

theorem Meet.eq {c a x y} (h : Meet c a x y) (e1 : skipped c a x = none) (e2 : skipped c a y = none) : x = y := by
  have (x y) (h : Way c a x y) (e : skipped c a x = none) : x = y := by
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, h1, -⟩
    · rfl
    · rw [e] at h1; cases h1
  rcases h with h | h
  · exact this _ _ h e1
  · exact (this _ _ h e2).symm

theorem getD_ne (a : Array Char) (i : ℤ) (h : (Rs.getO a i).getD '\x00' ≠ '\x00') : i.toNat < a.size := by
  by_contra c
  exact h (by simp [Rs.getO, Array.getElem?_eq_none (not_lt.mp c)])

theorem digit_lt (a : Array Char) (i : ℤ) (h : is_digit_at (α := ℝ) a i = true) : i.toNat < a.size := by
  by_contra c
  simp [is_digit_at, Rs.getO, Array.getElem?_eq_none (not_lt.mp c)] at h

theorem skip_word_spec (ca : Char) (a : Array Char) (i : ℤ) (w : String) :
    (skip_word (α := ℝ) ca a i w = (true, i + Rs.slen w) ∧ matches_at (α := ℝ) a i w = true) ∨ skip_word (α := ℝ) ca a i w = (false, i) := by
  unfold skip_word
  simp only [id_run, id_pure]
  split_ifs with h
  · exact Or.inl ⟨rfl, h.2⟩
  · exact Or.inr rfl

theorem shorten_word_spec (ca : Char) (a : Array Char) (i : ℤ) (w : String) :
    (shorten_word (α := ℝ) ca a i w = (true, i + (Rs.slen w - 1)) ∧ matches_at (α := ℝ) a i w = true) ∨ shorten_word (α := ℝ) ca a i w = (false, i) := by
  unfold shorten_word
  simp only [id_run, id_pure]
  split_ifs with h
  · exact Or.inl ⟨rfl, h.2⟩
  · exact Or.inr rfl

theorem matches_lt (a : Array Char) (i : ℤ) (w : String) (k : ℕ) (hk : k < (Rs.chars w).size) (h : matches_at (α := ℝ) a i w = true) :
    (i + k).toNat < a.size := by
  unfold matches_at at h
  rw [Array.all_eq_true] at h
  have := h k (by simpa using hk)
  simp only [Array.getElem_mapIdx] at this
  by_contra c
  simp [Rs.getO, Array.getElem?_eq_none (not_lt.mp c)] at this

theorem ignored_ne : is_ignored_char (α := ℝ) (lower_ascii (α := ℝ) '\x00') = false := by decide

/-- A side always goes forward, and never past the end. -/
theorem skipped_spec (c : NameComparison) (a : Array Char) (x y : ℤ × Char) (x0 : 0 ≤ x.1) (h : skipped c a x = some y) :
    x.1 < y.1 ∧ y.1 ≤ a.size := by
  unfold skipped at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> cases h
  · have := getD_ne _ _ h1.2; simp only; omega
  · have : (Rs.getO a x.1).getD '\x00' ≠ '\x00' := by intro e; rw [e, ignored_ne] at h2; cases h2
    have := getD_ne _ _ this; simp only; omega
  · have := digit_lt _ _ h3.2; simp only; omega
  · rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a x.1).getD '\x00')) a x.1 "zone" with ⟨-, m⟩ | e
    · have := matches_lt a x.1 "zone" 3 (by decide) m; simp only; omega
    · rw [e] at h5; cases h5
  · rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a x.1).getD '\x00')) a x.1 "height" with ⟨-, m⟩ | e
    · have := matches_lt a x.1 "height" 5 (by decide) m; simp only; omega
    · rw [e] at h6; cases h6

theorem lower_ne (ch : Char) (h : ch ≠ '\x00') : lower_ascii (α := ℝ) ch ≠ '\x00' := by
  unfold lower_ascii Rs.lowerC
  split_ifs with c
  · intro e
    simp only [Rs.isUpper, Rs.cp, Bool.and_eq_true, decide_eq_true_eq] at c
    have c' : ch.toNat ≤ 90 := by have := of_decide_eq_true c.2; exact_mod_cast this
    have v : (ch.toNat + 32).isValidChar := Or.inl (by omega)
    have := congrArg Char.toNat e
    rw [Char.toNat_ofNat, if_pos v] at this
    simp at this
  · exact h

theorem accent_ne (ch r : Char) (h : accent_ascii (α := ℝ) ch = some r) : r ≠ '\x00' := by
  unfold accent_ascii at h
  simp only [id_run, id_pure] at h
  split at h <;> cases h <;> decide

theorem ite_ind {β : Type} {p : Prop} [Decidable p] {x y : β} (G : β → Prop) (h1 : p → G x) (h2 : ¬ p → G y) : G (if p then x else y) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

theorem takeWhileA_eq (f : Char → Bool) (s : String) : Rs.takeWhileA f (Rs.chars s) = (s.toList.takeWhile f).toArray := by
  apply Array.toList_inj.mp
  simp [Rs.takeWhileA, Rs.chars, Array.toList_takeWhile]

/-- A text read in step with itself agrees, when no NUL is in it. -/
theorem read_in_step_refl (a : Array Char) (c : NameComparison) (sz : a.size < 400000)
    (nz : ∀ i : ℤ, i.toNat < a.size → (Rs.getO a i).getD '\x00' ≠ '\x00') : read_in_step (α := ℝ) a a c = true := by
  unfold read_in_step
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : r.1 = none ∨ r.1 = some true := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Option Bool × ℤ × ℤ × Char × Char => 0 ≤ r.2.1 ∧ 0 ≤ r.2.2.1 ∧ r.2.1 ≤ a.size ∧ r.2.2.1 ≤ a.size ∧
        Meet c a (r.2.1, r.2.2.2.1) (r.2.2.1, r.2.2.2.2)) (fun r => r.1 = none ∨ r.1 = some true)
      (fun r => (a.size - r.2.1).toNat + (a.size - r.2.2.1).toNat)
      ⟨le_refl _, le_refl _, by simp, by simp, Or.inl Relation.ReflTransGen.refl⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨o, i, j, la, lb⟩ ⟨i0, j0, i1, j1, m⟩
    simp only at i0 j0 i1 j1 m
    simp only
    -- one side moves
    have ma (i' : ℤ) (l : Char) (e : skipped c a (i, la) = some (i', l)) : 0 ≤ i' ∧ 0 ≤ j ∧ i' ≤ a.size ∧ j ≤ a.size ∧ Meet c a (i', l) (j, lb) ∧
        (a.size - i').toNat + (a.size - j).toNat < (a.size - i).toNat + (a.size - j).toNat := by
      have := skipped_spec c a _ _ i0 e
      simp only at this
      exact ⟨by omega, j0, this.2, j1, m.move e, by omega⟩
    have mb (j' : ℤ) (l : Char) (e : skipped c a (j, lb) = some (j', l)) : 0 ≤ i ∧ 0 ≤ j' ∧ i ≤ a.size ∧ j' ≤ a.size ∧ Meet c a (i, la) (j', l) ∧
        (a.size - i).toNat + (a.size - j').toNat < (a.size - i).toNat + (a.size - j).toNat := by
      have := skipped_spec c a _ _ j0 e
      simp only at this
      exact ⟨i0, by omega, i1, this.2, (m.symm.move e).symm, by omega⟩
    let G (v : Id (ForInStep (Option Bool × ℤ × ℤ × Char × Char))) : Prop := (∃ s', v = ForInStep.done s' ∧ (s'.1 = none ∨ s'.1 = some true)) ∨
      ∃ s', v = ForInStep.yield s' ∧ (0 ≤ s'.2.1 ∧ 0 ≤ s'.2.2.1 ∧ s'.2.1 ≤ a.size ∧ s'.2.2.1 ≤ a.size ∧
        Meet c a (s'.2.1, s'.2.2.2.1) (s'.2.2.1, s'.2.2.2.2)) ∧ (a.size - s'.2.1).toNat + (a.size - s'.2.2.1).toNat < (a.size - i).toNat + (a.size - j).toNat
    refine ite_ind G (fun _ => Or.inl ⟨_, rfl, Or.inl rfl⟩) (fun e0 => ?_)
    refine ite_ind G (fun h1 => ?_) (fun h1 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ma (i + 3) la (by unfold skipped; exact if_pos h1)
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    refine ite_ind G (fun k1 => ?_) (fun k1 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mb (j + 3) lb (by unfold skipped; exact if_pos k1)
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    refine ite_ind G (fun _ => Or.inl ⟨_, rfl, Or.inr rfl⟩) (fun _ => ?_)
    refine ite_ind G (fun _ => Or.inl ⟨_, rfl, Or.inr rfl⟩) (fun _ => ?_)
    refine ite_ind G (fun h2 => ?_) (fun h2 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ma (i + 1) la (by unfold skipped; exact (if_neg h1).trans (if_pos h2))
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    refine ite_ind G (fun k2 => ?_) (fun k2 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mb (j + 1) lb (by unfold skipped; exact (if_neg k1).trans (if_pos k2))
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    refine ite_ind G (fun h3 => ?_) (fun h3 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ma (i + 2) '9' (by unfold skipped; exact (if_neg h1).trans ((if_neg h2).trans (if_pos h3)))
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    refine ite_ind G (fun k3 => ?_) (fun k3 => ?_)
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mb (j + 2) '9' (by unfold skipped; exact (if_neg k1).trans ((if_neg k2).trans (if_pos k3)))
      exact Or.inr ⟨_, rfl, ⟨a1, a2, a3, a4, a5⟩, a6⟩
    have n1 (h : ¬ decide (c = NameComparison.BiggerDifferences) = true) : skipped c a (i, la) = none := by
      unfold skipped; exact (if_neg h1).trans ((if_neg h2).trans ((if_neg h3).trans (if_neg h)))
    have n2 (h : ¬ decide (c = NameComparison.BiggerDifferences) = true) : skipped c a (j, lb) = none := by
      unfold skipped; exact (if_neg k1).trans ((if_neg k2).trans ((if_neg k3).trans (if_neg h)))
    have p1 (h : decide (c = NameComparison.BiggerDifferences) = true) : skipped c a (i, la) =
        if (skip_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "zone").1 = true then some (i + 4, la)
        else if (skip_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "height").1 = true then some (i + 6, la) else none := by
      unfold skipped; exact (if_neg h1).trans ((if_neg h2).trans ((if_neg h3).trans (if_pos h)))
    have p2 (h : decide (c = NameComparison.BiggerDifferences) = true) : skipped c a (j, lb) =
        if (skip_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a j).getD '\x00')) a j "zone").1 = true then some (j + 4, lb)
        else if (skip_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a j).getD '\x00')) a j "height").1 = true then some (j + 6, lb) else none := by
      unfold skipped; exact (if_neg k1).trans ((if_neg k2).trans ((if_neg k3).trans (if_pos h)))
    clear h1 h2 h3 k1 k2 k3
    have mm (i' j' : ℤ) (ei : i' = i ∨ skipped c a (i, la) = some (i', la)) (ej : j' = j ∨ skipped c a (j, lb) = some (j', lb)) (one : i < i' ∨ j < j') :
        G (ForInStep.yield (none, i', j', la, lb)) := by
      refine Or.inr ⟨_, rfl, ?_⟩
      simp only
      rcases ei with rfl | ei
      · rcases ej with rfl | ej
        · omega
        · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mb j' lb ej
          exact ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ma i' la ei
        rcases ej with rfl | ej
        · exact ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩
        · have := skipped_spec c a _ _ j0 ej
          simp only at this
          exact ⟨⟨a1, by omega, a3, this.2, (a5.symm.move ej).symm⟩, by omega⟩
    -- both sides stand at a letter: the same one
    have same (e1 : skipped c a (i, la) = none) (e2 : skipped c a (j, lb) = none) : i = j ∧ la = lb ∧ i < a.size ∧
        lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00') ≠ '\x00' := by
      have := m.eq e1 e2
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have l : i < a.size := by
        by_contra q
        exact e0 (by push Not; exact ⟨by simp; omega, by simp; omega⟩)
      exact ⟨rfl, rfl, l, lower_ne _ (nz i (by omega))⟩
    have last (I : ℤ) (l : Char) (h : i ≤ I) (h' : I < a.size) (e : i = j) : G (ForInStep.yield (none, I + 1, I + 1, l, l)) := by
      refine Or.inr ⟨_, rfl, ⟨?_, ?_, ?_, ?_, Or.inl Relation.ReflTransGen.refl⟩, ?_⟩ <;> simp only <;> omega
    refine ite_ind G (fun big => ?_) (fun big => ?_)
    · have p1 := p1 big
      have p2 := p2 big
      have z4 : Rs.slen "zone" = 4 := by decide
      have z6 : Rs.slen "height" = 6 := by decide
      rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "zone" with ⟨u, -⟩ | u <;>
      rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a j).getD '\x00')) a j "zone" with ⟨v, -⟩ | v <;>
      rw [u] at p1 <;> rw [v] at p2 <;> simp only [Bool.false_eq_true, if_false, if_true, z4] at p1 p2
      · rw [u, v, if_pos (Or.inl rfl), z4]; exact mm _ _ (Or.inr p1) (Or.inr p2) (by omega)
      · rw [u, v, if_pos (Or.inl rfl), z4]; exact mm _ _ (Or.inr p1) (Or.inl rfl) (by omega)
      · rw [u, v, if_pos (Or.inr rfl), z4]; exact mm _ _ (Or.inl rfl) (Or.inr p2) (by omega)
      rw [u, v, if_neg (by simp)]
      simp only
      rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "height" with ⟨u, -⟩ | u <;>
      rcases skip_word_spec (lower_ascii (α := ℝ) ((Rs.getO a j).getD '\x00')) a j "height" with ⟨v, -⟩ | v <;>
      rw [u] at p1 <;> rw [v] at p2 <;> simp only [Bool.false_eq_true, if_false, if_true, z6] at p1 p2
      · rw [u, v, if_pos (Or.inl rfl), z6]; exact mm _ _ (Or.inr p1) (Or.inr p2) (by omega)
      · rw [u, v, if_pos (Or.inl rfl), z6]; exact mm _ _ (Or.inr p1) (Or.inl rfl) (by omega)
      · rw [u, v, if_pos (Or.inr rfl), z6]; exact mm _ _ (Or.inl rfl) (Or.inr p2) (by omega)
      rw [u, v, if_neg (by simp)]
      simp only
      obtain ⟨rfl, rfl, l, ne⟩ := same p1 p2
      have w5 : Rs.slen "north" = 5 ∧ Rs.slen "south" = 5 := by decide
      obtain ⟨b, I, t1, t2, t3⟩ : ∃ b I, shorten_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "north" = (b, I) ∧ i ≤ I ∧ I < a.size := by
        rcases shorten_word_spec (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a i "north" with ⟨t, m⟩ | t
        · have := matches_lt a i "north" 4 (by decide) m
          exact ⟨_, _, t, by omega, by omega⟩
        · exact ⟨_, _, t, le_refl _, l⟩
      obtain ⟨b', J, t4, t5, t6⟩ : ∃ b' J, shorten_word (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a I "south" = (b', J) ∧ i ≤ J ∧ J < a.size := by
        rcases shorten_word_spec (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) a I "south" with ⟨t, m⟩ | t
        · have := matches_lt a I "south" 4 (by decide) m
          exact ⟨_, _, t, by omega, by omega⟩
        · exact ⟨_, _, t, t2, t3⟩
      simp only [t1, t4]
      cases ac : accent_ascii (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) with
      | none =>
        simp only [ne_eq, not_true, if_false, ne, not_false_eq_true, if_true]
        cases b <;> simp only [Bool.false_eq_true, not_true, not_false_eq_true, if_true, if_false]
        · exact last J _ t5 t6 rfl
        · exact last I _ t2 t3 rfl
      | some q =>
        simp only [ne_eq, not_true, if_false, accent_ne _ _ ac, not_false_eq_true, if_true]
        cases b <;> simp only [Bool.false_eq_true, not_true, not_false_eq_true, if_true, if_false]
        · exact last J _ t5 t6 rfl
        · exact last I _ t2 t3 rfl
    · obtain ⟨rfl, rfl, l, ne⟩ := same (n1 big) (n2 big)
      cases ac : accent_ascii (α := ℝ) (lower_ascii (α := ℝ) ((Rs.getO a i).getD '\x00')) with
      | none =>
        simp only [ne_eq, not_true, if_false, ne, not_false_eq_true, if_true]
        exact last i _ (le_refl _) l rfl
      | some q =>
        simp only [ne_eq, not_true, if_false, accent_ne _ _ ac, not_false_eq_true, if_true]
        exact last i _ (le_refl _) l rfl
  rcases key with h | h <;> rw [h] <;> rfl

/-- A name is equivalent to itself, with or without the bigger differences. What follows a NUL is not read. -/
theorem equivalent_name_with_refl (s : String) (c : NameComparison) (hs : s.toList.length < 400000) :
    equivalent_name_with (α := ℝ) s s c = true := by
  unfold equivalent_name_with
  simp only [Bool.or_self]
  obtain ⟨a, ha⟩ : ∃ a, a = Rs.takeWhileA (fun ch : Char => decide (ch ≠ '\x00')) (Rs.chars s) := ⟨_, rfl⟩
  rw [← ha]
  refine read_in_step_refl a c ?_ fun i h => ?_
  · rw [ha, Rs.takeWhileA, ← Array.length_toList, Array.toList_takeWhile]
    refine lt_of_le_of_lt (List.takeWhile_sublist _).length_le ?_
    simpa [Rs.chars] using hs
  · simp only [Rs.getO, Array.getElem?_eq_getElem h, Option.getD_some]
    have m : a[i.toNat] ∈ a.toList := by simp
    generalize a[i.toNat] = ch at m
    rw [ha, Rs.takeWhileA, Array.toList_takeWhile] at m
    simpa using List.mem_takeWhile_imp m

/-- The order of two names does not count, whatever the names. -/
theorem equivalent_name_with_comm (a b : String) (c : NameComparison) :
    equivalent_name_with (α := ℝ) a b c = equivalent_name_with (α := ℝ) b a c := by
  unfold equivalent_name_with
  exact Bool.or_comm _ _

theorem equivalent_name_comm (a b : String) : equivalent_name (α := ℝ) a b = equivalent_name (α := ℝ) b a :=
  equivalent_name_with_comm a b _

theorem equivalent_name_bigger_differences_comm (a b : String) :
    equivalent_name_bigger_differences (α := ℝ) a b = equivalent_name_bigger_differences (α := ℝ) b a :=
  equivalent_name_with_comm a b _

/-- The database lookup of a datum by its name goes through `equivalent_name`. -/
theorem equivalent_name_refl (s : String) (hs : s.toList.length < 400000) : equivalent_name (α := ℝ) s s = true :=
  equivalent_name_with_refl s _ hs

/-- A year of two digits is read as `19dd`, as `Identifier::isEquivalentName` of PROJ 9.9.1 does, and another year is another name. -/
theorem equivalent_name_year : equivalent_name (α := ℝ) "North_American_Datum_27" "North American Datum 1927" = true ∧
    equivalent_name (α := ℝ) "North American Datum 1927" "North_American_Datum_27" = true ∧
    equivalent_name (α := ℝ) "North_American_Datum_27" "North American Datum 1983" = false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [equivalent_name, equivalent_name_with, read_in_step, takeWhileA_eq] <;> decide +kernel

/-- `x _IntlFeet` and `x_Feet` are one name in both orders. PROJ 9.9.1 answers no when `x_Feet` comes first. -/
theorem equivalent_name_feet : equivalent_name_bigger_differences (α := ℝ) "x _IntlFeet" "x_Feet" = true ∧
    equivalent_name_bigger_differences (α := ℝ) "x_Feet" "x _IntlFeet" = true := by
  have h : equivalent_name_bigger_differences (α := ℝ) "x _IntlFeet" "x_Feet" = true := by
    simp only [equivalent_name_bigger_differences, equivalent_name_with, read_in_step, takeWhileA_eq]
    decide +kernel
  exact ⟨h, (equivalent_name_bigger_differences_comm _ _).trans h⟩

end ProjModel.Gen.iso19111.equiv
