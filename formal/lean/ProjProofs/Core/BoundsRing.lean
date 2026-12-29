import ProjProofs.LemmasC
import ProjModel.Gen.proj.bounds.s02

/-! # The longitude extremes of a ring that does not cross the antimeridian -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj.bounds

open LotC

/-- `find_previous_index` answers a place of the array for any place of an array that holds no `HUGE`. -/
theorem BoundsR.previous_in_range (data : Array ℝ) (i : ℤ) (i0 : 0 ≤ i) (i1 : i < data.size)
    (h : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ)) :
    ∃ p : ℤ, 0 ≤ p ∧ p < data.size ∧ find_previous_index i data = p := by
  have q0 : 0 ≤ (if i = 0 then (data.size : ℤ) - 1 else i - 1) := by split_ifs <;> omega
  have q1 : (if i = 0 then (data.size : ℤ) - 1 else i - 1) < data.size := by split_ifs <;> omega
  refine ⟨_, q0, q1, ?_⟩
  unfold find_previous_index
  simp only [id_run, id_pure, bind_pure, Int.ofNat_eq_natCast]
  refine while_inv Rs.loopFuel _ _ (fun p : Int => p = if i = 0 then (data.size : Int) - 1 else i - 1)
    (fun p : Int => p = if i = 0 then (data.size : Int) - 1 else i - 1) (fun _ => 0) rfl
    (by show 0 < 1000000; omega) ?_
  rintro k p rfl
  have c : ¬ (Num.eq (Rs.idx data (if i = 0 then (data.size : Int) - 1 else i - 1)) (HUGE : ℝ) ∧
      (if i = 0 then (data.size : Int) - 1 else i - 1) ≠ i) := fun c => h _ q0 q1 c.1
  exact Or.inl ⟨_, by rw [if_pos c], rfl⟩

/-- One of the values, and below all of them. -/
def BoundsR.IsMin (data : Array ℝ) (v : ℝ) : Prop :=
  (∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ v = Rs.idx data j) ∧ ∀ j : ℤ, 0 ≤ j → j < data.size → v ≤ Rs.idx data j

/-- An invariant through a `for`, followed by the rest of the function. -/
theorem BoundsR.range_bind {σ γ : Type} {Q : γ → Prop} {n : ℤ} {s : σ} {f : ℤ → σ → Id (ForInStep σ)}
    {k : σ → Id γ} (P : ℤ → σ → Prop) (hn : 0 ≤ n) (h0 : P 0 s) (hk : ∀ r, P n r → Q (k r))
    (step : ∀ i s, 0 ≤ i → i < n → P i s →
      (∃ s', f i s = .done s' ∧ Q (k s')) ∨ (∃ s', f i s = .yield s' ∧ P (i + 1) s')) :
    Q (forIn (Rs.rangeI 0 n) s f >>= k) :=
  range_inv 0 n hn s f P (fun r => Q (k r)) h0 hk step

/-- A ring of finite longitudes no two of which are 200 degrees apart: the minimum that takes the antimeridian
into account is the ordinary one, one of the values and below all of them. -/
theorem BoundsR.antimeridian_min_narrow (data : Array ℝ) (ne : 0 < data.size)
    (fin : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j < (HUGE : ℝ))
    (narrow : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size → |Rs.idx data j - Rs.idx data k| < 200) :
    BoundsR.IsMin data (antimeridian_min data) := by
  have nh : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ) := fun j a b => (fin j a b).ne
  have z200 : (200.0 : ℝ) = 200 := by norm_num
  have m200 : (-200.0 : ℝ) = -200 := by norm_num
  unfold antimeridian_min
  simp only [id_run, bind_pure, Int.ofNat_eq_natCast]
  refine BoundsR.range_bind (n := data.size)
    (fun k (s : ℝ × ℝ × ℤ × Bool) => s.2.2.1 = 0 ∧ s.2.2.2 = false ∧
      ((k = 0 ∧ s.2.1 = (HUGE : ℝ)) ∨ ∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ s.2.1 = Rs.idx data j) ∧
      ∀ j : ℤ, 0 ≤ j → j < k → j < data.size → s.2.1 ≤ Rs.idx data j)
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun j j0 j1 => by omega⟩
  · rintro ⟨pm, mv, cr, pos⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1
    have h3' : ∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ mv = Rs.idx data j := by
      rcases h3 with ⟨c, _⟩ | h
      · omega
      · exact h
    obtain ⟨j, j0, j1, e⟩ := h3'
    have c2 : ¬ (0 : ℤ) = 2 := by decide
    have c4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [if_neg c2, if_neg c4, id_pure]
    exact ⟨⟨j, j0, j1, e⟩, fun k k0 k1 => h4 k k0 k1 k1⟩
  · rintro i ⟨pm, mv, cr, pos⟩ i0 i1 ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h2
    obtain ⟨p, p0, p1, hp⟩ := BoundsR.previous_in_range data i i0 i1 nh
    have d := abs_lt.mp (narrow p i p0 p1 i0 i1)
    have c0 : ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) := nh i i0 i1
    have c1 : ¬ ((200 : ℝ) ≤ Rs.idx data p - Rs.idx data i) := by linarith [d.2]
    have c2 : ¬ (Rs.idx data p - Rs.idx data i ≤ (-200 : ℝ)) := by linarith [d.1]
    refine Or.inr ?_
    by_cases lt : Rs.idx data i < mv
    · refine ⟨(pm, Rs.idx data i, 0, false), ?_, rfl, rfl, Or.inr ⟨i, i0, i1, rfl⟩, fun j j0 j1 j2 => ?_⟩
      · simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, c1, c2, false_and, if_false,
          Bool.false_eq_true, num_lt, lt, if_true]
        rfl
      · show Rs.idx data i ≤ Rs.idx data j
        by_cases e : j = i
        · rw [e]
        · exact lt.le.trans (h4 j j0 (by omega) j2)
    · refine ⟨(pm, mv, 0, false), ?_, rfl, rfl, ?_, fun j j0 j1 j2 => ?_⟩
      · simp only [if_neg c0, hp, num_ge, num_le, num_sub, z200, m200, c1, c2, false_and, if_false,
          Bool.false_eq_true, num_lt, lt]
        rfl
      · rcases h3 with ⟨_, h⟩ | h
        · exact absurd (h ▸ fin i i0 i1) lt
        · exact Or.inr h
      · show mv ≤ Rs.idx data j
        by_cases e : j = i
        · rw [e]; exact not_lt.mp lt
        · exact h4 j j0 (by omega) j2

def BoundsR.IsMax (data : Array ℝ) (v : ℝ) : Prop :=
  (∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ v = Rs.idx data j) ∧ ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≤ v

/-- The same for the maximum, with longitudes above `-HUGE` too. -/
theorem BoundsR.antimeridian_max_narrow (data : Array ℝ) (ne : 0 < data.size)
    (fin : ∀ j : ℤ, 0 ≤ j → j < data.size → -(HUGE : ℝ) < Rs.idx data j ∧ Rs.idx data j < (HUGE : ℝ))
    (narrow : ∀ j k : ℤ, 0 ≤ j → j < data.size → 0 ≤ k → k < data.size → |Rs.idx data j - Rs.idx data k| < 200) :
    BoundsR.IsMax data (antimeridian_max data) := by
  have nh : ∀ j : ℤ, 0 ≤ j → j < data.size → Rs.idx data j ≠ (HUGE : ℝ) := fun j a b => (fin j a b).2.ne
  have hpos : -(HUGE : ℝ) ≠ HUGE := by
    have := fin 0 le_rfl (by omega)
    exact (this.1.trans this.2).ne
  have z200 : (200.0 : ℝ) = 200 := by norm_num
  have m200 : (-200.0 : ℝ) = -200 := by norm_num
  unfold antimeridian_max
  simp only [id_run, bind_pure, Int.ofNat_eq_natCast]
  refine BoundsR.range_bind (n := data.size)
    (fun k (s : ℝ × ℝ × Bool × ℤ) => s.2.2.2 = 0 ∧ s.2.2.1 = false ∧
      ((k = 0 ∧ s.2.1 = -(HUGE : ℝ)) ∨ ∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ s.2.1 = Rs.idx data j) ∧
      ∀ j : ℤ, 0 ≤ j → j < k → j < data.size → Rs.idx data j ≤ s.2.1)
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun j j0 j1 => by omega⟩
  · rintro ⟨nm, mv, neg, cr⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1
    have h3' : ∃ j : ℤ, 0 ≤ j ∧ j < data.size ∧ mv = Rs.idx data j := by
      rcases h3 with ⟨c, _⟩ | h
      · omega
      · exact h
    obtain ⟨j, j0, j1, e⟩ := h3'
    have c2 : ¬ (0 : ℤ) = 2 := by decide
    have c4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [if_neg c2, if_neg c4, id_pure]
    exact ⟨⟨j, j0, j1, e⟩, fun k k0 k1 => h4 k k0 k1 k1⟩
  · rintro i ⟨nm, mv, neg, cr⟩ i0 i1 ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h2
    obtain ⟨p, p0, p1, hp⟩ := BoundsR.previous_in_range data i i0 i1 nh
    have d := abs_lt.mp (narrow p i p0 p1 i0 i1)
    have c0 : ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) := nh i i0 i1
    have c1 : ¬ ((200 : ℝ) ≤ Rs.idx data p - Rs.idx data i) := by linarith [d.2]
    have c2 : ¬ (Rs.idx data p - Rs.idx data i ≤ (-200 : ℝ)) := by linarith [d.1]
    have mh : ¬ Num.eq mv (HUGE : ℝ) := by
      rcases h3 with ⟨_, h⟩ | ⟨j, j0, j1, h⟩
      · show mv ≠ HUGE
        rw [h]; exact hpos
      · show mv ≠ HUGE
        rw [h]; exact nh j j0 j1
    refine Or.inr ?_
    by_cases lt : mv < Rs.idx data i
    · have c : (mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ) :=
        ⟨Or.inl lt, c0⟩
      refine ⟨(nm, Rs.idx data i, false, 0), ?_, rfl, rfl, Or.inr ⟨i, i0, i1, rfl⟩, fun j j0 j1 j2 => ?_⟩
      · simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, c1, c2, c, false_and, if_false,
          Bool.false_eq_true, if_true]
        rfl
      · show Rs.idx data j ≤ Rs.idx data i
        by_cases e : j = i
        · rw [e]
        · exact (h4 j j0 (by omega) j2).trans lt.le
    · have c : ¬ ((mv < Rs.idx data i ∨ Num.eq mv (HUGE : ℝ)) ∧ ¬ Num.eq (Rs.idx data i) (HUGE : ℝ)) :=
        fun c => c.1.elim lt mh
      refine ⟨(nm, mv, false, 0), ?_, rfl, rfl, ?_, fun j j0 j1 j2 => ?_⟩
      · simp only [if_neg c0, hp, num_ge, num_le, num_sub, num_gt, z200, m200, c1, c2, c, false_and, if_false,
          Bool.false_eq_true]
        rfl
      · rcases h3 with ⟨_, h⟩ | h
        · exact absurd (h ▸ (fin i i0 i1).1) lt
        · exact Or.inr h
      · show Rs.idx data j ≤ mv
        by_cases e : j = i
        · rw [e]; exact not_lt.mp lt
        · exact h4 j j0 (by omega) j2

end ProjModel.Gen.proj.bounds
