import ProjProofs.LemmasC
import ProjModel.Gen.projections.axisswap.s02
import ProjProofs.Core.Plan

/-! # `axisswap` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.axisswap

open LotC Gen.engine Gen.engine.plan

/-- What `build` lets through: `axis` has a value in `0..count` at each of the first `count` places, no two the
same, and the signs are `1` or `-1`. -/
structure AxisSwap.Valid (a : AxisSwap ℝ) : Prop where
  count : 0 ≤ a.count ∧ a.count ≤ 4
  range : ∀ i, 0 ≤ i → i < a.count → 0 ≤ Rs.idx a.axis i ∧ Rs.idx a.axis i < a.count
  inj : ∀ i j, 0 ≤ i → i < a.count → 0 ≤ j → j < a.count → Rs.idx a.axis i = Rs.idx a.axis j → i = j
  sign : ∀ i, 0 ≤ i → i < a.count → Rs.idx a.sign i = 1 ∨ Rs.idx a.sign i = -1
  plain : a.plain_swap = true → a.count = 2 ∧ Rs.idx a.axis 0 = 1 ∧ Rs.idx a.axis 1 = 0 ∧
    Rs.idx a.sign 0 = 1 ∧ Rs.idx a.sign 1 = 1

/-- Forward, place by place: the first `count` components are the ones `axis` names, with their sign; the others
are untouched. -/
theorem AxisSwap.permute_forward (self : AxisSwap ℝ) (hv : self.Valid) (c : Gen.engine.Coord ℝ) (j : ℤ) (h0 : 0 ≤ j) (h4 : j < 4) :
    Rs.idx (comps (self.permute c false)) j =
      if j < self.count then Rs.idx (comps c) (Rs.idx self.axis j) * Rs.idx self.sign j else Rs.idx (comps c) j := by
  obtain ⟨⟨hc0, hc4⟩, hr, hi, hs, hp⟩ := hv
  unfold permute
  simp only [id_bind, Bool.false_eq_true, if_false]
  split_ifs with hpl hj hj
  · obtain ⟨e, e0, e1, s0, s1⟩ := hp hpl
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp [comps, e0, e1, s0, s1]
  · obtain ⟨e, e0, e1, s0, s1⟩ := hp hpl
    have : j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl <;> simp [comps]
  all_goals
    generalize hs : Id.run (forIn (Rs.rangeI 0 self.count) _ _) = s
    have key : s.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 → Rs.idx s j =
        if j < self.count then Rs.idx (comps c) (Rs.idx self.axis j) * Rs.idx self.sign j else Rs.idx (comps c) j := by
      rw [← hs]
      refine range_inv 0 self.count hc0 _ _
        (fun i s => s.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 → Rs.idx s j =
          if j < i then Rs.idx (comps c) (Rs.idx self.axis j) * Rs.idx self.sign j else Rs.idx (comps c) j)
        (fun s => s.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 → Rs.idx s j =
          if j < self.count then Rs.idx (comps c) (Rs.idx self.axis j) * Rs.idx self.sign j else Rs.idx (comps c) j)
        ⟨rfl, fun j h0 _ => by rw [if_neg (by omega)]; rfl⟩ (fun s h => h) ?_
      rintro i s hi0 hi1 ⟨a1, a2⟩
      right
      refine ⟨_, rfl, by simp [a1], ?_⟩
      intro j hj0 hj4
      rw [idx_setIdx _ _ _ _ hi0 hj0 (by omega)]
      by_cases e : i = j
      · subst e; rw [if_pos rfl, if_pos (by omega)]; rfl
      · rw [if_neg e, a2 j hj0 hj4]
        by_cases hji : j < i
        · rw [if_pos hji, if_pos (by omega)]
        · rw [if_neg hji, if_neg (by omega)]
    simp only [id_run, id_pure]
    rw [comps_mk s j h0 h4, key.2 j h0 h4]
    simp only [hj, if_true, if_false]

/-- Backward: the component `i` goes back to the place `axis` names. -/
theorem AxisSwap.permute_inverse (self : AxisSwap ℝ) (hv : self.Valid) (c : Gen.engine.Coord ℝ) :
    (∀ i, 0 ≤ i → i < self.count → Rs.idx (comps (self.permute c true)) (Rs.idx self.axis i) =
      Rs.idx (comps c) i * Rs.idx self.sign i) ∧
    (∀ j, self.count ≤ j → j < 4 → Rs.idx (comps (self.permute c true)) j = Rs.idx (comps c) j) := by
  obtain ⟨⟨hc0, hc4⟩, hr, hi, hs, hp⟩ := hv
  unfold permute
  simp only [id_bind, if_true]
  split_ifs with hpl
  · obtain ⟨e, e0, e1, s0, s1⟩ := hp hpl
    constructor
    · intro i h0 h1
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [comps, e0, e1, s0, s1]
    · intro j h0 h1
      have : j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl <;> simp [comps]
  · generalize hs : Id.run (forIn (Rs.rangeI 0 self.count) _ _) = s
    have key : s.size = 4 ∧ (∀ i, 0 ≤ i → i < self.count → Rs.idx s (Rs.idx self.axis i) = Rs.idx (comps c) i * Rs.idx self.sign i) ∧
        (∀ j, self.count ≤ j → j < 4 → Rs.idx s j = Rs.idx (comps c) j) := by
      rw [← hs]
      refine range_inv 0 self.count hc0 _ _
        (fun k s => s.size = 4 ∧ (∀ i, 0 ≤ i → i < k → Rs.idx s (Rs.idx self.axis i) = Rs.idx (comps c) i * Rs.idx self.sign i) ∧
          (∀ j, self.count ≤ j → j < 4 → Rs.idx s j = Rs.idx (comps c) j))
        (fun s => s.size = 4 ∧ (∀ i, 0 ≤ i → i < self.count → Rs.idx s (Rs.idx self.axis i) = Rs.idx (comps c) i * Rs.idx self.sign i) ∧
          (∀ j, self.count ≤ j → j < 4 → Rs.idx s j = Rs.idx (comps c) j))
        ⟨rfl, fun j h0 h1 => by omega, fun _ _ _ => rfl⟩ (fun s h => h) ?_
      rintro k s hk0 hk1 ⟨a1, a2, a3⟩
      have rk := hr k hk0 hk1
      right
      refine ⟨_, rfl, by simp [a1], ?_, ?_⟩
      · intro i hi0 hi1
        have ri := hr i hi0 (by omega)
        rw [idx_setIdx _ _ _ _ rk.1 ri.1 (by omega)]
        by_cases e : i = k
        · subst e; rw [if_pos rfl]; rfl
        · rw [if_neg (fun h => e (hi _ _ hk0 hk1 hi0 (by omega) h).symm), a2 i hi0 (by omega)]
      · intro j hj0 hj4
        rw [idx_setIdx _ _ _ _ rk.1 (by omega) (by omega), if_neg (by omega), a3 j hj0 hj4]
    simp only [id_run, id_pure]
    constructor
    · intro i h0 h1
      have ri := hr i h0 h1
      rw [comps_mk s _ ri.1 (by omega), key.2.1 i h0 h1]
    · intro j h0 h1
      rw [comps_mk s _ (by omega) h1, key.2.2 j h0 h1]

theorem AxisSwap.sign_sq (self : AxisSwap ℝ) (hv : self.Valid) (a : ℝ) (i : ℤ) (h0 : 0 ≤ i) (h1 : i < self.count) :
    a * Rs.idx self.sign i * Rs.idx self.sign i = a := by
  rcases hv.sign i h0 h1 with h | h <;> rw [h] <;> ring

/-- An injection of `0..count` into itself reaches every place. -/
theorem AxisSwap.surj (self : AxisSwap ℝ) (hv : self.Valid) (j : ℤ) (h0 : 0 ≤ j) (h1 : j < self.count) :
    ∃ i, 0 ≤ i ∧ i < self.count ∧ Rs.idx self.axis i = j := by
  have hsub : Set.MapsTo (fun i => Rs.idx self.axis i) (Finset.Ico 0 self.count : Finset ℤ) (Finset.Ico 0 self.count : Finset ℤ) := by
    intro i hi; simp only [Finset.coe_Ico, Set.mem_Ico] at hi ⊢; exact hv.range i hi.1 hi.2
  have hinj : Set.InjOn (fun i => Rs.idx self.axis i) (Finset.Ico 0 self.count : Finset ℤ) := by
    intro a ha b hb hab; simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb; exact hv.inj a b ha.1 ha.2 hb.1 hb.2 hab
  have := Finset.surjOn_of_injOn_of_card_le _ hsub hinj (le_refl _)
  obtain ⟨i, hi, e⟩ := this (by simp only [Finset.coe_Ico, Set.mem_Ico]; exact ⟨h0, h1⟩ : j ∈ _)
  simp only [Finset.coe_Ico, Set.mem_Ico] at hi
  exact ⟨i, hi.1, hi.2, e⟩

/-- `axisswap` undoes itself, both ways, for every order the parser lets through. -/
theorem AxisSwap.round_trip (self : AxisSwap ℝ) (hv : self.Valid) (c : Gen.engine.Coord ℝ) :
    self.permute (self.permute c false) true = c ∧ self.permute (self.permute c true) false = c := by
  have hc := hv.count
  constructor
  · apply coord_ext
    intro j h0 h4
    by_cases hj : j < self.count
    · obtain ⟨i, i0, i1, rfl⟩ := self.surj hv j h0 hj
      rw [(self.permute_inverse hv _).1 i i0 i1, self.permute_forward hv c i i0 (by omega), if_pos i1, self.sign_sq hv _ i i0 i1]
    · rw [(self.permute_inverse hv _).2 j (by omega) h4, self.permute_forward hv c j h0 h4, if_neg hj]
  · apply coord_ext
    intro j h0 h4
    rw [self.permute_forward hv _ j h0 h4]
    split_ifs with hj
    · rw [(self.permute_inverse hv c).1 j h0 hj, self.sign_sq hv _ j h0 hj]
    · exact (self.permute_inverse hv c).2 j (by omega) h4

/-- The affine form the planner merges is the swap itself, both ways. -/
theorem AxisSwap.affine_faithful (self : AxisSwap ℝ) (hv : self.Valid) : Faithful self.toStep := by
  intro inv a h
  have hc := hv.count
  change self.affine inv = some a at h
  unfold affine at h
  simp only [id_bind] at h
  generalize hs : Id.run (forIn (Rs.rangeI 0 self.count) _ _) = s at h
  simp only [id_run, id_pure, Option.some.injEq] at h
  subst h
  cases inv with
  | false =>
    have key : s.1.size = 4 ∧ s.2.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 →
        (Rs.idx s.1 j = if j < self.count then Rs.idx self.axis j else j) ∧
        (Rs.idx s.2 j = if j < self.count then Rs.idx self.sign j else 1) := by
      rw [← hs]
      refine range_inv 0 self.count hc.1 _ _
        (fun i (s : Array ℤ × Array ℝ) => s.1.size = 4 ∧ s.2.size = 4 ∧ ∀ j, 0 ≤ j → j < 4 →
          (Rs.idx s.1 j = if j < i then Rs.idx self.axis j else j) ∧
          (Rs.idx s.2 j = if j < i then Rs.idx self.sign j else 1)) _ ?_ (fun s h => h) ?_
      · refine ⟨by simp, by simp, fun j h0 h4 => ?_⟩
        rw [if_neg (by omega), if_neg (by omega)]
        interval_cases j <;> simp [Array.replicate, List.replicate, one_lit]
      · rintro i ⟨u, v⟩ hi0 hi1 ⟨a1, a2, a3⟩
        simp only at a1 a2 a3
        right
        refine ⟨_, rfl, by simpa using a1, by simpa using a2, fun j h0 h4 => ?_⟩
        simp only [Bool.false_eq_true, if_false]
        rw [idx_setIdx _ _ _ _ hi0 h0 (by omega), idx_setIdx _ _ _ _ hi0 h0 (by omega)]
        by_cases e : i = j
        · subst e; simp
        · rw [if_neg e, if_neg e, (a3 j h0 h4).1, (a3 j h0 h4).2]
          by_cases hj : j < i
          · simp [hj, show j < i + 1 by omega]
          · simp [hj, show ¬ j < i + 1 by omega]
    have hg : (Affine.new s.1 s.2).Good := by
      refine Affine.new_good _ _ key.1 fun j h0 h4 => ?_
      rw [(key.2.2 j h0 h4).1]
      split_ifs with hj
      · have := hv.range j h0 hj; omega
      · omega
    refine ⟨hg, fun c => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    change Except.ok (self.permute c false) = _
    congr 1
    refine coord_ext _ _ fun j h0 h4 => ?_
    rw [self.permute_forward hv c j h0 h4, Affine.apply_eq _ hg c j h0 h4]
    change _ = Rs.idx (comps c) (Rs.idx s.1 j) * Rs.idx s.2 j
    rw [(key.2.2 j h0 h4).1, (key.2.2 j h0 h4).2]
    split_ifs <;> simp
  | true =>
    have key : s.1.size = 4 ∧ s.2.size = 4 ∧
        (∀ i, 0 ≤ i → i < self.count → Rs.idx s.1 (Rs.idx self.axis i) = i ∧ Rs.idx s.2 (Rs.idx self.axis i) = Rs.idx self.sign i) ∧
        (∀ j, self.count ≤ j → j < 4 → Rs.idx s.1 j = j ∧ Rs.idx s.2 j = 1) := by
      rw [← hs]
      refine range_inv 0 self.count hc.1 _ _
        (fun k (s : Array ℤ × Array ℝ) => s.1.size = 4 ∧ s.2.size = 4 ∧
          (∀ i, 0 ≤ i → i < k → Rs.idx s.1 (Rs.idx self.axis i) = i ∧ Rs.idx s.2 (Rs.idx self.axis i) = Rs.idx self.sign i) ∧
          (∀ j, self.count ≤ j → j < 4 → Rs.idx s.1 j = j ∧ Rs.idx s.2 j = 1)) _ ?_ (fun s h => h) ?_
      · refine ⟨by simp, by simp, fun j h0 h4 => by omega, fun j h0 h4 => ?_⟩
        have : 0 ≤ j := by omega
        interval_cases j <;> simp [Array.replicate, List.replicate, one_lit]
      · rintro k ⟨u, v⟩ hk0 hk1 ⟨a1, a2, a3, a4⟩
        simp only at a1 a2 a3 a4
        have rk := hv.range k hk0 hk1
        right
        refine ⟨_, rfl, by simpa using a1, by simpa using a2, fun i hi0 hi1 => ?_, fun j h0 h4 => ?_⟩ <;>
          simp only [if_true]
        · have ri := hv.range i hi0 (by omega)
          rw [idx_setIdx _ _ _ _ rk.1 ri.1 (by omega), idx_setIdx _ _ _ _ rk.1 ri.1 (by omega)]
          by_cases e : i = k
          · subst e; simp
          · have : ¬ Rs.idx self.axis k = Rs.idx self.axis i := fun h => e (hv.inj _ _ hk0 hk1 hi0 (by omega) h).symm
            rw [if_neg this, if_neg this]; exact a3 i hi0 (by omega)
        · rw [idx_setIdx _ _ _ _ rk.1 (by omega) (by omega), idx_setIdx _ _ _ _ rk.1 (by omega) (by omega),
            if_neg (by omega), if_neg (by omega)]
          exact a4 j h0 h4
    have hg : (Affine.new s.1 s.2).Good := by
      refine Affine.new_good _ _ key.1 fun j h0 h4 => ?_
      by_cases hj : j < self.count
      · obtain ⟨i, i0, i1, rfl⟩ := self.surj hv j h0 hj
        rw [(key.2.2.1 i i0 i1).1]; omega
      · rw [(key.2.2.2 j (by omega) h4).1]; omega
    refine ⟨hg, fun c => ?_⟩
    simp only [if_true]
    change Except.ok (self.permute c true) = _
    congr 1
    refine coord_ext _ _ fun j h0 h4 => ?_
    rw [Affine.apply_eq _ hg c j h0 h4]
    change _ = Rs.idx (comps c) (Rs.idx s.1 j) * Rs.idx s.2 j
    by_cases hj : j < self.count
    · obtain ⟨i, i0, i1, rfl⟩ := self.surj hv j h0 hj
      rw [(self.permute_inverse hv c).1 i i0 i1, (key.2.2.1 i i0 i1).1, (key.2.2.1 i i0 i1).2]
    · rw [(self.permute_inverse hv c).2 j (by omega) h4, (key.2.2.2 j (by omega) h4).1, (key.2.2.2 j (by omega) h4).2, mul_one]

end ProjModel.Gen.projections.axisswap
