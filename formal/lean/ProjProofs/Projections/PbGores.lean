import ProjProofs.Reals
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.hourglass.s02

/-! # `interrupted`: the gores tile the parallel. `hourglass`: symmetries, range -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections

open Real ProjModel.Gen.engine

namespace interrupted

private theorem list_e {ε β σ : Type} (l : List β) (init r : σ) (f : β → σ → Except ε (ForInStep σ)) (P : ℕ → σ → Prop)
    (h0 : P 0 init) (step : ∀ i (h : i < l.length) s t, P i s → f l[i] s = .ok t → ∃ s', t = .yield s' ∧ P (i + 1) s')
    (hr : forIn l init f = .ok r) : P l.length r := by
  induction l generalizing init P with
  | nil => rw [List.forIn_nil] at hr; cases hr; exact h0
  | cons a l ih =>
    rw [List.forIn_cons] at hr
    cases ht : f a init with
    | error e => rw [ht] at hr; cases hr
    | ok t =>
      rw [ht] at hr
      obtain ⟨s', rfl, hp⟩ := step 0 (by simp) init t h0 ht
      exact ih s' (fun i => P (i + 1)) hp (fun i hi s t => step (i + 1) (by simpa using hi) s t) hr

private theorem zero2 : (0.0 : ℝ) = 0 := by norm_num

private theorem push_last (c : Array ℝ) (x : ℝ) {k : ℕ} (h : c.size = k) : (c.push x).getD k 0 = x := by
  subst h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]
  rfl

private theorem push_before (c : Array ℝ) (x : ℝ) {k : ℕ} (h : k < c.size) : (c.push x).getD k 0 = c.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_right h.ne]

private theorem sumF_eq (a : Array ℝ) : Rs.sumF a = a.toList.sum := by
  unfold Rs.sumF
  rw [← Array.foldl_toList]
  have : ∀ (l : List ℝ) (s : ℝ), l.foldl (fun s x => s + x) s = s + l.sum := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b l ih => intro s; rw [List.foldl_cons, ih, List.sum_cons]; ring
  rw [this]
  simp

/-- What an accepted list of gores draws: its sum is not zero, there is one border and one centre per gore, a gore of size `s`
takes `2 π s / total` of longitude after the gores to its west, its centre is its middle, and the last border is one radian
past `π` so that no longitude falls outside. -/
theorem pb_layout (base : Step ℝ) (sizes : Array ℝ) (ra : ℝ) (L : Layout ℝ) (h : layout base sizes ra = .ok L) :
    sizes.toList.sum ≠ 0 ∧ L.lam_centers.size = sizes.size ∧ L.lam_borders.size = sizes.size ∧
      (∀ i < sizes.size, L.lam_centers.getD i 0 =
        -π + π * (2 * (sizes.toList.take i).sum + sizes.getD i 0) / sizes.toList.sum) ∧
      (∀ i, i + 1 < sizes.size → L.lam_borders.getD i 0 = -π + 2 * π * (sizes.toList.take (i + 1)).sum / sizes.toList.sum) ∧
      (∀ i, i + 1 = sizes.size → L.lam_borders.getD i 0 = π + 1) := by
  unfold layout at h
  simp only [sumF_eq, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, num_isFinite, not_true, or_false,
    ite_false, num_eq, num_pi, zero2, ← Array.forIn_toList (xs := sizes)] at h
  split_ifs at h with c0
  refine ⟨c0, ?_⟩
  generalize hT : sizes.toList.sum = T at *
  split at h
  · cases h
  next v hv =>
  have inv := list_e sizes.toList _ v _ (fun i (s : ℝ × Array ℝ × Array ℝ × Array ℝ) =>
      s.1 = -π + 2 * π * (sizes.toList.take i).sum / T ∧ s.2.2.1.size = i ∧ s.2.2.2.size = i ∧
      (∀ k < i, s.2.2.1.getD k 0 = -π + π * (2 * (sizes.toList.take k).sum + sizes.getD k 0) / T) ∧
      (∀ k < i, s.2.2.2.getD k 0 = -π + 2 * π * (sizes.toList.take (k + 1)).sum / T))
    (by simp) (by
      rintro i hi ⟨a, b, c, d⟩ t ⟨h1, h2, h3, h4, h5⟩ ht
      dsimp only at h1 h2 h3 h4 h5 ht
      split at ht
      · cases ht
      cases ht
      refine ⟨_, rfl, ?_⟩
      have e : sizes.getD i 0 = sizes.toList[i] := by
        have hi' : i < sizes.size := by simpa using hi
        simp [Array.getD, hi']
      have st : (sizes.toList.take (i + 1)).sum = (sizes.toList.take i).sum + sizes.toList[i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
      have new : a + sizes.toList[i] * π / T * 2.0 = -π + 2 * π * (sizes.toList.take (i + 1)).sum / T := by
        rw [h1, st, show (2.0 : ℝ) = 2 by norm_num]; ring
      refine ⟨new, by simp [h2], by simp [h3], ?_, ?_⟩
      · intro k hk
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · rw [push_before _ _ (by omega), h4 k hk]
        · rw [push_last _ _ h2, e, h1]
          ring
      · intro k hk
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · rw [push_before _ _ (by omega), h5 k hk]
        · rw [push_last _ _ h3, ← new]) hv
  obtain ⟨-, i2, i3, i4, i5⟩ := inv
  rw [Array.length_toList] at i2 i3 i4 i5
  have pos : 0 < sizes.size := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply c0
    rw [← hT, show sizes.toList = [] from List.eq_nil_of_length_eq_zero (by simpa using h0)]
    rfl
  have cond : 0 ≤ Int.ofNat v.2.2.2.size - 1 ∧ Int.ofNat v.2.2.2.size - 1 < Int.ofNat v.2.2.2.size := by
    rw [i3]
    exact ⟨by simp; omega, by simp⟩
  split at h
  · cases h
  rw [ite_eq_left cond] at h
  have key : L.lam_centers = v.2.2.1 ∧ L.lam_borders = Rs.setIdx v.2.2.2 (Int.ofNat v.2.2.2.size - 1)
      (Rs.idx v.2.2.2 (Int.ofNat v.2.2.2.size - 1) + 1.0) := by
    split_ifs at h <;> cases h <;> exact ⟨rfl, rfl⟩
  obtain ⟨k1, k2⟩ := key
  have k3 : (Int.ofNat v.2.2.2.size - 1).toNat = sizes.size - 1 := by rw [i3]; simp
  rw [k1, k2]
  unfold Rs.setIdx Rs.idx
  rw [k3]
  refine ⟨i2, by simp [i3], i4, ?_, ?_⟩
  · intro i hi
    rw [← i5 i (by omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, show sizes.size - 1 ≠ i by omega]
  · rintro i hi
    have := i5 i (by omega)
    rw [hi, List.take_of_length_le (by simp), hT, mul_div_assoc, div_self c0] at this
    rw [show sizes.size - 1 = i by omega]
    have hs : i < v.2.2.2.size := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hs, ite_true, Option.getD_some, Array.getElem?_eq_getElem hs] at this ⊢
    rw [this]
    norm_num
    ring

/-- Gores of positive sizes follow one another from west to east: each centre is strictly between the border before it and its
own, and the first is east of `-π`. -/
theorem pb_layout_order (base : Step ℝ) (sizes : Array ℝ) (ra : ℝ) (L : Layout ℝ) (h : layout base sizes ra = .ok L)
    (pos : ∀ s ∈ sizes.toList, 0 < s) (i : ℕ) (hi : i < sizes.size) :
    -π < L.lam_centers.getD i 0 ∧ L.lam_centers.getD i 0 < L.lam_borders.getD i 0 ∧
      (i + 1 < sizes.size → L.lam_borders.getD i 0 < L.lam_centers.getD (i + 1) 0) := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := pb_layout base sizes ra L h
  have hp := pi_pos
  have at_pos : ∀ k, k < sizes.size → 0 < sizes.getD k 0 := by
    intro k hk
    have : sizes.getD k 0 = sizes[k] := by simp [Array.getD, hk]
    rw [this]
    exact pos _ (by simp)
  have take_nonneg : ∀ k, 0 ≤ (sizes.toList.take k).sum := fun k =>
    List.sum_nonneg fun s hs => (pos s (List.mem_of_mem_take hs)).le
  have take_succ : ∀ k, k < sizes.size → (sizes.toList.take (k + 1)).sum = (sizes.toList.take k).sum + sizes.getD k 0 := by
    intro k hk
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    simp [Array.getD, hk]
  have total : ∀ k, (sizes.toList.take k).sum ≤ sizes.toList.sum := by
    intro k
    have e : (sizes.toList.take k).sum + (sizes.toList.drop k).sum = sizes.toList.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have := List.sum_nonneg (l := sizes.toList.drop k) fun s hs => (pos s (List.mem_of_mem_drop hs)).le
    linarith
  have hT : 0 < sizes.toList.sum := by
    have := take_succ i hi
    linarith [take_nonneg i, at_pos i hi, total (i + 1)]
  rw [h4 i hi]
  refine ⟨?_, ?_, fun hn => ?_⟩
  · have : 0 < π * (2 * (sizes.toList.take i).sum + sizes.getD i 0) / sizes.toList.sum :=
      div_pos (mul_pos hp (by linarith [take_nonneg i, at_pos i hi])) hT
    linarith
  · rcases Nat.lt_or_ge (i + 1) sizes.size with hn | hn
    · rw [h5 i hn, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hT, take_succ i hi]
      nlinarith [at_pos i hi]
    · rw [h6 i (by omega)]
      have : π * (2 * (sizes.toList.take i).sum + sizes.getD i 0) / sizes.toList.sum ≤ 2 * π := by
        rw [div_le_iff₀ hT]
        nlinarith [at_pos i hi, take_succ i hi, total (i + 1)]
      linarith
  · rw [h5 i hn, h4 (i + 1) hn, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hT]
    nlinarith [at_pos (i + 1) hn]

end interrupted

namespace hourglass

/-- The central meridian is an axis of symmetry. -/
theorem Hourglass.pb_forward_neg_lam (self : Hourglass ℝ) (lam phi : ℝ) :
    self.forward (-lam) phi = (self.forward lam phi).map fun p => (-p.1, p.2) := by
  unfold Hourglass.forward
  show Except.ok _ = Except.ok _
  congr 2
  ring

/-- So is the equator, on a sphere. -/
theorem Hourglass.pb_forward_neg_phi (self : Hourglass ℝ) (hs : self.ellips = false) (lam phi : ℝ) (h : phi ≠ 0) :
    self.forward lam (-phi) = (self.forward lam phi).map fun p => (p.1, -p.2) := by
  unfold Hourglass.forward
  simp only [hs, Bool.false_eq_true, ite_false, num_sin, num_abs, sin_neg, abs_neg, show (0.0 : ℝ) = 0 by norm_num]
  show Except.ok _ = Except.ok _
  congr 2
  rcases lt_or_gt_of_ne h with c | c
  · rw [ite_eq_left (show -phi ≥ 0 by linarith), ite_eq_right (show ¬ phi ≥ 0 by linarith)]; norm_num
  · rw [ite_eq_right (show ¬ -phi ≥ 0 by linarith), ite_eq_left (show phi ≥ 0 by linarith)]; norm_num

/-- The equator is one point: the waist of the hourglass. -/
theorem Hourglass.pb_forward_equator (self : Hourglass ℝ) (hs : self.ellips = false) (hn : 0 < self.n) (h1 : self.np1 = self.n + 1)
    (lam : ℝ) : self.forward lam 0 = .ok (0, 0) := by
  unfold Hourglass.forward
  simp only [hs, Bool.false_eq_true, ite_false, num_sin, num_abs, sin_zero, abs_zero, mul_zero, num_powf]
  rw [zero_rpow (by rw [h1]; positivity), zero_rpow (by rw [h1]; positivity), mul_zero, mul_zero]

/-- An answer of the inverse: a latitude on a sphere, and with `+outinvalid=k` a longitude within `(2k - 1)` half turns. -/
theorem Hourglass.pb_inverse_range (self : Hourglass ℝ) (x y lam phi : ℝ) (h : self.inverse x y = .ok (lam, phi)) :
    (self.ellips = false → |phi| ≤ π / 2) ∧
      (1 ≤ self.outinvalid → |lam| ≤ (2 * self.outinvalid - 1) * π + 1.0e-7) := by
  unfold Hourglass.inverse at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, num_abs, num_asin, num_pi, num_ofInt] at h
  have asin_le : ∀ v s : ℝ, s = 1.0 ∨ s = -1.0 → |arcsin v * s| ≤ π / 2 := by
    intro v s hs
    have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [abs_mul, this, mul_one, abs_le]
    exact ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  split at h
  · have := pi_pos
    injection h with h
    injection h with e1 e2
    subst e1 e2
    refine ⟨fun _ => by rw [show (0.0 : ℝ) = 0 by norm_num, abs_zero]; positivity, fun k => ?_⟩
    have k' : (1 : ℝ) ≤ self.outinvalid := by exact_mod_cast k
    rw [show (0.0 : ℝ) = 0 by norm_num, abs_zero]
    have : 0 ≤ (2 * (self.outinvalid : ℝ) - 1) * π := by nlinarith
    linarith [show (0 : ℝ) < 1.0e-7 by norm_num]
  split at h
  · cases h
  refine ⟨fun hs => ?_, fun k => ?_⟩
  · simp only [hs, Bool.false_eq_true, ite_false] at h
    split_ifs at h <;> injection h with h <;> injection h with _ e2 <;> rw [← e2]
    all_goals first | exact asin_le _ _ (.inl rfl) | exact asin_le _ _ (.inr rfl)
  · rw [ite_eq_left (show self.outinvalid ≠ 0 by omega)] at h
    split at h
    · cases h
    next c =>
    injection h with h
    injection h with e1 _
    rw [← e1]
    rw [gt_iff_lt, not_lt] at c
    refine c.trans (le_of_eq ?_)
    unfold LAM_SLOP
    norm_num
    ring

/-- An accepted `+n` or `+s` is positive. -/
theorem pb_positive_param (params : Params) (key : String) (v : ℝ) (h : positive_param params key = .ok v) : 0 < v := by
  unfold positive_param at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, show (0.0 : ℝ) = 0 by norm_num,
    show (1.0 : ℝ) = 1 by norm_num] at h
  split at h
  · split at h
    · cases h
    · split_ifs at h with c
      cases h
      exact not_le.mp c
  · split_ifs at h with c
    cases h
    exact one_pos

end hourglass

end ProjModel.Gen.projections
