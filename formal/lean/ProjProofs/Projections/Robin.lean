import ProjProofs.LemmasC
import ProjProofs.Core.HalfTurn
import ProjModel.Gen.projections.robin.s01

/-! # `robin`: the Robinson projection -/

namespace ProjModel.Gen.projections.robin

open Real ProjModel.LotA

/-- The two tables have their nineteen rows: no index of the forward, clamped to 18, is outside. -/
theorem table_sizes : (X : Array (Coefs ℝ)).size = 19 ∧ (Y : Array (Coefs ℝ)).size = 19 := ⟨rfl, rfl⟩

/-- The cubics meet at the nodes: no jump of the map is over `2.5e-7` (1.6 m on the Earth before the factor of the axis). -/
theorem X_continuous : ∀ i ∈ List.range 18, |poly ((X : Array (Coefs ℝ)).getD i default) 5 - ((X : Array (Coefs ℝ)).getD (i + 1) default).c0| ≤ 1.5e-7 := by
  intro i hi
  simp only [List.mem_range] at hi
  interval_cases i <;> simp only [X, poly, Array.getD, List.size_toArray, List.length_cons, List.length_nil] <;> norm_num [abs_le]

theorem Y_continuous : ∀ i ∈ List.range 18, |poly ((Y : Array (Coefs ℝ)).getD i default) 5 - ((Y : Array (Coefs ℝ)).getD (i + 1) default).c0| ≤ 2.5e-7 := by
  intro i hi
  simp only [List.mem_range] at hi
  interval_cases i <;> simp only [Y, poly, Array.getD, List.size_toArray, List.length_cons, List.length_nil] <;> norm_num [abs_le]

/-- The forward answers everywhere, from a row of the table. -/
theorem Robin.forward_total (self : Robin) (lam phi : ℝ) : ∃ k : ℤ, 0 ≤ k ∧ k ≤ 18 ∧ ∃ w,
    Robin.forward self lam phi = .ok (poly (Rs.idx (X : Array (Coefs ℝ)) k) w * 0.8487 * lam,
      if phi < 0 then -(poly (Rs.idx (Y : Array (Coefs ℝ)) k) w * 1.3523) else poly (Rs.idx (Y : Array (Coefs ℝ)) k) w * 1.3523) := by
  have hw : ∀ j : ℤ, 0 ≤ j → j ≤ 18 → Rs.wrapU 64 j = j := by
    intro j h0 h1; unfold Rs.wrapU; exact Int.emod_eq_of_lt h0 (by omega)
  unfold Robin.forward FXC FYC NODES
  simp only [num_isNan, Bool.false_eq_true, ite_false, lit0, pure_ok, throw_error]
  generalize hi : Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.floor (Num.abs phi * C1 + 1.0e-15) : ℝ) = i
  have h0 : 0 ≤ i := by
    rw [← hi]
    have hz : (0 : ℝ) ≤ |phi| * C1 + 1.0e-15 := by
      have : (0 : ℝ) ≤ C1 := by unfold C1; norm_num
      positivity
    have h1 : (0 : ℝ) ≤ (⌊|phi| * C1 + 1.0e-15⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
    have h2 : 0 ≤ (Num.toInt ((⌊|phi| * C1 + 1.0e-15⌋ : ℤ) : ℝ) : ℤ) := by
      show 0 ≤ (if (0 : ℝ) ≤ _ then _ else _ : ℤ)
      rw [ite_eq_left h1, Int.floor_intCast]; exact Int.floor_nonneg.mpr hz
    unfold Rs.satInt
    simp only [num_floor, num_abs]
    split
    · next h => exact absurd h (by have := h2; omega)
    · split
      · norm_num
      · exact h2
  rw [ite_eq_right (not_lt.mpr h0)]
  split
  · refine ⟨18, by norm_num, le_rfl, RAD_TO_DEG * (|phi| - RC1 * ((18 : ℤ) : ℝ)), ?_⟩
    rw [hw 18 (by norm_num) le_rfl]
    split <;> rfl
  · next h =>
    have h : i ≤ 18 := by omega
    refine ⟨i, h0, h, RAD_TO_DEG * (|phi| - RC1 * (i : ℝ)), ?_⟩
    rw [hw i h0 h]
    split <;> rfl

/-- South is the image of north. -/
theorem Robin.odd (self : Robin) (lam phi x y : ℝ) (h : 0 < phi) (ok : Robin.forward self lam phi = .ok (x, y)) :
    Robin.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Robin.forward at *
  simp only [num_isNan, Bool.false_eq_true, ite_false, lit0, pure_ok, throw_error, num_abs, abs_neg, not_lt.mpr h.le,
    neg_lt_zero.mpr h, ite_true] at ok ⊢
  split at ok
  · cases ok
  · next h1 =>
    rw [ite_eq_right h1]
    split at ok
    · next h2 => rw [ite_eq_left h2]; cases ok; rw [mul_neg]
    · next h2 => rw [ite_eq_right h2]; cases ok; rw [mul_neg]

theorem Robin.inverse_error_past_pole (self : Robin) (x y : ℝ) (h : 1.000001 < |y / 1.3523|) :
    Robin.inverse self x y = .error .OutsideDomain := by
  unfold Robin.inverse FYC ONEEPS
  simp only [num_abs, throw_error, pure_ok]
  rw [ite_eq_left (by norm_num at h ⊢; linarith), ite_eq_left h]; rfl

/-- What `inverse_in_map` says of an answer. -/
private def InMap (r : Except Gen.engine.TransformError (ℝ × ℝ)) : Prop := ∀ v, r = .ok v → |v.1| ≤ π

private theorem in_ite {c : Prop} [Decidable c] {a b : Except Gen.engine.TransformError (ℝ × ℝ)} (ha : InMap a)
    (hb : InMap b) : InMap (if c then a else b) := by split <;> assumption

private theorem in_bind {β : Type} {a : Except Gen.engine.TransformError β}
    {k : β → Except Gen.engine.TransformError (ℝ × ℝ)} (h : ∀ v, a = .ok v → InMap (k v)) : InMap (a >>= k) := by
  intro v e
  obtain ⟨u, h1, h2⟩ := LotC.bind_eq_ok e
  exact h u h1 v h2

private theorem in_ok {l p : ℝ} (h : |l| ≤ π) : InMap (pure (l, p)) := by
  intro v e; cases e; exact h

/-- Every answer is a longitude of the map, on the line of the pole too, where PROJ 9.9.1 does not look. -/
theorem Robin.inverse_in_map (self : Robin) (x y lam phi : ℝ) (ok : Robin.inverse self x y = .ok (lam, phi)) :
    |lam| ≤ π := by
  suffices h : InMap (Robin.inverse self x y) from h _ ok
  unfold Robin.inverse
  dsimp only
  repeat' first
    | exact in_ok (Gen.projmath.of_half_turn ‹_›).1
    | apply in_ite
    | (apply in_bind; intro _ _)

end ProjModel.Gen.projections.robin
