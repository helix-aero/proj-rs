import ProjProofs.Core.Geodesic

/-! # `geodesic`: `Lengths`, the distance and the reduced length -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-- Asked for the distance alone, `lengths` answers Karney's eq. 7: `A₁ (σ₁₂ + B₁(σ₂) - B₁(σ₁))`, with `B₁` the
sine series of the six `C1` coefficients. -/
theorem lengths_distance (g : Geodesic ℝ) (eps sig12 s1 s2 d1 d2 : ℝ) (cb : ℝ × ℝ) (ca : Array ℝ) :
    let B := fun σ => ∑ i ∈ Finset.range 6, Rs.idx (c1f eps ca) ((i : ℤ) + 1) * Real.sin (2 * (((i : ℤ) + 1 : ℤ) : ℝ) * σ)
    (g.lengths eps sig12 ⟨Real.sin s1, Real.cos s1, d1⟩ ⟨Real.sin s2, Real.cos s2, d2⟩ cb 1 ca).1.s12b =
      (1 + a1m1f eps) * (sig12 + (B s2 - B s1)) := by
  intro B
  have w1 : ¬ Rs.bitAnd 1 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show ¬ Rs.bitAnd 1 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 1 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 1 1 ≠ 0; decide
  have w3 : ¬ Rs.bitAnd 1 (WANT_M12B (α := ℝ)) ≠ 0 := by show ¬ Rs.bitAnd 1 2 ≠ 0; decide
  have w4 : ¬ Rs.bitAnd 1 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 1 (Rs.bitOr 8 16) ≠ 0; decide
  have n : (N_SERIES (α := ℝ)) = ((6 : ℕ) : ℤ) := rfl
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  unfold Geodesic.lengths
  simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, decide_true, decide_false, Bool.false_eq_true, or_false, if_true, if_false,
    n, sin_series_eq, num_add, num_mul, num_sub, l1]
  rfl

/-- Distances along one geodesic add up: from `σ₁` to `σ₂` and on to `σ₃` is from `σ₁` to `σ₃`. -/
theorem lengths_distance_add (g : Geodesic ℝ) (eps s1 s2 s3 d1 d2 d3 : ℝ) (cb : ℝ × ℝ) (ca : Array ℝ) :
    let p := fun (s d : ℝ) => (⟨Real.sin s, Real.cos s, d⟩ : Sig ℝ)
    let L := fun (x y : ℝ) (p1 p2 : Sig ℝ) => (g.lengths eps (y - x) p1 p2 cb 1 ca).1.s12b
    L s1 s2 (p s1 d1) (p s2 d2) + L s2 s3 (p s2 d2) (p s3 d3) = L s1 s3 (p s1 d1) (p s3 d3) := by
  intro p L
  simp only [L, p, lengths_distance]
  ring

private theorem horner3_zero (p : Array ℝ) : polyvalx 3 p 0 = Rs.idx p 3 := by
  unfold polyvalx
  have h0 : ¬ (3 : ℤ) < 0 := by omega
  simp only [h0, if_false, id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel _ _ (fun s => ∃ k : ℕ, k ≤ 3 ∧ s = (((k : ℤ) + 1), Rs.idx p k, (3 : ℤ) - k))
    (fun s => s.2.1 = Rs.idx p 3) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, rfl⟩ (by simp [Rs.loopFuel]) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (3 : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, if_pos h, ?_⟩
    have : k = 3 := by omega
    simp [this]
  · refine Or.inr ⟨_, if_neg h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [mul_zero, zero_add]
    congr 1

private theorem series_zero (x y : ℝ) : sin_series x y #[0, 0, 0, 0, 0, 0, 0] 6 = 0 := by
  have h : Rs.rangeI 0 (Int.tdiv 6 2) = #[0, 1, 2] := by
    apply Array.ext'; simp [Rs.rangeI, List.range_succ]
  have o : Rs.bitAnd 6 1 = 0 := by decide
  have z (i : ℤ) : Rs.idx (#[0, 0, 0, 0, 0, 0, 0] : Array ℝ) i = 0 := by
    unfold Rs.idx
    generalize i.toNat = n
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl
  unfold sin_series
  rw [h]
  simp [o, z, zero_lit, id_bind, ← Array.forIn_toList]

private theorem coeffs_zero (coeff : Array ℝ) : fourier 0 coeff #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by
  have r : Rs.rangeI 1 (N_SERIES (α := ℝ) + 1) = #[1, 2, 3, 4, 5, 6] := by
    apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
  unfold fourier
  rw [r]
  simp [sq, Rs.setIdx, id_bind, ← Array.forIn_toList]

/-- On the sphere (`eps = 0`, `dn = 1`, `ep2 = 0`), asked for everything: the distance is the arc, the reduced
length its sine and both geodesic scales its cosine. -/
theorem lengths_sphere (g : Geodesic ℝ) (hg : g.ep2 = 0) (sig12 s1 s2 : ℝ) (cb : ℝ × ℝ) :
    let r := (g.lengths 0 sig12 ⟨Real.sin s1, Real.cos s1, 1⟩ ⟨Real.sin s2, Real.cos s2, 1⟩ cb 31 #[0, 0, 0, 0, 0, 0, 0]).1
    r.s12b = sig12 ∧ r.m0 = 0 ∧ r.m12b = Real.sin (s2 - s1) ∧ r.big_m12 = Real.cos (s2 - s1) ∧
      r.big_m21 = Real.cos (s2 - s1) := by
  intro r
  have w1 : Rs.bitAnd 31 (Rs.bitOr (Rs.bitOr (Rs.bitOr (WANT_M12B (α := ℝ)) (WANT_M0 (α := ℝ))) (WANT_M12 (α := ℝ)))
      (WANT_M21 (α := ℝ))) ≠ 0 := by show Rs.bitAnd 31 (Rs.bitOr (Rs.bitOr (Rs.bitOr 2 4) 8) 16) ≠ 0; decide
  have w2 : Rs.bitAnd 31 (WANT_S12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 31 1 ≠ 0; decide
  have w3 : Rs.bitAnd 31 (WANT_M12B (α := ℝ)) ≠ 0 := by show Rs.bitAnd 31 2 ≠ 0; decide
  have w4 : Rs.bitAnd 31 (Rs.bitOr (WANT_M12 (α := ℝ)) (WANT_M21 (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 31 (Rs.bitOr 8 16) ≠ 0; decide
  have w5 : Rs.bitAnd 31 (WANT_M12 (α := ℝ)) ≠ 0 := by show Rs.bitAnd 31 8 ≠ 0; decide
  have w6 : Rs.bitAnd 31 (WANT_M21 (α := ℝ)) ≠ 0 := by show Rs.bitAnd 31 16 ≠ 0; decide
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have i4 (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  have m : Int.tdiv (6 : ℤ) 2 = 3 := by decide
  have rg : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have s0 : sq (0 : ℝ) = 0 := by simp [sq]
  have a1 : a1m1f (0 : ℝ) = 0 := by
    simp only [a1m1f, n, m, rg, and_self, if_true, Except.toOption, Option.getD_some, s0, horner3_zero,
      show (3 : ℤ) + 1 = 4 from rfl, i4, idx3, num_add, num_sub, num_div]
    norm_num
  have a2 : a2m1f (0 : ℝ) = 0 := by
    simp only [a2m1f, n, m, rg, and_self, if_true, Except.toOption, Option.getD_some, s0, horner3_zero,
      show (3 : ℤ) + 1 = 4 from rfl, i4, idx3, num_add, num_sub, num_div]
    norm_num
  have z7 : Array.replicate (Int.toNat (NC (α := ℝ))) (0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := rfl
  have c1 : c1f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by simp only [c1f, id_run, id_pure, coeffs_zero]
  have c2 : c2f (0 : ℝ) #[0, 0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0, 0] := by simp only [c2f, id_run, id_pure, coeffs_zero]
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have er : r = (g.lengths 0 sig12 ⟨Real.sin s1, Real.cos s1, 1⟩ ⟨Real.sin s2, Real.cos s2, 1⟩ cb 31
      #[0, 0, 0, 0, 0, 0, 0]).1 := rfl
  unfold Geodesic.lengths at er
  simp only [id_run, id_pure, id_bind, w1, w2, w3, w4, w5, w6, decide_true, or_true, if_true, zero_lit, z7, a1, a2, c1, c2, n,
    series_zero, l1, num_add, num_mul, num_sub, num_div, sub_self, sub_zero, add_zero, zero_add, mul_zero, zero_mul, zero_div,
    ne_eq, not_false_eq_true, hg] at er
  rw [er]
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · simp [Real.sin_sub]; ring
  · simp [Real.cos_sub]; ring
  · simp [Real.cos_sub]; ring

end ProjModel.Gen.geodesic
