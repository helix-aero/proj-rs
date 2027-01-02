import ProjProofs.Core.Projmath
import ProjModel.Gen.tmerc.s00

/-! # `tmerc`: the Krueger map is conformal, on the sphere and on the ellipsoid -/

namespace ProjModel.X2Tmerc

open Real LemmasB Gen.projmath

/-! ## The tables -/

theorem x2_polyval_0 (x : ℝ) (p : Array ℝ) :
    polyval x p 0 = Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 := ⟨999999, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]

theorem x2_polyval_1 (x : ℝ) (p : Array ℝ) :
    polyval x p 1 = Rs.idx p 1 * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 := ⟨999998, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]

theorem x2_polyval_2 (x : ℝ) (p : Array ℝ) :
    polyval x p 2 = (Rs.idx p 2 * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]

theorem x2_polyval_3 (x : ℝ) (p : Array ℝ) :
    polyval x p 3 = ((Rs.idx p 3 * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 := ⟨999996, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]


theorem x2_polyval_4 (x : ℝ) (p : Array ℝ) :
    polyval x p 4 = (((Rs.idx p 4 * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 := ⟨999995, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]

theorem x2_polyval_5 (x : ℝ) (p : Array ℝ) :
    polyval x p 5 = ((((Rs.idx p 5 * x + Rs.idx p 4) * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x +
      Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 + 1 := ⟨999994, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, Bind.bind, Pure.pure]

theorem x2_slice_idx (a : Array ℝ) (o : ℕ) (j : ℕ) (h : o + j < a.size) :
    Rs.idx (Rs.slice a o (Int.ofNat a.size)) j = Rs.idx a ((o + j : ℕ) : ℤ) := by
  unfold Rs.idx Rs.slice
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega)]
  simp [h]


/-- `Σ q nⁱ cʲ` over a list of `(q, i, j)`. -/
noncomputable def x2_evalList (l : List (ℤ × ℕ × ℕ)) (n c : ℝ) : ℝ :=
  (l.map fun t => (t.1 : ℝ) * n ^ t.2.1 * c ^ t.2.2).sum

theorem x2_evalList_bound (l : List (ℤ × ℕ × ℕ)) {n c : ℝ} (r : ℚ) (hr : 0 ≤ r) (hn : |n| ≤ r) (hc : |c| ≤ 1) :
    |x2_evalList l n c| ≤ ((l.map fun t => |(t.1 : ℚ)| * r ^ t.2.1).sum : ℚ) := by
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  unfold x2_evalList
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (by simpa using ih))
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 := pow_le_one₀ (n := t.2.2) (abs_nonneg c) hc
    calc |(t.1 : ℝ)| * |n| ^ t.2.1 * |c| ^ t.2.2 ≤ |(t.1 : ℝ)| * (r : ℝ) ^ t.2.1 * 1 := by gcongr
      _ = _ := mul_one _

/-- The quotient of `P² D³ - (1 - n²)⁴` by `n⁷`, times `4294967296`: part 1. -/

theorem x2_coef_bound (l : List (ℤ × ℕ × ℕ)) (K : ℚ) (hK : 0 < K) (b : ℚ)
    (hb : (l.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ b * K) {n : ℝ} (hn : |n| ≤ 1 / 100) (f : ℝ) (k : ℕ)
    (hf : f = n ^ k * (x2_evalList l n 1 / K)) : |f| ≤ b * |n| ^ k := by
  have h := (x2_evalList_bound l (1 / 100) (by norm_num) (n := n) (c := 1) (by push_cast; exact hn) (by simp)).trans
    (Rat.cast_le.mpr hb)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  push_cast at h
  rw [hf, abs_mul, abs_pow, mul_comm]
  gcongr
  rw [abs_div, abs_of_pos hK', div_le_iff₀ hK']
  exact h

set_option maxRecDepth 100000 in
theorem x2_phi_to_chi (n : ℝ) : auxlat_coeffs n .Geographic .Conformal = some
    #[n ^ 1 * ((-(2)) + n * ((2 / 3) + n * ((4 / 3) + n * ((-(82 / 45)) + n * ((32 / 45) + n * (4642 / 4725)))))),
      n ^ 2 * ((5 / 3) + n * ((-(16 / 15)) + n * ((-(13 / 9)) + n * ((904 / 315) + n * (-(1522 / 945)))))),
      n ^ 3 * ((-(26 / 15)) + n * ((34 / 21) + n * ((8 / 5) + n * (-(12686 / 2835))))),
      n ^ 4 * ((1237 / 630) + n * ((-(12 / 5)) + n * (-(24832 / 14175)))),
      n ^ 5 * ((-(734 / 315)) + n * (109598 / 31185)),
      n ^ 6 * (444337 / 155925)] := by
  have sl : ∀ (o j : ℕ) (v : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = v := by
    intro o j v h hv; rw [x2_slice_idx _ _ _ (by rw [show (COEFFS (α := ℝ)).size = 150 from rfl]; exact h), hv]
  have c87 := (sl 87 0 (-2.0) (by norm_num) rfl).trans (show _ = (-2 : ℝ) by norm_num)
  have c88 := (sl 87 1 (2.0 / 3.0) (by norm_num) rfl).trans (show _ = (2 / 3 : ℝ) by norm_num)
  have c89 := (sl 87 2 (4.0 / 3.0) (by norm_num) rfl).trans (show _ = (4 / 3 : ℝ) by norm_num)
  have c90 := (sl 87 3 (-82.0 / 45.0) (by norm_num) rfl).trans (show _ = (-82 / 45 : ℝ) by norm_num)
  have c91 := (sl 87 4 (32.0 / 45.0) (by norm_num) rfl).trans (show _ = (32 / 45 : ℝ) by norm_num)
  have c92 := (sl 87 5 (4642.0 / 4725.0) (by norm_num) rfl).trans (show _ = (4642 / 4725 : ℝ) by norm_num)
  have c93 := (sl 93 0 (5.0 / 3.0) (by norm_num) rfl).trans (show _ = (5 / 3 : ℝ) by norm_num)
  have c94 := (sl 93 1 (-16.0 / 15.0) (by norm_num) rfl).trans (show _ = (-16 / 15 : ℝ) by norm_num)
  have c95 := (sl 93 2 (-13.0 / 9.0) (by norm_num) rfl).trans (show _ = (-13 / 9 : ℝ) by norm_num)
  have c96 := (sl 93 3 (904.0 / 315.0) (by norm_num) rfl).trans (show _ = (904 / 315 : ℝ) by norm_num)
  have c97 := (sl 93 4 (-1522.0 / 945.0) (by norm_num) rfl).trans (show _ = (-1522 / 945 : ℝ) by norm_num)
  have c98 := (sl 98 0 (-26.0 / 15.0) (by norm_num) rfl).trans (show _ = (-26 / 15 : ℝ) by norm_num)
  have c99 := (sl 98 1 (34.0 / 21.0) (by norm_num) rfl).trans (show _ = (34 / 21 : ℝ) by norm_num)
  have c100 := (sl 98 2 (8.0 / 5.0) (by norm_num) rfl).trans (show _ = (8 / 5 : ℝ) by norm_num)
  have c101 := (sl 98 3 (-12686.0 / 2835.0) (by norm_num) rfl).trans (show _ = (-12686 / 2835 : ℝ) by norm_num)
  have c102 := (sl 102 0 (1237.0 / 630.0) (by norm_num) rfl).trans (show _ = (1237 / 630 : ℝ) by norm_num)
  have c103 := (sl 102 1 (-12.0 / 5.0) (by norm_num) rfl).trans (show _ = (-12 / 5 : ℝ) by norm_num)
  have c104 := (sl 102 2 (-24832.0 / 14175.0) (by norm_num) rfl).trans (show _ = (-24832 / 14175 : ℝ) by norm_num)
  have c105 := (sl 105 0 (-734.0 / 315.0) (by norm_num) rfl).trans (show _ = (-734 / 315 : ℝ) by norm_num)
  have c106 := (sl 105 1 (109598.0 / 31185.0) (by norm_num) rfl).trans (show _ = (109598 / 31185 : ℝ) by norm_num)
  have c107 := (sl 107 0 (444337.0 / 155925.0) (by norm_num) rfl).trans (show _ = (444337 / 155925 : ℝ) by norm_num)
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c87 c88 c89 c90 c91 c92 c93 c94 c95 c96 c97 c98 c99 c100 c101 c102 c103 c104 c105 c106 c107
  have hk : AUX_NUMBER (α := ℝ) * AuxLat.index (α := ℝ) .Conformal + AuxLat.index (α := ℝ) .Geographic = 24 := rfl
  have h1 : Rs.idx (PTRS (α := ℝ)) 24 = 87 := rfl
  have h2 : Rs.idx (PTRS (α := ℝ)) (24 + 1) = 108 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := ℝ)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  have ho : ORDER (α := ℝ) = 6 := rfl
  unfold auxlat_coeffs
  simp only [Id.run, Bind.bind, Pure.pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  simp only [ho, show ¬ (87 : ℤ) = 108 by norm_num, ite_false, AuxLat.toIdx]
  norm_num
  simp only [Except.toOption, Option.getD_some, x2_polyval_0, x2_polyval_1, x2_polyval_2, x2_polyval_3, x2_polyval_4, x2_polyval_5,
    c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107]
  have h6 : ∀ a b c d e f : ℝ, Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate 6 (0 : ℝ))
      0 a) 1 b) 2 c) 3 d) 4 e) 5 f = #[a, b, c, d, e, f] := by
    intros; rfl
  rw [h6]
  simp only [Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxRecDepth 100000 in
theorem x2_chi_to_mu (n : ℝ) : auxlat_coeffs n .Conformal .Rectifying = some
    #[n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800)))))),
      n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360)))))),
      n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440)))),
      n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600))),
      n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840))),
      n ^ 6 * (212378941 / 319334400)] := by
  have sl : ∀ (o j : ℕ) (v : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = v := by
    intro o j v h hv; rw [x2_slice_idx _ _ _ (by rw [show (COEFFS (α := ℝ)).size = 150 from rfl]; exact h), hv]
  have c66 := (sl 66 0 (1.0 / 2.0) (by norm_num) rfl).trans (show _ = (1 / 2 : ℝ) by norm_num)
  have c67 := (sl 66 1 (-2.0 / 3.0) (by norm_num) rfl).trans (show _ = (-2 / 3 : ℝ) by norm_num)
  have c68 := (sl 66 2 (5.0 / 16.0) (by norm_num) rfl).trans (show _ = (5 / 16 : ℝ) by norm_num)
  have c69 := (sl 66 3 (41.0 / 180.0) (by norm_num) rfl).trans (show _ = (41 / 180 : ℝ) by norm_num)
  have c70 := (sl 66 4 (-127.0 / 288.0) (by norm_num) rfl).trans (show _ = (-127 / 288 : ℝ) by norm_num)
  have c71 := (sl 66 5 (7891.0 / 37800.0) (by norm_num) rfl).trans (show _ = (7891 / 37800 : ℝ) by norm_num)
  have c72 := (sl 72 0 (13.0 / 48.0) (by norm_num) rfl).trans (show _ = (13 / 48 : ℝ) by norm_num)
  have c73 := (sl 72 1 (-3.0 / 5.0) (by norm_num) rfl).trans (show _ = (-3 / 5 : ℝ) by norm_num)
  have c74 := (sl 72 2 (557.0 / 1440.0) (by norm_num) rfl).trans (show _ = (557 / 1440 : ℝ) by norm_num)
  have c75 := (sl 72 3 (281.0 / 630.0) (by norm_num) rfl).trans (show _ = (281 / 630 : ℝ) by norm_num)
  have c76 := (sl 72 4 (-1983433.0 / 1935360.0) (by norm_num) rfl).trans (show _ = (-1983433 / 1935360 : ℝ) by norm_num)
  have c77 := (sl 77 0 (61.0 / 240.0) (by norm_num) rfl).trans (show _ = (61 / 240 : ℝ) by norm_num)
  have c78 := (sl 77 1 (-103.0 / 140.0) (by norm_num) rfl).trans (show _ = (-103 / 140 : ℝ) by norm_num)
  have c79 := (sl 77 2 (15061.0 / 26880.0) (by norm_num) rfl).trans (show _ = (15061 / 26880 : ℝ) by norm_num)
  have c80 := (sl 77 3 (167603.0 / 181440.0) (by norm_num) rfl).trans (show _ = (167603 / 181440 : ℝ) by norm_num)
  have c81 := (sl 81 0 (49561.0 / 161280.0) (by norm_num) rfl).trans (show _ = (49561 / 161280 : ℝ) by norm_num)
  have c82 := (sl 81 1 (-179.0 / 168.0) (by norm_num) rfl).trans (show _ = (-179 / 168 : ℝ) by norm_num)
  have c83 := (sl 81 2 (6601661.0 / 7257600.0) (by norm_num) rfl).trans (show _ = (6601661 / 7257600 : ℝ) by norm_num)
  have c84 := (sl 84 0 (34729.0 / 80640.0) (by norm_num) rfl).trans (show _ = (34729 / 80640 : ℝ) by norm_num)
  have c85 := (sl 84 1 (-3418889.0 / 1995840.0) (by norm_num) rfl).trans (show _ = (-3418889 / 1995840 : ℝ) by norm_num)
  have c86 := (sl 86 0 (212378941.0 / 319334400.0) (by norm_num) rfl).trans (show _ = (212378941 / 319334400 : ℝ) by norm_num)
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c66 c67 c68 c69 c70 c71 c72 c73 c74 c75 c76 c77 c78 c79 c80 c81 c82 c83 c84 c85 c86
  have hk : AUX_NUMBER (α := ℝ) * AuxLat.index (α := ℝ) .Rectifying + AuxLat.index (α := ℝ) .Conformal = 22 := rfl
  have h1 : Rs.idx (PTRS (α := ℝ)) 22 = 66 := rfl
  have h2 : Rs.idx (PTRS (α := ℝ)) (22 + 1) = 87 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := ℝ)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  have ho : ORDER (α := ℝ) = 6 := rfl
  unfold auxlat_coeffs
  simp only [Id.run, Bind.bind, Pure.pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  simp only [ho, show ¬ (66 : ℤ) = 87 by norm_num, ite_false, AuxLat.toIdx]
  norm_num
  simp only [Except.toOption, Option.getD_some, x2_polyval_0, x2_polyval_1, x2_polyval_2, x2_polyval_3, x2_polyval_4, x2_polyval_5,
    c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, c81, c82, c83, c84, c85, c86]
  have h6 : ∀ a b c d e f : ℝ, Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate 6 (0 : ℝ))
      0 a) 1 b) 2 c) 3 d) 4 e) 5 f = #[a, b, c, d, e, f] := by
    intros; rfl
  rw [h6]
  simp only [Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ## The kernel shared by the conformal maps -/

open Filter Topology Gen.tmerc

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and the scale is `k` along the parallel and `k (1 + d)` along the meridian (`d = 0`: exactly
conformal). `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in
semi-major axes. -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k d : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * (1 + d) * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k d A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hd : 0 < 1 + d) (hq : q = (1 + d) * M / P) (hk : 0 < k)
    (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) : ConformalAt f P M lam phi k d := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp

theorem x2_arg {C D : ℝ → ℝ} {c d t : ℝ} (hC : HasDerivAt C c t) (hD : HasDerivAt D d t) (h : 0 < C t ∨ D t ≠ 0) :
    HasDerivAt (fun s => Complex.arg ⟨C s, D s⟩) ((C t * d - D t * c) / (C t ^ 2 + D t ^ 2)) t := by
  have hf : HasDerivAt (fun s => (⟨C s, D s⟩ : ℂ)) (⟨c, d⟩ : ℂ) t := by
    have := hC.ofReal_comp.add (hD.ofReal_comp.mul_const Complex.I)
    have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
    simp only [e]
    exact this
  have hl := hf.clog_real (show (⟨C t, D t⟩ : ℂ) ∈ Complex.slitPlane from h)
  have := (Complex.imCLM.hasFDerivAt (x := Complex.log ⟨C t, D t⟩)).comp_hasDerivAt t hl
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => (Complex.log_im _).symm)).congr_deriv ?_
  show ((⟨c, d⟩ : ℂ) / ⟨C t, D t⟩).im = _
  rw [Complex.div_im, Complex.normSq_mk]
  simp only
  rw [← sq, ← sq]
  ring

theorem x2_rows {p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3) (e3 : m3 = p1 * q2 - p2 * q1)
    (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0)
    {X Y z : ℝ} (h : X ^ 2 + Y ^ 2 + z ^ 2 = 1) :
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1 ∧
    (p1 * X + p2 * Y + p3 * z) ^ 2 + (q1 * X + q2 * Y + q3 * z) ^ 2 = 1 - (m1 * X + m2 * Y + m3 * z) ^ 2 := by
  have c1 : p1 ^ 2 + q1 ^ 2 + m1 ^ 2 = 1 := by
    rw [e1]
    linear_combination (p2 ^ 2 + p3 ^ 2) * hq + (1 - q1 ^ 2) * hp - (p2 * q2 + p3 * q3 - p1 * q1) * hpq
  have c2 : p2 ^ 2 + q2 ^ 2 + m2 ^ 2 = 1 := by
    rw [e2]
    linear_combination (p1 ^ 2 + p3 ^ 2) * hq + (1 - q2 ^ 2) * hp - (p1 * q1 + p3 * q3 - p2 * q2) * hpq
  have c3 : p3 ^ 2 + q3 ^ 2 + m3 ^ 2 = 1 := by
    rw [e3]
    linear_combination (p1 ^ 2 + p2 ^ 2) * hq + (1 - q3 ^ 2) * hp - (p1 * q1 + p2 * q2 - p3 * q3) * hpq
  have d1 : p1 * p2 + q1 * q2 + m1 * m2 = 0 := by
    rw [e1, e2]
    linear_combination -(p1 * p2) * hq - q1 * q2 * hp + (p1 * q2 + p2 * q1) * hpq
  have d2 : p1 * p3 + q1 * q3 + m1 * m3 = 0 := by
    rw [e1, e3]
    linear_combination -(p1 * p3) * hq - q1 * q3 * hp + (p1 * q3 + p3 * q1) * hpq
  have d3 : p2 * p3 + q2 * q3 + m2 * m3 = 0 := by
    rw [e2, e3]
    linear_combination -(p2 * p3) * hq - q2 * q3 * hp + (p2 * q3 + p3 * q2) * hpq
  constructor
  · linear_combination c1 + c2 + c3 - hp - hq
  · linear_combination X ^ 2 * c1 + Y ^ 2 * c2 + z ^ 2 * c3 + 2 * X * Y * d1 + 2 * X * z * d2 + 2 * Y * z * d3 + h

/-- A rotation of the sphere, seen by the map (longitude, isometric latitude): both coordinates of the turned point,
`arg(C + i D)` and `artanh S`, satisfy the Cauchy-Riemann equations in the longitude and in the latitude. `Z` and `R`
are the sine and the cosine of the latitude on that sphere, the rows of the rotation are `p`, `q`, `m = p × q`. -/
theorem x2_rotation {Z R : ℝ → ℝ} {lam phi α β p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (hZ : HasDerivAt Z (R phi ^ 2 * β) phi) (hR : HasDerivAt R (-(Z phi * R phi * β)) phi)
    (hu : Z phi ^ 2 + R phi ^ 2 = 1) (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3)
    (e3 : m3 = p1 * q2 - p2 * q1) (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1)
    (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (S C D : ℝ → ℝ → ℝ)
    (hS : ∀ l p, S l p = m1 * (R p * cos (l * α)) + m2 * (R p * sin (l * α)) + m3 * Z p)
    (hC : ∀ l p, C l p = p1 * (R p * cos (l * α)) + p2 * (R p * sin (l * α)) + p3 * Z p)
    (hD : ∀ l p, D l p = q1 * (R p * cos (l * α)) + q2 * (R p * sin (l * α)) + q3 * Z p)
    (off : 0 < C lam phi ∨ D lam phi ≠ 0) :
    ∃ G H : ℝ, S lam phi ^ 2 < 1 ∧ C lam phi ^ 2 + D lam phi ^ 2 = 1 - S lam phi ^ 2 ∧
      HasDerivAt (fun l => artanh (S l phi)) (α * G) lam ∧
      HasDerivAt (fun l => Complex.arg ⟨C l phi, D l phi⟩) (α * H) lam ∧
      HasDerivAt (fun p => artanh (S lam p)) (H * β) phi ∧
      HasDerivAt (fun p => Complex.arg ⟨C lam p, D lam p⟩) (-(G * β)) phi ∧
      G ^ 2 + H ^ 2 = R phi ^ 2 / (1 - S lam phi ^ 2) := by
  have hl : HasDerivAt (fun l : ℝ => l * α) α lam := by simpa using (hasDerivAt_id lam).mul_const α
  have dl : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun l => F l phi) (α * (b * (R phi * cos (lam * α)) - a * (R phi * sin (lam * α)))) lam := by
    intro F a b c hF
    simp only [hF]
    exact ((((hl.cos.const_mul (R phi)).const_mul a).add ((hl.sin.const_mul (R phi)).const_mul b)).add_const _).congr_deriv
      (by ring)
  have dp : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun p => F lam p)
        ((c * R phi ^ 2 - Z phi * (a * (R phi * cos (lam * α)) + b * (R phi * sin (lam * α)))) * β) phi := by
    intro F a b c hF
    simp only [hF]
    exact ((((hR.mul_const (cos (lam * α))).const_mul a).add ((hR.mul_const (sin (lam * α))).const_mul b)).add
      (hZ.const_mul c)).congr_deriv (by ring)
  have S1 := dl S _ _ _ hS
  have C1 := dl C _ _ _ hC
  have D1 := dl D _ _ _ hD
  have S2 := dp S _ _ _ hS
  have C2 := dp C _ _ _ hC
  have D2 := dp D _ _ _ hD
  have hr : (R phi * cos (lam * α)) ^ 2 + (R phi * sin (lam * α)) ^ 2 = R phi ^ 2 := by
    linear_combination R phi ^ 2 * sin_sq_add_cos_sq (lam * α)
  have vS := hS lam phi
  have vC := hC lam phi
  have vD := hD lam phi
  generalize R phi * cos (lam * α) = X at S1 C1 D1 S2 C2 D2 hr vS vC vD
  generalize R phi * sin (lam * α) = Y at S1 C1 D1 S2 C2 D2 hr vS vC vD
  have hxyz : X ^ 2 + Y ^ 2 + Z phi ^ 2 = 1 := by linarith
  obtain ⟨hm, hlen⟩ := x2_rows e1 e2 e3 hp hq hpq hxyz
  rw [← vS, ← vC, ← vD] at hlen
  have hpos : 0 < C lam phi ^ 2 + D lam phi ^ 2 := by
    rcases off with h | h <;> positivity
  have hS1 : |S lam phi| < 1 := abs_lt_of_sq_lt_sq (by linarith) one_pos.le
  have hne : 1 - S lam phi ^ 2 ≠ 0 := by rw [← hlen]; exact hpos.ne'
  refine ⟨(m2 * X - m1 * Y) / (1 - S lam phi ^ 2), (m3 - Z phi * S lam phi) / (1 - S lam phi ^ 2), by linarith, hlen,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_artanh hS1).comp lam S1).congr_deriv ?_
    ring
  · refine (x2_arg C1 D1 off).congr_deriv ?_
    rw [hlen, mul_div_assoc']
    congr 1
    rw [vC, vD, vS, e1, e2, e3]
    linear_combination (α * (p1 * q2 - p2 * q1)) * hxyz
  · refine ((hasDerivAt_artanh hS1).comp phi S2).congr_deriv ?_
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    congr 1
    rw [vS, ← hr]
    linear_combination (β * m3) * hxyz
  · refine (x2_arg C2 D2 off).congr_deriv ?_
    rw [hlen, div_mul_eq_mul_div, ← neg_div]
    congr 1
    rw [vC, vD, ← hr, e1, e2]
    linear_combination (-β * ((p3 * q1 - p1 * q3) * X - (p2 * q3 - p3 * q2) * Y)) * hxyz
  · have key : (m2 * X - m1 * Y) ^ 2 + (m3 - Z phi * S lam phi) ^ 2 = R phi ^ 2 * (1 - S lam phi ^ 2) := by
      rw [← hr, vS]
      linear_combination (X ^ 2 + Y ^ 2) * hm + ((m1 * X + m2 * Y + m3 * Z phi) ^ 2 - m3 ^ 2) * hxyz
    rw [div_pow, div_pow, ← add_div, key]
    field_simp

/-- The unit lengths of the ellipsoid on a parallel and on a meridian, over the semi-major axis. -/
noncomputable def par (e phi : ℝ) : ℝ := cos phi / √(1 - e ^ 2 * sin phi ^ 2)
noncomputable def mer (e phi : ℝ) : ℝ := (1 - e ^ 2) / √(1 - e ^ 2 * sin phi ^ 2) ^ 3

theorem x2_par_mer {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) :
    0 < par e phi ∧ 0 < mer e phi ∧ (1 - e ^ 2) / (cos phi * (1 - e ^ 2 * sin phi ^ 2)) = mer e phi / par e phi := by
  obtain ⟨p, q⟩ := denom_pos h0 h1 phi
  have hc := cos_pos' h
  have hw := sqrt_pos.mpr (p.trans_le q)
  have h2 := sq_sqrt (p.trans_le q).le
  unfold par mer
  refine ⟨by positivity, by positivity, ?_⟩
  generalize √(1 - e ^ 2 * sin phi ^ 2) = w at hw h2 ⊢
  rw [← h2]
  field_simp

/-! ## The series and the transverse coordinates -/

/-- `clenshaw` sums `f₀ sin 2ζ + f₁ sin 4ζ + f₂ sin 6ζ + …`, whatever the number of coefficients. -/
theorem x2_clenshaw_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    clenshaw (sin ζ) (cos ζ) f = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold clenshaw
  simp only [Id.run]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hx : 2 * (cos ζ - sin ζ) * (cos ζ + sin ζ) = 2 * cos (2 * ζ) := by
    rw [cos_two_mul]; linear_combination -2 * sin_sq_add_cos_sq ζ
  rw [hx]
  refine forIn_rule_id _ (fun n (b : ℝ × ℝ × ℤ) => 0 ≤ b.2.2 ∧ b.2.2 ≤ n ∧
      ∑ j ∈ Finset.Ico b.2.2.toNat f.size, f.getD j default * sin (2 * (j + 1) * ζ) =
        b.1 * sin (2 * (b.2.2 + 1) * ζ) - b.2.1 * sin (2 * b.2.2 * ζ) ∧ b.2.2.toNat ≤ f.size)
    (fun (b : ℝ × ℝ × ℤ) => 2 * sin ζ * cos ζ * b.1 = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ))
    ?_ ?_ ?_ _ _ ?_
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · cases h
    rename_i hk
    cases h
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [e1] at h3 h4
    refine ⟨by simp only; omega, by simp only; push_cast at h2; omega, ?_, by simp only; omega⟩
    simp only [e2, Rs.idx]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
    push_cast
    have t1 : sin (2 * ((m : ℝ) + 1 + 1) * ζ) = 2 * cos (2 * ζ) * sin (2 * ((m : ℝ) + 1) * ζ) - sin (2 * m * ζ) := by
      rw [show 2 * ((m : ℝ) + 1 + 1) * ζ = 2 * (m + 1) * ζ + 2 * ζ by ring,
        show 2 * (m : ℝ) * ζ = 2 * (m + 1) * ζ - 2 * ζ by ring, sin_add, sin_sub]
      ring
    rw [t1, show (m : ℝ) + 1 - 1 = m by ring]
    ring
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · rename_i hk
      cases h
      obtain rfl : k = 0 := by omega
      simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
      rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
    · cases h
  · rintro ⟨u0, u1, k⟩ ⟨h1, h2, h3, h4⟩
    try simp only at h1 h2 h3 h4
    obtain rfl : k = 0 := by push_cast at h2; omega
    simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
    rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
  · refine ⟨by simp, ?_, by simp, by simp⟩
    show (f.size : ℤ) ≤ _
    simp only [List.length_range', Rs.loopFuel] at *
    omega

/-- A latitude of `auxlat_convert`: `ζ + Σ fⱼ sin 2(j+1)ζ`. -/
theorem x2_auxlat_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert ζ f = ζ + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold auxlat_convert auxlat_convert_sincos
  num_goal
  rw [x2_clenshaw_eq ζ f hf]

/-- The arguments the forward gives to the complex Clenshaw sum are `sin`, `cos` of `2 cn'` and `sinh`, `cosh` of
`2 ce`, exactly. -/
theorem x2_double_angles {cn lam : ℝ} (cn' ce : ℝ) (hn : cn' = Complex.arg ⟨cos cn * cos lam, sin cn⟩) (inv t : ℝ)
    (hi : inv = 1 / √(sin cn ^ 2 + (cos cn * cos lam) ^ 2)) (ht : t = sin lam * cos cn * inv) (he : ce = arsinh t)
    (h0 : 0 < √(sin cn ^ 2 + (cos cn * cos lam) ^ 2)) :
    sin cn * (cos cn * cos lam * (2 * inv * inv)) = sin (2 * cn') ∧
      cos cn * cos lam * (cos cn * cos lam * (2 * inv * inv)) - 1 = cos (2 * cn') ∧
      t * (2 * inv) = Real.sinh (2 * ce) ∧ 2 * inv * inv - 1 = Real.cosh (2 * ce) := by
  set R := √(sin cn ^ 2 + (cos cn * cos lam) ^ 2) with hR
  have hR2 : R ^ 2 = sin cn ^ 2 + (cos cn * cos lam) ^ 2 := by rw [hR, sq_sqrt (by positivity)]
  have hz : (⟨cos cn * cos lam, sin cn⟩ : ℂ) ≠ 0 := by
    intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rw [a, b] at hR2
    have : R ^ 2 ≠ 0 := by positivity
    simp at hR2
    exact h0.ne' hR2
  have hnorm : ‖(⟨cos cn * cos lam, sin cn⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have hs : sin cn' = sin cn * inv := by rw [hn, Complex.sin_arg, hnorm, hi]; ring
  have hc' : cos cn' = cos cn * cos lam * inv := by rw [hn, Complex.cos_arg hz, hnorm, hi]; ring
  have hsh : Real.sinh ce = t := by rw [he, Real.sinh_arsinh]
  have hinv : inv ^ 2 * R ^ 2 = 1 := by rw [hi]; field_simp
  have hch : Real.cosh ce = inv := by
    have h1 : Real.cosh ce ^ 2 = inv ^ 2 := by
      rw [Real.cosh_sq, hsh, ht]
      have : (sin lam * cos cn) ^ 2 + R ^ 2 = 1 := by
        rw [hR2]; linear_combination cos cn ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq cn
      linear_combination inv ^ 2 * this - hinv
    have h2 : 0 < inv := by rw [hi]; positivity
    exact (pow_left_inj₀ (Real.cosh_pos _).le h2.le two_ne_zero).mp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sin_two_mul, hs, hc']; ring
  · rw [cos_two_mul, hc']; ring
  · rw [Real.sinh_two_mul, hsh, hch]; ring
  · rw [Real.cosh_two_mul, hsh, hch, ht]
    have : (sin lam * cos cn) ^ 2 + R ^ 2 = 1 := by
      rw [hR2]; linear_combination cos cn ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq cn
    linear_combination -inv ^ 2 * this + hinv

theorem x2_order_range : (Rs.rangeI 0 5).reverse.toList = [4, 3, 2, 1, 0] := by
  simp [Rs.rangeI, List.range_succ]

/-- The five rounds of the loop, written out. -/
theorem x2_clenshaw_complex_rounds (a : Array ℝ) (s c sh ch r i x5 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ)
    (hr : r = 2 * c * ch) (hi : i = -2 * s * sh) (e5 : x5 = Rs.idx a 5) (e4 : x4 = r * x5 + Rs.idx a 4)
    (f4 : y4 = i * x5) (e3 : x3 = -x5 + r * x4 - i * y4 + Rs.idx a 3) (f3 : y3 = i * x4 + r * y4)
    (e2 : x2 = -x4 + r * x3 - i * y3 + Rs.idx a 2) (f2 : y2 = -y4 + i * x3 + r * y3)
    (e1 : x1 = -x3 + r * x2 - i * y2 + Rs.idx a 1) (f1 : y1 = -y3 + i * x2 + r * y2)
    (e0 : x0 = -x2 + r * x1 - i * y1 + Rs.idx a 0) (f0 : y0 = -y2 + i * x1 + r * y1) :
    clenshaw_complex a s c sh ch = (s * ch * x0 - c * sh * y0, s * ch * y0 + c * sh * x0) := by
  have ho : Gen.tmerc.ORDER (α := ℝ) - 1 = 5 := rfl
  unfold clenshaw_complex
  simp only [Id.run, ← Array.forIn_toList, ho, x2_order_range, List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  num_goal
  rw [← hr, ← hi]
  simp only [neg_zero, zero_add, mul_zero, sub_zero, add_zero, ← e5, ← e4, ← f4, ← e3, ← f3, ← e2, ← f2, ← e1, ← f1,
    ← e0, ← f0]

/-- The complex Clenshaw sum is the Krüger series `Σ aₖ sin 2(k+1)(ξ + iη)`, real and imaginary parts: a holomorphic
function of `ξ + iη`, so the map it makes of the spherical transverse coordinates is conformal. -/
theorem x2_clenshaw_complex_eq (a : Array ℝ) (ξ η : ℝ) :
    ((clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).1 : ℂ) +
        (clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).2 * Complex.I =
      ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (ξ + η * Complex.I)) := by
  set w : ℂ := 2 * (ξ + η * Complex.I) with hw
  have hsin : Complex.sin w = (sin (2 * ξ) * Real.cosh (2 * η) : ℝ) + (cos (2 * ξ) * Real.sinh (2 * η) : ℝ) * Complex.I := by
    rw [hw, mul_add, Complex.sin_add, show (2 : ℂ) * (η * Complex.I) = (2 * η) * Complex.I by ring, Complex.sin_mul_I,
      Complex.cos_mul_I]
    push_cast; ring
  have hcos : 2 * Complex.cos w =
      (2 * cos (2 * ξ) * Real.cosh (2 * η) : ℝ) + (-2 * sin (2 * ξ) * Real.sinh (2 * η) : ℝ) * Complex.I := by
    rw [hw, mul_add, Complex.cos_add, show (2 : ℂ) * (η * Complex.I) = (2 * η) * Complex.I by ring, Complex.sin_mul_I,
      Complex.cos_mul_I]
    push_cast; ring_nf
  have rec' : ∀ k : ℕ, Complex.sin ((k + 2) * w) = 2 * Complex.cos w * Complex.sin ((k + 1) * w) - Complex.sin (k * w) := by
    intro k
    rw [show ((k : ℂ) + 2) * w = (k + 1) * w + w by ring, show (k : ℂ) * w = (k + 1) * w - w by ring, Complex.sin_add,
      Complex.sin_sub]
    ring
  set r := 2 * cos (2 * ξ) * Real.cosh (2 * η) with hr
  set i := -2 * sin (2 * ξ) * Real.sinh (2 * η) with hi
  have step : ∀ u v u' v' b : ℝ, ((-u + r * u' - i * v' + b : ℝ) : ℂ) + ((-v + i * u' + r * v' : ℝ) : ℂ) * Complex.I =
      -((u : ℂ) + v * Complex.I) + 2 * Complex.cos w * ((u' : ℂ) + v' * Complex.I) + b := by
    intro u v u' v' b
    rw [hcos]
    apply Complex.ext <;> simp <;> ring
  obtain ⟨x5, e5⟩ : ∃ x, x = Rs.idx a 5 := ⟨_, rfl⟩
  obtain ⟨x4, e4⟩ : ∃ x, x = r * x5 + Rs.idx a 4 := ⟨_, rfl⟩
  obtain ⟨y4, f4⟩ : ∃ x, x = i * x5 := ⟨_, rfl⟩
  obtain ⟨x3, e3⟩ : ∃ x, x = -x5 + r * x4 - i * y4 + Rs.idx a 3 := ⟨_, rfl⟩
  obtain ⟨y3, f3⟩ : ∃ x, x = i * x4 + r * y4 := ⟨_, rfl⟩
  obtain ⟨x2, e2⟩ : ∃ x, x = -x4 + r * x3 - i * y3 + Rs.idx a 2 := ⟨_, rfl⟩
  obtain ⟨y2, f2⟩ : ∃ x, x = -y4 + i * x3 + r * y3 := ⟨_, rfl⟩
  obtain ⟨x1, e1⟩ : ∃ x, x = -x3 + r * x2 - i * y2 + Rs.idx a 1 := ⟨_, rfl⟩
  obtain ⟨y1, f1⟩ : ∃ x, x = -y3 + i * x2 + r * y2 := ⟨_, rfl⟩
  obtain ⟨x0, e0⟩ : ∃ x, x = -x2 + r * x1 - i * y1 + Rs.idx a 0 := ⟨_, rfl⟩
  obtain ⟨y0, f0⟩ : ∃ x, x = -y2 + i * x1 + r * y1 := ⟨_, rfl⟩
  rw [x2_clenshaw_complex_rounds a _ _ _ _ r i x5 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 hr hi e5 e4 f4 e3 f3 e2 f2 e1 f1 e0 f0]
  have h4 := step 0 0 x5 0 (Rs.idx a 4)
  have h3 := step x5 0 x4 y4 (Rs.idx a 3)
  have h2 := step x4 y4 x3 y3 (Rs.idx a 2)
  have h1 := step x3 y3 x2 y2 (Rs.idx a 1)
  have h0 := step x2 y2 x1 y1 (Rs.idx a 0)
  rw [show -(0 : ℝ) + r * x5 - i * 0 + Rs.idx a 4 = x4 by rw [e4]; ring, show -(0 : ℝ) + i * x5 + r * 0 = y4 by rw [f4]; ring] at h4
  rw [← e3, show -(0 : ℝ) + i * x4 + r * y4 = y3 by rw [f3]; ring] at h3
  rw [← e2, ← f2] at h2
  rw [← e1, ← f1] at h1
  rw [← e0, ← f0] at h0
  have hl : ((sin (2 * ξ) * Real.cosh (2 * η) * x0 - cos (2 * ξ) * Real.sinh (2 * η) * y0 : ℝ) : ℂ) +
      ((sin (2 * ξ) * Real.cosh (2 * η) * y0 + cos (2 * ξ) * Real.sinh (2 * η) * x0 : ℝ) : ℂ) * Complex.I =
      Complex.sin w * ((x0 : ℂ) + y0 * Complex.I) := by
    rw [hsin]
    generalize sin (2 * ξ) * Real.cosh (2 * η) = A
    generalize cos (2 * ξ) * Real.sinh (2 * η) = B
    apply Complex.ext <;> simp <;> ring
  have s2 := rec' 0
  have s3 := rec' 1
  have s4 := rec' 2
  have s5 := rec' 3
  have s6 := rec' 4
  have harg : ∀ k : ℂ, 2 * (k + 1) * (ξ + η * Complex.I) = (k + 1) * w := by intro k; rw [hw]; ring
  simp only [harg]
  rw [hl, h0, h1, h2, h3, h4, e5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast at s2 s3 s4 s5 s6 ⊢
  norm_num at s2 s3 s4 s5 s6 ⊢
  rw [s6, s5, s4, s3, s2]
  ring

/-- What the forward computes: the Krüger series at the transverse coordinates `cn'`, `arsinh t` of the point of
conformal latitude `β`. -/
theorem x2_forward_eq (self : Tmerc ℝ) (lam phi : ℝ) (β cn' t : ℝ)
    (hβ : β = Gen.projmath.auxlat_convert phi self.cbg) (hn : cn' = Complex.arg ⟨cos β * cos lam, sin β⟩)
    (ht : t = sin lam * cos β * (1 / √(sin β ^ 2 + (cos β * cos lam) ^ 2)))
    (h0 : 0 < √(sin β ^ 2 + (cos β * cos lam) ^ 2)) (d : ℝ × ℝ)
    (hd : d = clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh t))
      (Real.cosh (2 * arsinh t))) :
    Tmerc.fwd_unit self lam phi = if |Gen.fmath.asinh t + d.2| ≤ CE_LIMIT then
      .ok (self.qn * (Gen.fmath.asinh t + d.2), self.qn * (cn' + d.1) + self.zb)
    else .error .OutsideDomain := by
  obtain ⟨e1, e2, e3, e4⟩ := x2_double_angles cn' (arsinh t) hn _ t rfl ht rfl h0
  unfold Tmerc.fwd_unit
  num_goal
  simp only [fmath_hypot]
  rw [← hβ, ← hn, ← ht, e1, e2, e3, e4, ← hd]

private noncomputable def x2_asinhPoly (x : ℝ) : ℝ :=
  x + (-0.16666666666666666 : ℝ) * x ^ 3 + (0.075 : ℝ) * x ^ 5 + (-0.044642857142857144 : ℝ) * x ^ 7 + (0.030381944444444444 : ℝ) * x ^ 9 + (-0.022372159090909092 : ℝ) * x ^ 11 + (0.017352764423076924 : ℝ) * x ^ 13 + (-0.01396484375 : ℝ) * x ^ 15 + (0.011551800896139705 : ℝ) * x ^ 17 + (-0.009761609529194078 : ℝ) * x ^ 19

private noncomputable def x2_asinhSlope (x : ℝ) : ℝ :=
  1 + (-0.16666666666666666 : ℝ) * (3 * x ^ 2) + (0.075 : ℝ) * (5 * x ^ 4) + (-0.044642857142857144 : ℝ) * (7 * x ^ 6) + (0.030381944444444444 : ℝ) * (9 * x ^ 8) + (-0.022372159090909092 : ℝ) * (11 * x ^ 10) + (0.017352764423076924 : ℝ) * (13 * x ^ 12) + (-0.01396484375 : ℝ) * (15 * x ^ 14) + (0.011551800896139705 : ℝ) * (17 * x ^ 16) + (-0.009761609529194078 : ℝ) * (19 * x ^ 18)

private theorem x2_poly_abs (l : List (ℝ × ℕ)) (z : ℝ) (h0 : 0 ≤ z) (hz : z ≤ 1 / 100) :
    |(l.map fun t => t.1 * z ^ t.2).sum| ≤ (l.map fun t => |t.1| * (1 / 100) ^ t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    gcongr

private noncomputable def x2_slopeRest : List (ℝ × ℕ) :=
  [((1 / 25000000000000000 : ℝ), 1),
    ((50000000000000001 / 2500000000000000000000000000000000 : ℝ), 2),
    ((-52499999999999999 / 2500000000000000000000000000000000 : ℝ), 3),
    ((-42187500000000001 / 3125000000000000000000000000000000 : ℝ), 4),
    ((-172265625000000003 / 6250000000000000000000000000000000 : ℝ), 5),
    ((204589843749999991 / 15625000000000000000000000000000000 : ℝ), 6),
    ((111755371093750001 / 7812500000000000000000000000000000 : ℝ), 7),
    ((-2123779296874999953 / 62500000000000000000000000000000000 : ℝ), 8),
    ((2877899169921874939 / 125000000000000000000000000000000000 : ℝ), 9),
    ((-44049263000488278687637329101562491 / 125000000000000000000000000000000000 : ℝ), 10),
    ((2002239227294921717939758300781259 / 12500000000000000000000000000000000 : ℝ), 11),
    ((-13765394687652587581481933593750009 / 125000000000000000000000000000000000 : ℝ), 12),
    ((2647191286087036175144195556640631 / 31250000000000000000000000000000000 : ℝ), 13),
    ((-1075421459972858389778137207031259 / 15625000000000000000000000000000000 : ℝ), 14),
    ((1445366442203521815802001953124991 / 25000000000000000000000000000000000 : ℝ), 15),
    ((-49684471450746062896179199218749343 / 1000000000000000000000000000000000000 : ℝ), 16),
    ((8684344589710235435980224609374937 / 200000000000000000000000000000000000 : ℝ), 17),
    ((-2402894824626855179891586303710951 / 62500000000000000000000000000000000 : ℝ), 18),
    ((8599834109190849780731201171875081 / 250000000000000000000000000000000000 : ℝ), 19)]

set_option maxHeartbeats 1000000 in
private theorem x2_asinhSlope_close (x : ℝ) (hx : |x| ≤ 1 / 10) : |x2_asinhSlope x - (√(1 + x ^ 2))⁻¹| ≤ 1 / 1000000000000000000 := by
  have hz : x ^ 2 ≤ 1 / 100 := by
    have := abs_le.mp hx; nlinarith
  have e : x2_asinhSlope x ^ 2 * (1 + x ^ 2) - 1 = (x2_slopeRest.map fun t => t.1 * (x ^ 2) ^ t.2).sum := by
    unfold x2_slopeRest x2_asinhSlope
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num only
    ring
  have b := x2_poly_abs x2_slopeRest (x ^ 2) (sq_nonneg x) hz
  rw [← e] at b
  have s : (x2_slopeRest.map fun t => |t.1| * (1 / 100) ^ t.2).sum ≤ 1 / 1000000000000000000 := by
    unfold x2_slopeRest
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [abs_of_pos, abs_of_neg]
  have pos : 0 ≤ x2_asinhSlope x := by
    have h : ∀ k : ℕ, x ^ (2 * k) ≤ (1 / 100) ^ k := fun k => by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) hz k
    have n : ∀ k : ℕ, 0 ≤ x ^ (2 * k) := fun k => by rw [pow_mul]; positivity
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    have n2 := n 2
    have n4 := n 4
    have n6 := n 6
    have n8 := n 8
    unfold x2_asinhSlope
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 n2 n4 n6 n8 ⊢
    linarith
  have r1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have r2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have f : x2_asinhSlope x - (√(1 + x ^ 2))⁻¹ =
      (x2_asinhSlope x ^ 2 * (1 + x ^ 2) - 1) / ((x2_asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2)) := by
    have : x2_asinhSlope x * √(1 + x ^ 2) + 1 ≠ 0 := by positivity
    have : √(1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    linear_combination (x2_asinhSlope x ^ 2) * r2
  have d : 1 ≤ (x2_asinhSlope x * √(1 + x ^ 2) + 1) * √(1 + x ^ 2) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (mul_nonneg pos (by positivity))) r1
  rw [f, abs_div, abs_of_pos (lt_of_lt_of_le one_pos d)]
  exact (div_le_self (abs_nonneg _) d).trans (b.trans s)

/-- `fmath::asinh` against `asinh`, series branch and library branch. -/
theorem x2_asinh_close (t : ℝ) (ht : |t| ≤ 1 / 10) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 := by
  have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
  unfold Gen.fmath.asinh
  rw [hlim]
  num_goal
  split
  swap
  · simp
  have e : ∀ x : ℝ, (x * (x * x)) * Gen.fmath.estrin9 (x * x) (Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9) + x =
      x2_asinhPoly x := by
    intro x
    have s : Rs.slice (Gen.fmath.ASINH_SERIES (α := ℝ)) 0 9 = #[(-0.16666666666666666 : ℝ), (0.075 : ℝ), (-0.044642857142857144 : ℝ), (0.030381944444444444 : ℝ), (-0.022372159090909092 : ℝ), (0.017352764423076924 : ℝ), (-0.01396484375 : ℝ), (0.011551800896139705 : ℝ), (-0.009761609529194078 : ℝ)] := by
      unfold Gen.fmath.ASINH_SERIES
      rfl
    rw [s]
    unfold Gen.fmath.estrin9 x2_asinhPoly
    simp [Rs.idx]
    norm_num
    ring
  rw [e]
  have d : ∀ x : ℝ, HasDerivAt (fun x => x2_asinhPoly x - arsinh x) (x2_asinhSlope x - (√(1 + x ^ 2))⁻¹) x := by
    intro x
    refine HasDerivAt.sub ?_ (Real.hasDerivAt_arsinh x)
    unfold x2_asinhPoly x2_asinhSlope
    repeat' apply HasDerivAt.add
    · exact hasDerivAt_id x
    all_goals
      refine HasDerivAt.const_mul _ ?_
      exact_mod_cast hasDerivAt_pow _ x
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => x2_asinhPoly x - arsinh x)
    (f' := fun x => x2_asinhSlope x - (√(1 + x ^ 2))⁻¹) (s := Set.Icc (-(1 / 10) : ℝ) (1 / 10))
    (C := 1 / 1000000000000000000) (x := 0) (y := t) (fun x _ => (d x).hasDerivWithinAt)
    (fun x hx => x2_asinhSlope_close x (abs_le.mpr hx)) (convex_Icc _ _) (by constructor <;> norm_num) (abs_le.mp ht)
  have z : x2_asinhPoly 0 - arsinh 0 = 0 := by unfold x2_asinhPoly; simp
  simp only [z, sub_zero, Real.norm_eq_abs] at m
  refine m.trans ?_
  linarith


/-! ## The Krueger map -/

/-- The six terms of the Krueger series, a complex function. -/
noncomputable def series (a : Array ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * w)

noncomputable def series' (a : Array ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * (Complex.cos (2 * (k + 1) * w) * (2 * (k + 1)))

theorem x2_series_deriv (a : Array ℝ) (w : ℂ) : HasDerivAt (series a) (series' a w) w := by
  unfold series series'
  refine HasDerivAt.fun_sum fun k _ => ?_
  have : HasDerivAt (fun w : ℂ => 2 * ((k : ℂ) + 1) * w) (2 * (k + 1)) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * ((k : ℂ) + 1))
  exact this.csin.const_mul _

/-- The spherical transverse coordinates of the point of conformal latitude `β`, north then east. -/
noncomputable def gauss (l β : ℝ) : ℂ := ⟨Complex.arg ⟨cos β * cos l, sin β⟩, artanh (cos β * sin l)⟩

/-- The map the exact `tmerc` stands for, in semi-major axes: Krueger's series on the spherical transverse Mercator of
the conformal latitude. -/
noncomputable def kx (o : Tmerc ℝ) (l p : ℝ) : ℝ :=
  o.qn * (gauss l (auxlat_convert p o.cbg) + series o.gtu (gauss l (auxlat_convert p o.cbg))).im
noncomputable def ky (o : Tmerc ℝ) (l p : ℝ) : ℝ :=
  o.qn * (gauss l (auxlat_convert p o.cbg) + series o.gtu (gauss l (auxlat_convert p o.cbg))).re + o.zb

/-- Slope of the conformal latitude of the program. -/
noncomputable def slope (f : Array ℝ) (p : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range f.size, f.getD j default * (cos (2 * (j + 1) * p) * (2 * (j + 1)))

theorem x2_slope {f : Array ℝ} (hf : f.size ≤ Rs.loopFuel) (p : ℝ) :
    HasDerivAt (fun p => auxlat_convert p f) (slope f p) p := by
  rw [show (fun p => auxlat_convert p f) = fun p => p + ∑ j ∈ Finset.range f.size, f.getD j default *
    sin (2 * (j + 1) * p) from funext fun p => x2_auxlat_eq p f hf]
  refine (hasDerivAt_id p).add (HasDerivAt.fun_sum fun j _ => ?_)
  have : HasDerivAt (fun w : ℝ => 2 * ((j : ℝ) + 1) * w) (2 * (j + 1)) p := by
    simpa using (hasDerivAt_id p).const_mul (2 * ((j : ℝ) + 1))
  exact this.sin.const_mul _

/-- **The exact transverse Mercator is conformal.** Any ellipsoid (`e`) and any tables: at a point whose conformal
latitude `β` is inside the poles with a positive slope, off the cut `cos lam <= 0` of the equator, off the two singular
points, and where the series does not fold (`1 + series' ≠ 0`), the images of the meridian and of the parallel are exactly
perpendicular, the orientation is kept, and the scale along the meridian is that along the parallel times
`1 + d = slope · par / (cos β · mer)`, a function of the latitude alone. -/
theorem x2_krueger_conformal (o : Tmerc ℝ) (hq : 0 < o.qn) (hf : o.cbg.size ≤ Rs.loopFuel) (e lam phi β : ℝ)
    (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) (hβ : β = auxlat_convert phi o.cbg) (hβ1 : |β| < π / 2)
    (hs : 0 < slope o.cbg phi) (off : 0 < cos lam ∨ β ≠ 0) (ne : 1 + series' o.gtu (gauss lam β) ≠ 0) :
    (cos β * sin lam) ^ 2 < 1 ∧
    ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (par e phi) (mer e phi) lam phi
      (o.qn * ‖1 + series' o.gtu (gauss lam β)‖ * (cos β / (par e phi * √(1 - (cos β * sin lam) ^ 2))))
      (slope o.cbg phi / cos β * par e phi / mer e phi - 1) := by
  obtain ⟨P, M, -⟩ := x2_par_mer h0 h1 h
  have hcβ := cos_pos' hβ1
  have hb := x2_slope hf phi
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun p => auxlat_convert p o.cbg := ⟨_, rfl⟩
  have zF : ∀ p, auxlat_convert p o.cbg = F p := fun p => by rw [hF]
  unfold kx ky
  simp only [zF] at hb hβ ⊢
  generalize slope o.cbg phi = s at hb hs ⊢
  subst hβ
  have z1 : HasDerivAt (fun p => sin (F p)) (cos (F phi) ^ 2 * (s / cos (F phi))) phi :=
    hb.sin.congr_deriv (by field_simp)
  have z2 : HasDerivAt (fun p => cos (F p)) (-(sin (F phi) * cos (F phi) * (s / cos (F phi)))) phi :=
    hb.cos.congr_deriv (by field_simp)
  have off' : 0 < cos (F phi) * cos (lam * 1) ∨ sin (F phi) ≠ 0 := by
    rw [mul_one]
    rcases off with h | h
    · left; positivity
    · right
      have := abs_lt.mp hβ1
      exact fun e => h ((sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp e)
  obtain ⟨G, H, s1, -, a1, a2, a3, a4, a5⟩ := x2_rotation (Z := fun p => sin (F p)) (R := fun p => cos (F p))
    (α := 1) (lam := lam) z1 z2 (sin_sq_add_cos_sq _)
    (p1 := 1) (p2 := 0) (p3 := 0) (q1 := 0) (q2 := 0) (q3 := 1) (m1 := 0) (m2 := -1) (m3 := 0)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (fun l p => -(cos (F p) * sin l))
    (fun l p => cos (F p) * cos (l * 1)) (fun l p => sin (F p))
    (fun l p => by ring_nf) (fun l p => by ring) (fun l p => by ring) off'
  have an : ∀ x : ℝ, artanh (-x) = -artanh x := by
    intro x
    unfold artanh
    rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring, sqrt_inv, log_inv]
  simp only [an, mul_one, one_mul] at a1 a2 a3 a4
  have s1' : (cos (F phi) * sin lam) ^ 2 < 1 := by rw [neg_sq] at s1; exact s1
  refine ⟨s1', ?_⟩
  have path : ∀ {ξ η : ℝ → ℝ} {t a b : ℝ}, HasDerivAt ξ a t → HasDerivAt η b t →
      HasDerivAt (fun x => ((⟨ξ x, η x⟩ : ℂ) + series o.gtu ⟨ξ x, η x⟩))
        ((1 + series' o.gtu ⟨ξ t, η t⟩) * ⟨a, b⟩) t := by
    intro ξ η t a b h1 h2
    have hw : HasDerivAt (fun x => (⟨ξ x, η x⟩ : ℂ)) ⟨a, b⟩ t := by
      have := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
      have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
      simp only [e]
      exact this
    have hc := (x2_series_deriv o.gtu ⟨ξ t, η t⟩).comp_of_eq t hw rfl
    exact (hw.add hc).congr_deriv (by ring)
  have re : ∀ {f : ℝ → ℂ} {t : ℝ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun x => (f x).re) c.re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have im : ∀ {f : ℝ → ℂ} {t : ℝ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun x => (f x).im) c.im t := fun h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have L := path a2 (a1.fun_neg.congr_of_eventuallyEq (Eventually.of_forall fun x => (neg_neg _).symm))
  have R := path a4 (a3.fun_neg.congr_of_eventuallyEq (Eventually.of_forall fun x => (neg_neg _).symm))
  change HasDerivAt (fun x => gauss x (F phi) + series o.gtu (gauss x (F phi)))
    ((1 + series' o.gtu (gauss lam (F phi))) * ⟨H, -G⟩) lam at L
  change HasDerivAt (fun x => gauss lam (F x) + series o.gtu (gauss lam (F x)))
    ((1 + series' o.gtu (gauss lam (F phi))) * ⟨-(G * (s / cos (F phi))), -(H * (s / cos (F phi)))⟩) phi at R
  have hn : 0 < ‖1 + series' o.gtu (gauss lam (F phi))‖ := norm_pos_iff.mpr ne
  have hn2 : ‖1 + series' o.gtu (gauss lam (F phi))‖ ^ 2 = (1 + series' o.gtu (gauss lam (F phi))).re ^ 2 +
      (1 + series' o.gtu (gauss lam (F phi))).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  generalize 1 + series' o.gtu (gauss lam (F phi)) = c at L R hn hn2 ne ⊢
  have hS : 0 < 1 - (cos (F phi) * sin lam) ^ 2 := by linarith
  refine x2_of_cr (X := fun l p => o.qn * (gauss l (F p) + series o.gtu (gauss l (F p))).im)
    (Y := fun l p => o.qn * (gauss l (F p) + series o.gtu (gauss l (F p))).re + o.zb)
    (Eventually.of_forall fun _ => rfl) ((im L).const_mul o.qn) (((re L).const_mul o.qn).add_const _)
    (q := s / cos (F phi)) (((im R).const_mul o.qn).congr_deriv ?_)
    ((((re R).const_mul o.qn).add_const _).congr_deriv ?_) P M ?_ ?_ (by positivity) ?_
  · simp only [Complex.mul_im, Complex.mul_re]; ring
  · simp only [Complex.mul_im, Complex.mul_re]; ring
  · have : 0 < s / cos (F phi) * par e phi / mer e phi := by positivity
    linarith
  · field_simp
    ring
  · have e1 : (o.qn * (c * ⟨H, -G⟩ : ℂ).im) ^ 2 + (o.qn * (c * ⟨H, -G⟩ : ℂ).re) ^ 2 =
        o.qn ^ 2 * (c.re ^ 2 + c.im ^ 2) * (G ^ 2 + H ^ 2) := by
      simp only [Complex.mul_im, Complex.mul_re]; ring
    rw [neg_sq] at a5
    rw [e1, ← hn2, a5]
    have w2 := sq_sqrt hS.le
    have hw := sqrt_pos.mpr hS
    generalize √(1 - (cos (F phi) * sin lam) ^ 2) = w at w2 hw ⊢
    rw [← w2]
    field_simp

/-- The program's `asinh` is within `1e-19` of the function, everywhere. -/
theorem x2_asinh (t : ℝ) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 := by
  by_cases h : |t| ≤ 1 / 10
  · exact x2_asinh_close t h
  · have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
    unfold Gen.fmath.asinh
    rw [hlim]
    num_goal
    rw [ite_eq_right (not_lt.mpr (not_le.mp h).le), sub_self, abs_zero]
    norm_num

/-- What the kernel answers: the Krueger map, to `1e-19` in the easting and exactly in the northing, and a refusal exactly
when the easting passes `CE_LIMIT`. -/
theorem x2_tmerc_unit (o : Tmerc ℝ) (hq : 0 < o.qn) (l p : ℝ) (h : (cos (auxlat_convert p o.cbg) * sin l) ^ 2 < 1) :
    ∃ x, |x - kx o l p| ≤ o.qn * (1 / 10000000000000000000) ∧ Tmerc.fwd_unit o l p =
      if |x| ≤ o.qn * CE_LIMIT then .ok (x, ky o l p) else .error .OutsideDomain := by
  obtain ⟨β, hβ⟩ : ∃ β, β = auxlat_convert p o.cbg := ⟨_, rfl⟩
  unfold kx ky
  rw [← hβ] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cos β * sin l := ⟨_, rfl⟩
  rw [← hY] at h
  have hR : sin β ^ 2 + (cos β * cos l) ^ 2 = 1 - Y ^ 2 := by
    rw [hY]; linear_combination sin_sq_add_cos_sq β + cos β ^ 2 * sin_sq_add_cos_sq l
  have hr : 0 < √(sin β ^ 2 + (cos β * cos l) ^ 2) := by rw [hR]; exact sqrt_pos.mpr (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = sin l * cos β * (1 / √(sin β ^ 2 + (cos β * cos l) ^ 2)) := ⟨_, rfl⟩
  have hY1 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith : Y ^ 2 < 1 ^ 2) one_pos.le)
  have hη : arsinh t = artanh Y := by
    rw [← arsinh_sinh (artanh Y), sinh_artanh hY1, ht, hR, hY]
    congr 1; ring
  obtain ⟨d, hd⟩ : ∃ d, d = clenshaw_complex o.gtu (sin (2 * Complex.arg ⟨cos β * cos l, sin β⟩))
    (cos (2 * Complex.arg ⟨cos β * cos l, sin β⟩)) (Real.sinh (2 * arsinh t)) (Real.cosh (2 * arsinh t)) := ⟨_, rfl⟩
  have key := x2_clenshaw_complex_eq o.gtu (Complex.arg ⟨cos β * cos l, sin β⟩) (arsinh t)
  rw [← hd, hη] at key
  have g : ((Complex.arg ⟨cos β * cos l, sin β⟩ : ℝ) : ℂ) + (artanh Y : ℝ) * Complex.I = gauss l β := by
    unfold gauss
    rw [← hY, ← Complex.mk_eq_add_mul_I]
  rw [g] at key
  change _ = series o.gtu (gauss l β) at key
  have g1 : (gauss l β).re = Complex.arg ⟨cos β * cos l, sin β⟩ := rfl
  have g2 : (gauss l β).im = artanh Y := by rw [hY]; rfl
  have f := x2_forward_eq o l p β _ t hβ rfl ht hr d hd
  have close := x2_asinh t
  refine ⟨o.qn * (Gen.fmath.asinh t + d.2), ?_, ?_⟩
  · rw [← key]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, g2]
    rw [← mul_sub, abs_mul, abs_of_pos hq, ← hη]
    have : Gen.fmath.asinh t + d.2 - (arsinh t + d.2) = Gen.fmath.asinh t - arsinh t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left close hq.le
  · rw [f, ← key]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, g1]
    rw [abs_mul, abs_of_pos hq]
    by_cases c : |Gen.fmath.asinh t + d.2| ≤ Gen.tmerc.CE_LIMIT
    · rw [ite_eq_left c, ite_eq_left (mul_le_mul_of_nonneg_left c hq.le)]
    · rw [ite_eq_right c, ite_eq_right (fun h => c (le_of_mul_le_mul_left h hq))]

/-- The size of the Krueger series and of its slope at a distance `artanh Y` from the central meridian, `Y ≤ 49/50`. -/
theorem x2_series_small (a : Array ℝ) (w : ℂ) (hw : exp (2 * |w.im|) ≤ 99) :
    ‖series a w‖ ≤ ∑ k ∈ Finset.range 6, |Rs.idx a k| * 99 ^ (k + 1) ∧
    ‖series' a w‖ ≤ ∑ k ∈ Finset.range 6, 2 * ((k : ℝ) + 1) * |Rs.idx a k| * 99 ^ (k + 1) := by
  have strip : ∀ z : ℂ, ‖Complex.sin z‖ ≤ exp |z.im| ∧ ‖Complex.cos z‖ ≤ exp |z.im| := by
    intro z
    have e : Complex.exp (z * Complex.I) = Complex.cos z + Complex.sin z * Complex.I := Complex.exp_mul_I z
    have e' : Complex.exp (-z * Complex.I) = Complex.cos z - Complex.sin z * Complex.I := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    have n1 : ‖Complex.exp (z * Complex.I)‖ ≤ exp |z.im| := by
      rw [Complex.norm_exp]; simp only [Complex.mul_I_re]; exact exp_le_exp.mpr (neg_le_abs _)
    have n2 : ‖Complex.exp (-z * Complex.I)‖ ≤ exp |z.im| := by
      rw [Complex.norm_exp]; simp only [Complex.mul_I_re, Complex.neg_im, neg_neg]; exact exp_le_exp.mpr (le_abs_self _)
    constructor
    · have : ‖Complex.sin z‖ = ‖(Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) / 2‖ := by
        rw [e, e', show (Complex.cos z + Complex.sin z * Complex.I - (Complex.cos z - Complex.sin z * Complex.I)) / 2 =
          Complex.sin z * Complex.I by ring, norm_mul, Complex.norm_I, mul_one]
      rw [this, norm_div, Complex.norm_two]
      linarith [norm_sub_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
    · have : ‖Complex.cos z‖ = ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖ := by
        rw [e, e']; congr 1; ring
      rw [this, norm_div, Complex.norm_two]
      linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
  have hE : ∀ k : ℕ, exp |(2 * ((k : ℂ) + 1) * w).im| ≤ 99 ^ (k + 1) := by
    intro k
    have e : (2 * ((k : ℂ) + 1) * w).im = 2 * ((k : ℝ) + 1) * w.im := by
      rw [show (2 * ((k : ℂ) + 1) * w) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) * w by push_cast; ring, Complex.im_ofReal_mul]
    have : |2 * ((k : ℝ) + 1) * w.im| = ((k + 1 : ℕ) : ℝ) * (2 * |w.im|) := by
      rw [abs_mul, abs_of_pos (by positivity)]; push_cast; ring
    rw [e, this, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hw _
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((strip _).1.trans (hE k)) (abs_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have n : ‖(2 * ((k : ℂ) + 1))‖ = 2 * ((k : ℝ) + 1) := by
      rw [show (2 * ((k : ℂ) + 1)) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, n]
    calc |Rs.idx a k| * (‖Complex.cos (2 * (↑k + 1) * w)‖ * (2 * ((k : ℝ) + 1)))
        ≤ |Rs.idx a k| * (99 ^ (k + 1) * (2 * ((k : ℝ) + 1))) := by
          gcongr; exact (strip _).2.trans (hE k)
      _ = _ := by ring

/-- **On the sphere** the kernel is the transverse Mercator of the textbooks: point scale `k0 / √(1 - cos² phi sin² lam)`. -/
theorem x2_tmerc_sphere (o : Tmerc ℝ) (hq : 0 < o.qn) (c0 : o.cbg = #[0, 0, 0, 0, 0, 0]) (g0 : o.gtu = #[0, 0, 0, 0, 0, 0])
    (lam phi : ℝ) (h : |phi| < π / 2) (off : 0 < cos lam ∨ phi ≠ 0) :
    ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (cos phi) 1 lam phi
      (o.qn / √(1 - (cos phi * sin lam) ^ 2)) 0 := by
  have hf : o.cbg.size ≤ Rs.loopFuel := by rw [c0]; simp [Rs.loopFuel]
  have b : ∀ p, auxlat_convert p o.cbg = p := by
    intro p; rw [x2_auxlat_eq p _ hf, c0]; simp [Finset.sum_range_succ, Array.getD]
  have s : slope o.cbg phi = 1 := by unfold slope; rw [c0]; simp [Finset.sum_range_succ, Array.getD]
  have z : ∀ w, series' o.gtu w = 0 := by
    intro w; unfold series'; rw [g0]; simp [Finset.sum_range_succ, Rs.idx]
  have hc := cos_pos' h
  have p1 : par 0 phi = cos phi := by unfold par; simp
  have m1 : mer 0 phi = 1 := by unfold mer; simp
  obtain ⟨-, key⟩ := x2_krueger_conformal o hq hf 0 lam phi phi le_rfl one_pos h (b phi).symm h (by rw [s]; exact one_pos)
    off (by rw [z]; simp)
  rw [p1, m1, s, z] at key
  convert key using 1
  · simp only [add_zero, norm_one, mul_one]
    field_simp
  · field_simp
    ring

/-! ## The Earth -/

/-- Within 78 degrees of the central meridian the distance to it is at most `artanh (49/50)`. -/
theorem x2_far {β l : ℝ} (hl : |l| ≤ 78 * (π / 180)) :
    (cos β * sin l) ^ 2 ≤ (49 / 50) ^ 2 ∧ exp (2 * |(gauss l β).im|) ≤ 99 := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hs : |sin l| ≤ 49 / 50 := by
    have m : |sin l| ≤ sin (78 * (π / 180)) := by
      have := abs_le.mp hl
      rw [abs_le]
      constructor
      · rw [← sin_neg]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have e : sin (78 * (π / 180)) = cos (π / 15) := by rw [← cos_pi_div_two_sub]; congr 1; ring
    have b := (abs_le.mp (Real.cos_bound (x := π / 15) (by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [e] at m
    rw [abs_of_pos (by positivity)] at b
    have q1 : (3.14 / 15 : ℝ) ^ 2 ≤ (π / 15) ^ 2 := by gcongr
    have q2 : (π / 15) ^ 4 ≤ (3.15 / 15 : ℝ) ^ 4 := by gcongr
    norm_num at q1 q2 b
    linarith
  have hY : |cos β * sin l| ≤ 49 / 50 := by
    rw [abs_mul]
    calc |cos β| * |sin l| ≤ 1 * (49 / 50) := by gcongr; exact abs_cos_le_one β
      _ = _ := one_mul _
  refine ⟨by rw [← sq_abs]; gcongr, ?_⟩
  show exp (2 * |artanh (cos β * sin l)|) ≤ 99
  generalize cos β * sin l = Y at hY
  have h1 := abs_le.mp hY
  have key : ∀ y : ℝ, |y| ≤ 49 / 50 → exp (2 * artanh y) ≤ 99 := by
    intro y hy
    have h1 := abs_le.mp hy
    rw [two_mul, exp_add, exp_artanh ⟨by linarith, by linarith⟩,
      mul_self_sqrt (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  rcases abs_cases (artanh Y) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact key Y hY
  · rw [h]
    have : -artanh Y = artanh (-Y) := by
      unfold artanh
      rw [show (1 + -Y) / (1 - -Y) = ((1 + Y) / (1 - Y))⁻¹ by rw [inv_div]; ring, sqrt_inv, log_inv]
    rw [this]; exact key _ (by rwa [abs_neg])

set_option maxHeartbeats 1000000 in
/-- The two tables of the forward on a flattening up to that of the Earth and beyond (`|n| ≤ 1/500`). -/
theorem x2_tables {n : ℝ} (hn : |n| ≤ 1 / 500) {f a : Array ℝ}
    (hf : f = (auxlat_coeffs n .Geographic .Conformal).getD default)
    (ha : a = (auxlat_coeffs n .Conformal .Rectifying).getD default) :
    f.size = 6 ∧ ∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default| ≤ 1 / 20 ∧
    ∑ k ∈ Finset.range 6, |Rs.idx a k| * 99 ^ (k + 1) ≤ 1 / 4 ∧
    ∑ k ∈ Finset.range 6, 2 * ((k : ℝ) + 1) * |Rs.idx a k| * 99 ^ (k + 1) ≤ 1 / 2 := by
  have hn' : |n| ≤ 1 / 100 := hn.trans (by norm_num)
  rw [x2_phi_to_chi, Option.getD_some] at hf
  rw [x2_chi_to_mu, Option.getD_some] at ha
  have f1 := x2_coef_bound [(-9450, 0, 0), (3150, 1, 0), (6300, 2, 0), (-8610, 3, 0), (3360, 4, 0), (4642, 5, 0)] 4725 (by norm_num) ((201 / 100)) (by decide +kernel) hn' (n ^ 1 * ((-(2)) + n * ((2 / 3) + n * ((4 / 3) + n * ((-(82 / 45)) + n * ((32 / 45) + n * (4642 / 4725))))))) 1 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := x2_coef_bound [(1575, 0, 0), (-1008, 1, 0), (-1365, 2, 0), (2712, 3, 0), (-1522, 4, 0)] 945 (by norm_num) ((42 / 25)) (by decide +kernel) hn' (n ^ 2 * ((5 / 3) + n * ((-(16 / 15)) + n * ((-(13 / 9)) + n * ((904 / 315) + n * (-(1522 / 945))))))) 2 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := x2_coef_bound [(-4914, 0, 0), (4590, 1, 0), (4536, 2, 0), (-12686, 3, 0)] 2835 (by norm_num) ((7 / 4)) (by decide +kernel) hn' (n ^ 3 * ((-(26 / 15)) + n * ((34 / 21) + n * ((8 / 5) + n * (-(12686 / 2835)))))) 3 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := x2_coef_bound [(55665, 0, 0), (-68040, 1, 0), (-49664, 2, 0)] 28350 (by norm_num) ((199 / 100)) (by decide +kernel) hn' (n ^ 4 * ((1237 / 630) + n * ((-(12 / 5)) + n * (-(24832 / 14175))))) 4 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := x2_coef_bound [(-72666, 0, 0), (109598, 1, 0)] 31185 (by norm_num) ((237 / 100)) (by decide +kernel) hn' (n ^ 5 * ((-(734 / 315)) + n * (109598 / 31185))) 5 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := x2_coef_bound [(444337, 0, 0)] 155925 (by norm_num) ((57 / 20)) (by decide +kernel) hn' (n ^ 6 * (444337 / 155925)) 6 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g1 := x2_coef_bound [(75600, 0, 0), (-100800, 1, 0), (47250, 2, 0), (34440, 3, 0), (-66675, 4, 0), (31564, 5, 0)] 151200 (by norm_num) ((51 / 100)) (by decide +kernel) hn' (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) 1 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g2 := x2_coef_bound [(524160, 0, 0), (-1161216, 1, 0), (748608, 2, 0), (863232, 3, 0), (-1983433, 4, 0)] 1935360 (by norm_num) ((7 / 25)) (by decide +kernel) hn' (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) 2 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g3 := x2_coef_bound [(184464, 0, 0), (-533952, 1, 0), (406647, 2, 0), (670412, 3, 0)] 725760 (by norm_num) ((27 / 100)) (by decide +kernel) hn' (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) 3 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g4 := x2_coef_bound [(2230245, 0, 0), (-7732800, 1, 0), (6601661, 2, 0)] 7257600 (by norm_num) ((8 / 25)) (by decide +kernel) hn' (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) 4 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g5 := x2_coef_bound [(3438171, 0, 0), (-13675556, 1, 0)] 7983360 (by norm_num) ((9 / 20)) (by decide +kernel) hn' (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) 5 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have g6 := x2_coef_bound [(212378941, 0, 0)] 319334400 (by norm_num) ((67 / 100)) (by decide +kernel) hn' (n ^ 6 * (212378941 / 319334400)) 6 (by
    simp only [x2_evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 500) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  have hx : ∀ x0 x1 x2 x3 x4 x5 : ℝ, Rs.idx #[x0, x1, x2, x3, x4, x5] ((0 : ℕ) : ℤ) = x0 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((1 : ℕ) : ℤ) = x1 ∧ Rs.idx #[x0, x1, x2, x3, x4, x5] ((2 : ℕ) : ℤ) = x2 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((3 : ℕ) : ℤ) = x3 ∧ Rs.idx #[x0, x1, x2, x3, x4, x5] ((4 : ℕ) : ℤ) = x4 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((5 : ℕ) : ℤ) = x5 := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hy : ∀ x0 x1 x2 x3 x4 x5 : ℝ, #[x0, x1, x2, x3, x4, x5].getD 0 default = x0 ∧
      #[x0, x1, x2, x3, x4, x5].getD 1 default = x1 ∧ #[x0, x1, x2, x3, x4, x5].getD 2 default = x2 ∧
      #[x0, x1, x2, x3, x4, x5].getD 3 default = x3 ∧ #[x0, x1, x2, x3, x4, x5].getD 4 default = x4 ∧
      #[x0, x1, x2, x3, x4, x5].getD 5 default = x5 := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sz : f.size = 6 := by rw [hf]; rfl
  rw [sz]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, (hy _ _ _ _ _ _).1, (hy _ _ _ _ _ _).2.1,
      (hy _ _ _ _ _ _).2.2.1, (hy _ _ _ _ _ _).2.2.2.1, (hy _ _ _ _ _ _).2.2.2.2.1, (hy _ _ _ _ _ _).2.2.2.2.2]
    push_cast
    linarith
  · rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, (hx _ _ _ _ _ _).1, (hx _ _ _ _ _ _).2.1,
      (hx _ _ _ _ _ _).2.2.1, (hx _ _ _ _ _ _).2.2.2.1, (hx _ _ _ _ _ _).2.2.2.2.1, (hx _ _ _ _ _ _).2.2.2.2.2]
    norm_num only
    linarith
  · rw [ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, (hx _ _ _ _ _ _).1, (hx _ _ _ _ _ _).2.1,
      (hx _ _ _ _ _ _).2.2.1, (hx _ _ _ _ _ _).2.2.2.1, (hx _ _ _ _ _ _).2.2.2.2.1, (hx _ _ _ _ _ _).2.2.2.2.2]
    push_cast
    norm_num only
    linarith

/-- A series of small slope keeps the poles and the order of the latitudes. -/
theorem x2_gentle {f : Array ℝ} (hf : f.size ≤ Rs.loopFuel)
    (h : ∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default| ≤ 1 / 20) {p : ℝ} (hp : |p| < π / 2) :
    |auxlat_convert p f| < π / 2 ∧ |slope f p - 1| ≤ 1 / 20 ∧ (auxlat_convert p f = 0 → p = 0) := by
  have sl : ∀ x, |slope f x - 1| ≤ 1 / 20 := by
    intro x
    unfold slope
    rw [add_sub_cancel_left]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans h
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((j : ℝ) + 1))]
    calc |f.getD j default| * (|cos (2 * ((j : ℝ) + 1) * x)| * (2 * ((j : ℝ) + 1)))
        ≤ |f.getD j default| * (1 * (2 * ((j : ℝ) + 1))) := by gcongr; exact abs_cos_le_one _
      _ = _ := by ring
  have mono : StrictMono fun p => auxlat_convert p f := by
    refine strictMono_of_deriv_pos fun x => ?_
    rw [(x2_slope hf x).deriv]
    linarith [(abs_le.mp (sl x)).1]
  have top : auxlat_convert (π / 2) f = π / 2 := by
    rw [x2_auxlat_eq _ f hf, add_eq_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show 2 * ((j : ℝ) + 1) * (π / 2) = ((j + 1 : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi, mul_zero]
  have bot : auxlat_convert (-(π / 2)) f = -(π / 2) := by
    rw [x2_auxlat_eq _ f hf, add_eq_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show 2 * ((j : ℝ) + 1) * (-(π / 2)) = -(((j + 1 : ℕ) : ℝ) * π) by push_cast; ring, sin_neg, sin_nat_mul_pi,
      neg_zero, mul_zero]
  have zero : auxlat_convert 0 f = 0 := by rw [x2_auxlat_eq _ f hf]; simp
  have h1 := abs_lt.mp hp
  have m1 := mono h1.1
  have m2 := mono h1.2
  simp only [top, bot] at m1 m2
  exact ⟨abs_lt.mpr ⟨m1, m2⟩, sl p, fun e => mono.injective (by simp only [e, zero])⟩

/-- The radius of the rectifying sphere, over the semi-major axis. -/
theorem x2_rectifying_radius_eq (n : ℝ) :
    rectifying_radius n = (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n) := by
  unfold rectifying_radius
  simp only
  rw [x2_polyval_3]
  num_goal
  have i0 : ∀ a b c d : ℝ, Rs.idx #[a, b, c, d] 0 = a ∧ Rs.idx #[a, b, c, d] 1 = b ∧ Rs.idx #[a, b, c, d] 2 = c ∧
      Rs.idx #[a, b, c, d] 3 = d := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  simp only [(i0 _ _ _ _).1, (i0 _ _ _ _).2.1, (i0 _ _ _ _).2.2.1, (i0 _ _ _ _).2.2.2]
  norm_num
  ring

/-- **`tmerc` and `utm` on an ellipsoid such as the Earth** (`|n| ≤ 1/500`), at any latitude under 90 degrees and up to 78
degrees from the central meridian: the kernel answers, its answer is within `1e-19 qn` (`qn`: the scale at the
origin times the radius of the rectifying sphere) of the map `(kx, ky)`, and that
map is conformal: perpendicular images of the meridian and of the parallel, orientation kept, both scales positive and
their ratio `1 + d` a function of the latitude alone. `e` is any eccentricity: it only enters by the lengths on the
ground. -/
theorem x2_tmerc_earth (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 e lam phi : ℝ) (o : Tmerc ℝ)
    (ho : o = Tmerc.from_radians ell lam0 phi0 k0 x0 y0) (hk : 0 < k0) (hq2 : |ell.n'| ≤ 1 / 500)
    (h0 : 0 ≤ e) (h1 : e < 1) (hl : |lam| ≤ 78 * (π / 180)) (hp : |phi| < π / 2) :
    (∃ x, |x - kx o lam phi| ≤ o.qn * (1 / 10000000000000000000) ∧
      Tmerc.fwd_unit o lam phi = .ok (x, ky o lam phi)) ∧
    ∃ k d, 0 < k ∧ 0 < 1 + d ∧ d = slope o.cbg phi / cos (auxlat_convert phi o.cbg) * par e phi / mer e phi - 1 ∧
      ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (par e phi) (mer e phi) lam phi k d := by
  obtain ⟨t1, t2, t3, t4⟩ := x2_tables hq2 (f := o.cbg) (a := o.gtu) (by rw [ho]; rfl) (by rw [ho]; rfl)
  have hf : o.cbg.size ≤ Rs.loopFuel := by rw [t1]; simp [Rs.loopFuel]
  have hq : 0 < o.qn := by
    have e : o.qn = k0 * rectifying_radius ell.n' := by rw [ho]; rfl
    have := (abs_le.mp hq2).1
    have : 0 < 1 + ell.n' := by linarith
    rw [e, x2_rectifying_radius_eq]
    positivity
  obtain ⟨b1, b2, b3⟩ := x2_gentle hf t2 hp
  obtain ⟨s1, s2⟩ := x2_far (β := auxlat_convert phi o.cbg) hl
  obtain ⟨m1, m2⟩ := x2_series_small o.gtu _ s2
  have hcl : 0 < cos lam := by
    have := abs_le.mp hl
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have sp : 0 < slope o.cbg phi := by linarith [(abs_le.mp b2).1]
  have ne : 1 + series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) ≠ 0 := by
    intro h
    have : series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at m2
    linarith
  obtain ⟨c1, c2⟩ := x2_krueger_conformal o hq hf e lam phi _ h0 h1 hp rfl b1 sp (Or.inl hcl) ne
  constructor
  · obtain ⟨x, x1, x2⟩ := x2_tmerc_unit o hq lam phi c1
    refine ⟨x, x1, ?_⟩
    rw [x2, ite_eq_left]
    have g : |(gauss lam (auxlat_convert phi o.cbg)).im| ≤ 23 / 10 := by
      have e1 := Real.exp_one_gt_d9
      have e2 := Real.sum_le_exp_of_nonneg (x := 3 / 5) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at e2
      have e3 : exp (2 * (23 / 10)) = exp 1 ^ 4 * exp (3 / 5) := by
        rw [← exp_nat_mul, ← exp_add]; norm_num
      have e4 : (2.7182818283 : ℝ) ^ 4 ≤ exp 1 ^ 4 := by gcongr
      have e5 : (99 : ℝ) ≤ exp (2 * (23 / 10)) := by
        rw [e3]
        calc (99 : ℝ) ≤ 2.7182818283 ^ 4 * (227 / 125) := by norm_num
          _ ≤ _ := by gcongr
      linarith [exp_le_exp.mp (s2.trans e5)]
    have n : |(series o.gtu (gauss lam (auxlat_convert phi o.cbg))).im| ≤ 1 / 4 :=
      (Complex.abs_im_le_norm _).trans (m1.trans t3)
    have K : |kx o lam phi| ≤ o.qn * (23 / 10 + 1 / 4) := by
      unfold kx
      rw [abs_mul, abs_of_pos hq, Complex.add_im]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add g n)) hq.le
    have C : (23 / 10 + 1 / 4 + 1 / 10000000000000000000 : ℝ) ≤ Gen.tmerc.CE_LIMIT := by
      unfold Gen.tmerc.CE_LIMIT; exact (by norm_num : (23 / 10 + 1 / 4 + 1 / 10000000000000000000 : ℝ) ≤ 2.623395162778)
    have := abs_sub_abs_le_abs_sub x (kx o lam phi)
    calc |x| ≤ o.qn * (23 / 10 + 1 / 4 + 1 / 10000000000000000000) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left C hq.le
  · obtain ⟨P, M, -⟩ := x2_par_mer h0 h1 hp
    have hc := cos_pos' b1
    have hS : 0 < 1 - (cos (auxlat_convert phi o.cbg) * sin lam) ^ 2 := by linarith
    have hn := norm_pos_iff.mpr ne
    refine ⟨_, _, ?_, ?_, rfl, c2⟩
    · positivity
    · rw [add_sub_cancel]; positivity

/-! ## Fourier polynomials in the latitude, cut at the seventh power of `n` -/

def addC : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addC p q
def scC (a : ℚ) (p : List ℚ) : List ℚ := p.map (a * ·)
def twoC : List ℚ → List ℚ
  | [] => []
  | a :: p => addC (0 :: a :: p) (addC p [0, a])
def goC : List ℚ → List ℚ → List ℚ → List ℚ
  | [], _, _ => []
  | a :: p, A, B => addC (scC a A) (goC p (addC (twoC A) (scC (-1) B)) A)
def mulC (p q : List ℚ) : List ℚ := goC p q (scC (1 / 2) (twoC q))
def addN : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => addC a b :: addN p q
def mulN : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | a :: p, q => addN (q.map (mulC a)) ([] :: mulN p q)
def bC : List ℚ → ℚ
  | [] => 0
  | a :: p => |a| + bC p
def bN : List (List ℚ) → ℚ
  | [] => 0
  | a :: p => bC a + 1 / 500 * bN p

/-- `Σ pⱼ cos ((x + j) θ)`. -/
noncomputable def evC (θ : ℝ) : ℝ → List ℚ → ℝ
  | _, [] => 0
  | x, a :: p => a * cos (x * θ) + evC θ (x + 1) p
noncomputable def evN (θ n : ℝ) : List (List ℚ) → ℝ
  | [] => 0
  | a :: p => evC θ 0 a + n * evN θ n p

theorem x2_addC (θ : ℝ) : ∀ (p q : List ℚ) (x : ℝ), evC θ x (addC p q) = evC θ x p + evC θ x q
  | [], q, x => by simp [addC, evC]
  | a :: p, [], x => by simp [addC, evC]
  | a :: p, b :: q, x => by simp only [addC, evC, x2_addC θ p q]; push_cast; ring

theorem x2_scC (θ : ℝ) (a : ℚ) : ∀ (p : List ℚ) (x : ℝ), evC θ x (scC a p) = a * evC θ x p
  | [], x => by simp [scC, evC]
  | b :: p, x => by
    have := x2_scC θ a p (x + 1)
    simp only [scC, List.map_cons, evC] at this ⊢
    rw [this]; push_cast; ring

theorem x2_shiftC (θ : ℝ) : ∀ (p : List ℚ) (x : ℝ), 2 * cos θ * evC θ x p = evC θ (x + 1) p + evC θ (x - 1) p
  | [], x => by simp [evC]
  | a :: p, x => by
    have h := x2_shiftC θ p (x + 1)
    have e : 2 * cos θ * cos (x * θ) = cos ((x + 1) * θ) + cos ((x - 1) * θ) := by
      rw [show (x + 1) * θ = x * θ + θ by ring, show (x - 1) * θ = x * θ - θ by ring, cos_add, cos_sub]; ring
    simp only [evC]
    rw [show x - 1 + 1 = x + 1 - 1 by ring]
    linear_combination (a : ℝ) * e + h

theorem x2_twoC (θ : ℝ) : ∀ p : List ℚ, evC θ 0 (twoC p) = 2 * cos θ * evC θ 0 p
  | [] => by simp [twoC, evC]
  | a :: p => by
    rw [x2_shiftC, twoC, x2_addC, x2_addC]
    simp only [evC]
    rw [show (0 : ℝ) - 1 + 1 = 0 by ring, show ((0 : ℝ) - 1) * θ = -(1 * θ) by ring, cos_neg]
    push_cast
    ring_nf

theorem x2_goC (θ Q : ℝ) : ∀ (p A B : List ℚ) (x : ℝ), evC θ 0 A = cos (x * θ) * Q → evC θ 0 B = cos ((x - 1) * θ) * Q →
    evC θ 0 (goC p A B) = evC θ x p * Q
  | [], A, B, x, _, _ => by simp [goC, evC]
  | a :: p, A, B, x, hA, hB => by
    have h := x2_goC θ Q p (addC (twoC A) (scC (-1) B)) A (x + 1) (by
      rw [x2_addC, x2_twoC, x2_scC, hA, hB, show (x + 1) * θ = x * θ + θ by ring, show (x - 1) * θ = x * θ - θ by ring,
        cos_add, cos_sub]
      push_cast; ring) (by rw [hA]; congr 2; ring)
    simp only [goC, evC]
    rw [x2_addC, x2_scC, h, hA]; ring

theorem x2_mulC (θ : ℝ) (p q : List ℚ) : evC θ 0 (mulC p q) = evC θ 0 p * evC θ 0 q := by
  refine x2_goC θ _ p q _ 0 (by simp) ?_
  rw [x2_scC, x2_twoC, show ((0 : ℝ) - 1) * θ = -θ by ring, cos_neg]
  push_cast; ring

theorem x2_addN (θ n : ℝ) : ∀ p q : List (List ℚ), evN θ n (addN p q) = evN θ n p + evN θ n q
  | [], q => by simp [addN, evN]
  | a :: p, [] => by simp [addN, evN]
  | a :: p, b :: q => by simp only [addN, evN, x2_addN θ n p q, x2_addC]; ring

theorem x2_rowN (θ n : ℝ) (a : List ℚ) : ∀ q : List (List ℚ), evN θ n (q.map (mulC a)) = evC θ 0 a * evN θ n q
  | [] => by simp [evN]
  | b :: q => by simp only [List.map_cons, evN, x2_rowN θ n a q, x2_mulC]; ring

theorem x2_mulN (θ n : ℝ) : ∀ p q : List (List ℚ), evN θ n (mulN p q) = evN θ n p * evN θ n q
  | [], q => by simp [mulN, evN]
  | a :: p, q => by simp only [mulN, x2_addN, x2_rowN, evN, x2_mulN θ n p q, evC]; ring

theorem x2_bC (θ : ℝ) : ∀ (p : List ℚ) (x : ℝ), |evC θ x p| ≤ bC p
  | [], x => by simp [evC, bC]
  | a :: p, x => by
    simp only [evC, bC]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ (x2_bC θ p _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem x2_bN (θ : ℝ) {n : ℝ} (hn : |n| ≤ 1 / 500) : ∀ p : List (List ℚ), |evN θ n p| ≤ bN p
  | [] => by simp [evN, bN]
  | a :: p => by
    simp only [evN, bN]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add (x2_bC θ a _) ?_)
    rw [abs_mul]
    exact mul_le_mul hn (x2_bN θ hn p) (abs_nonneg _) (by norm_num)

theorem x2_cutN (θ n : ℝ) : ∀ (k : ℕ) (p : List (List ℚ)), evN θ n p = evN θ n (p.take k) + n ^ k * evN θ n (p.drop k)
  | 0, p => by simp [evN]
  | k + 1, [] => by simp [evN]
  | k + 1, a :: p => by
    simp only [List.take_succ_cons, List.drop_succ_cons, evN]
    rw [x2_cutN θ n k p]; ring

/-- A series cut at `n⁷` with what the cut costs, in units of `|n|⁷`. -/
structure Ser where
  p : List (List ℚ)
  t : ℚ
deriving DecidableEq
def Ser.add (a b : Ser) : Ser := ⟨addN a.p b.p, a.t + b.t⟩
def Ser.mul (a b : Ser) : Ser :=
  ⟨(mulN a.p b.p).take 7, bN ((mulN a.p b.p).drop 7) + a.t * bN b.p + (bN a.p + a.t * (1 / 500) ^ 7) * b.t⟩
def Ser.sc (q : ℚ) (a : Ser) : Ser := ⟨a.p.map (scC q), |q| * a.t⟩

def Is (θ n f : ℝ) (S : Ser) : Prop := |f - evN θ n S.p| ≤ S.t * |n| ^ 7

theorem x2_is_add {θ n f g : ℝ} {S T : Ser} (hf : Is θ n f S) (hg : Is θ n g T) : Is θ n (f + g) (S.add T) := by
  unfold Is Ser.add at *
  simp only [x2_addN]
  push_cast
  rw [show f + g - (evN θ n S.p + evN θ n T.p) = (f - evN θ n S.p) + (g - evN θ n T.p) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem x2_is_sc {θ n f : ℝ} {S : Ser} (q : ℚ) (hf : Is θ n f S) : Is θ n (q * f) (S.sc q) := by
  unfold Is Ser.sc at *
  have e : ∀ p : List (List ℚ), evN θ n (p.map (scC q)) = q * evN θ n p := by
    intro p
    induction p with
    | nil => simp [evN]
    | cons a p ih => simp only [List.map_cons, evN, ih, x2_scC]; ring
  simp only [e]
  push_cast
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

theorem x2_is_mul {θ n f g : ℝ} (hn : |n| ≤ 1 / 500) {S T : Ser} (hf : Is θ n f S) (hg : Is θ n g T) :
    Is θ n (f * g) (S.mul T) := by
  unfold Is Ser.mul at *
  have e := x2_mulN θ n S.p T.p
  rw [x2_cutN θ n 7] at e
  have b1 := x2_bN θ hn ((mulN S.p T.p).drop 7)
  have b2 := x2_bN θ hn T.p
  have b3 := x2_bN θ hn S.p
  simp only
  generalize evN θ n ((mulN S.p T.p).take 7) = lo at e ⊢
  generalize evN θ n ((mulN S.p T.p).drop 7) = hi at e b1 ⊢
  generalize evN θ n S.p = P at *
  generalize evN θ n T.p = Q at *
  have w : |n| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hn 7
  have w0 : 0 ≤ |n| ^ 7 := by positivity
  have s0 : 0 ≤ (S.t : ℝ) * |n| ^ 7 := (abs_nonneg _).trans hf
  have t0 : 0 ≤ (T.t : ℝ) * |n| ^ 7 := (abs_nonneg _).trans hg
  have f1 : |f| * |g - Q| ≤ ((bN S.p : ℝ) + S.t * (1 / 500) ^ 7) * (T.t * |n| ^ 7) := by
    have : |f| ≤ (bN S.p : ℝ) + S.t * |n| ^ 7 := by
      have := abs_add_le (f - P) P
      rw [sub_add_cancel] at this
      linarith
    by_cases z : |n| ^ 7 = 0
    · rw [z, mul_zero] at hg t0 ⊢
      rw [le_antisymm hg (abs_nonneg _), mul_zero, mul_zero]
    · have St : 0 ≤ (S.t : ℝ) := nonneg_of_mul_nonneg_left s0 (lt_of_le_of_ne w0 (Ne.symm z))
      refine mul_le_mul (this.trans ?_) hg (abs_nonneg _) ?_
      · gcongr
      · have := (abs_nonneg P).trans b3
        positivity
  rw [show f * g - lo = n ^ 7 * hi + (f - P) * Q + f * (g - Q) by linear_combination -e]
  push_cast
  refine (abs_add_le _ _).trans (((add_le_add_left (abs_add_le _ _) _)).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have h1 : |n| ^ 7 * |hi| ≤ |n| ^ 7 * bN ((mulN S.p T.p).drop 7) := by gcongr
  have h2 : |f - P| * |Q| ≤ S.t * |n| ^ 7 * bN T.p := mul_le_mul hf b2 (abs_nonneg _) s0
  linarith

/-- Read a computed series as a literal one. -/
theorem x2_is_to {θ n f : ℝ} {S : Ser} (hf : Is θ n f S) (T : Ser) (h : S.p = T.p ∧ S.t ≤ T.t) : Is θ n f T := by
  unfold Is at *
  rw [← h.1]
  refine hf.trans ?_
  have : (S.t : ℝ) ≤ T.t := by exact_mod_cast h.2
  gcongr

theorem x2_is_err {θ n f g : ℝ} {S : Ser} (u : ℚ) (hf : Is θ n f S) (h : |g - f| ≤ u * |n| ^ 7) :
    Is θ n g ⟨S.p, S.t + u⟩ := by
  unfold Is at *
  have := abs_add_le (g - f) (f - evN θ n S.p)
  rw [sub_add_sub_cancel] at this
  push_cast
  linarith

theorem x2_is_zero {θ n f : ℝ} {S : Ser} (hf : Is θ n f S) (h : ∀ r ∈ S.p, ∀ q ∈ r, q = 0) : |f| ≤ S.t * |n| ^ 7 := by
  have z : ∀ (p : List ℚ) (x : ℝ), (∀ q ∈ p, q = 0) → evC θ x p = 0 := by
    intro p
    induction p with
    | nil => intro x _; rfl
    | cons a p ih =>
      intro x hp
      simp only [evC]
      rw [hp a (by simp), ih _ fun q hq => hp q (by simp [hq])]; simp
  have : ∀ p : List (List ℚ), (∀ r ∈ p, ∀ q ∈ r, q = 0) → evN θ n p = 0 := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons a p ih =>
      intro hp
      simp only [evN]
      rw [z a 0 (hp a (by simp)), ih fun r hr => hp r (by simp [hr])]; simp
  unfold Is at hf
  rwa [this _ h, sub_zero] at hf

/-- An exact series. -/
theorem x2_is_lit {θ n f : ℝ} {p : List (List ℚ)} (h : f = evN θ n p) : Is θ n f ⟨p, 0⟩ := by
  unfold Is; rw [h]; simp

theorem x2_is_eq {θ n f g : ℝ} {S : Ser} (hf : Is θ n f S) (h : g = f) : Is θ n g S := h ▸ hf

theorem x2_is_lead {θ n f : ℝ} (hn : |n| ≤ 1 / 500) {p : List (List ℚ)} (h : Is θ n f ⟨[] :: p, 0⟩) (G : ℚ)
    (hG : bN p ≤ G) : |f| ≤ G * |n| := by
  unfold Is at h
  simp only [evN, evC, Rat.cast_zero, zero_mul, zero_add] at h
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp h), abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((x2_bN θ hn p).trans (by exact_mod_cast hG)) (abs_nonneg _)

theorem x2_is_small {θ n f : ℝ} {S : Ser} (hf : Is θ n f S) (C : ℚ) (h : (∀ r ∈ S.p, ∀ q ∈ r, q = 0) ∧ S.t ≤ C) :
    |f| ≤ C * |n| ^ 7 := by
  refine (x2_is_zero hf h.1).trans ?_
  have : (S.t : ℝ) ≤ C := by exact_mod_cast h.2
  gcongr

theorem x2_is_one {θ n f : ℝ} (hn : |n| ≤ 1 / 500) {p : List (List ℚ)} {t : ℚ} (hf : Is θ n f ⟨[1] :: p, t⟩)
    (h : 1 / 500 * bN p + |t| * (1 / 500) ^ 7 ≤ 1 / 2) : 0 < f := by
  unfold Is at hf
  have w : |n| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hn 7
  have b : |n * evN θ n p| ≤ 1 / 500 * bN p := by
    rw [abs_mul]; exact mul_le_mul hn (x2_bN θ hn p) (abs_nonneg _) (by norm_num)
  have h' : (1 / 500 * bN p + |(t : ℝ)| * (1 / 500) ^ 7 : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this
    exact this
  have c : (t : ℝ) * |n| ^ 7 ≤ |(t : ℝ)| * (1 / 500) ^ 7 := mul_le_mul (le_abs_self _) w (by positivity) (abs_nonneg _)
  simp only [evN, evC, zero_mul, cos_zero, Rat.cast_one, mul_one, add_zero] at hf
  linarith [(abs_le.mp hf).1, (abs_le.mp b).1]

theorem x2_trig7 {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ |x| ^ 7 / 4410 ∧
    |sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 4410 := by
  have nx : ‖(x : ℂ) * Complex.I‖ = |x| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [nx]; exact hx) (n := 7) (by norm_num)
  rw [nx] at h
  have e : Complex.exp ((x : ℂ) * Complex.I) - ∑ m ∈ Finset.range 7, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ⟨cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720), sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)⟩ := by
    have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have I5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, I4, one_mul]
    have I6 : Complex.I ^ 6 = -1 := by rw [pow_succ, I5]; exact Complex.I_mul_I
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mk_eq_add_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, I2, I3, I4, I5, I6, Nat.factorial]
    push_cast
    ring
  rw [e] at h
  have k : ((Nat.succ 7 : ℕ) : ℝ) * (((Nat.factorial 7 : ℕ) : ℝ) * ((7 : ℕ) : ℝ))⁻¹ = 1 / 4410 := by
    norm_num [Nat.factorial]
  rw [k] at h
  constructor
  · have := (Complex.abs_re_le_norm _).trans h; simp only at this; linarith
  · have := (Complex.abs_im_le_norm _).trans h; simp only at this; linarith

/-- What the sine and the cosine of `δ = β - φ` lose when cut. -/
theorem x2_angle {n φ β θ δ g X : ℝ} (hn : |n| ≤ 1 / 500) (cφ : 0 < cos φ) (hθ : θ = 2 * φ) (hδ : δ = β - φ)
    (g1 : |g| ≤ ((2009 / 1000 : ℚ) : ℝ) * |n|) (δg : δ = sin θ * g) (Xδ : X = δ ^ 2) :
    |cos δ - (1 - X / 2 + X * X / 24 - X * X * X / 720)| ≤ ((3 / 100 : ℚ) : ℝ) * |n| ^ 7 ∧
    |-(tan φ * sin δ) - (-1 + cos (1 * θ)) * (g * (1 - X / 6 + X * X / 120))| ≤ ((6 / 100 : ℚ) : ℝ) * |n| ^ 7 ∧
    |cos (1 * (2 * β)) - (cos (1 * θ) * (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X)) -
      2 * ((1 / 2 - 1 / 2 * cos (2 * θ)) * (g * (1 - 2 / 3 * X + 2 / 15 * (X * X)))))| ≤ ((768 / 100 : ℚ) : ℝ) * |n| ^ 7 := by
  push_cast at g1
  have δ1 : |δ| ≤ |g| := by
    rw [δg, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have g7 : |g| ^ 7 / 4410 ≤ 3 / 100 * |n| ^ 7 := by
    have := pow_le_pow_left₀ (abs_nonneg _) g1 7
    rw [mul_pow] at this
    have w : 0 ≤ |n| ^ 7 := by positivity
    norm_num at this ⊢
    linarith
  have δ7 : |δ| ^ 7 / 4410 ≤ |g| ^ 7 / 4410 := by gcongr
  obtain ⟨t1, t2⟩ := x2_trig7 (x := δ) (by linarith)
  obtain ⟨t3, t4⟩ := x2_trig7 (x := 2 * δ) (by rw [abs_mul, abs_two]; linarith)
  have bc1 : |cos δ - (1 - X / 2 + X * X / 24 - X * X * X / 720)| ≤ ((3 / 100 : ℚ) : ℝ) * |n| ^ 7 := by
    rw [Xδ]; push_cast
    refine le_trans (le_of_eq ?_) ((t1.trans δ7).trans g7)
    congr 1; ring
  have ts : tan φ * sin θ = 1 - cos θ := by
    rw [hθ, sin_two_mul, cos_two_mul, tan_eq_sin_div_cos]
    field_simp
    linear_combination 2 * sin_sq_add_cos_sq φ
  have bs1 : |-(tan φ * sin δ) - (-1 + cos (1 * θ)) * (g * (1 - X / 6 + X * X / 120))| ≤ ((6 / 100 : ℚ) : ℝ) * |n| ^ 7 := by
    have e : -(tan φ * sin δ) - (-1 + cos (1 * θ)) * (g * (1 - X / 6 + X * X / 120)) =
        -(tan φ * (sin δ - (δ - δ ^ 3 / 6 + δ ^ 5 / 120))) := by
      rw [Xδ, one_mul]
      linear_combination -(g * (1 - δ ^ 2 / 6 + δ ^ 2 * δ ^ 2 / 120)) * ts - tan φ * (1 - δ ^ 2 / 6 + δ ^ 4 / 120) * δg
    rw [e, abs_neg, abs_mul]
    have b : |tan φ| * |δ| ^ 7 ≤ 2 * |g| ^ 7 := by
      have : |tan φ| * |δ| ^ 7 = |tan φ * sin θ| * |sin θ| ^ 6 * |g| ^ 7 := by rw [δg, abs_mul, abs_mul]; ring
      rw [this, ts]
      have b1 : |1 - cos θ| ≤ 2 := by rw [abs_le]; constructor <;> linarith [neg_one_le_cos θ, cos_le_one θ]
      have b2 : |sin θ| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
      calc |1 - cos θ| * |sin θ| ^ 6 * |g| ^ 7 ≤ 2 * 1 * |g| ^ 7 := by gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left t2 (abs_nonneg (tan φ))
    push_cast
    linarith
  have ββ : 2 * β = θ + 2 * δ := by rw [hθ, hδ]; ring
  have bc2 : |cos (1 * (2 * β)) - (cos (1 * θ) * (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X)) -
      2 * ((1 / 2 - 1 / 2 * cos (2 * θ)) * (g * (1 - 2 / 3 * X + 2 / 15 * (X * X)))))| ≤ ((768 / 100 : ℚ) : ℝ) * |n| ^ 7 := by
    have e : cos (1 * (2 * β)) - (cos (1 * θ) * (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X)) -
      2 * ((1 / 2 - 1 / 2 * cos (2 * θ)) * (g * (1 - 2 / 3 * X + 2 / 15 * (X * X))))) =
        cos θ * (cos (2 * δ) - (1 - (2 * δ) ^ 2 / 2 + (2 * δ) ^ 4 / 24 - (2 * δ) ^ 6 / 720)) -
        sin θ * (sin (2 * δ) - (2 * δ - (2 * δ) ^ 3 / 6 + (2 * δ) ^ 5 / 120)) := by
      have s : 1 / 2 - 1 / 2 * cos (2 * θ) = sin θ ^ 2 := by
        rw [cos_two_mul]; linear_combination -(sin_sq_add_cos_sq θ)
      rw [one_mul, one_mul, ββ, cos_add, s, Xδ]
      linear_combination -(2 * sin θ * (1 - 2 / 3 * δ ^ 2 + 2 / 15 * δ ^ 4)) * δg
    rw [e]
    have b0 : |2 * δ| ^ 7 / 4410 ≤ 128 * (3 / 100 * |n| ^ 7) := by
      rw [abs_mul, abs_two, mul_pow]; linarith [δ7.trans g7]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul (abs_cos_le_one θ) (t3.trans b0) (abs_nonneg _) one_pos.le
    have b2 := mul_le_mul (abs_sin_le_one θ) (t4.trans b0) (abs_nonneg _) one_pos.le
    push_cast
    linarith
  exact ⟨bc1, bs1, bc2⟩

theorem x2_clen (y : ℝ) {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ} (h6 : b6 = 12 * a6)
    (h5 : b5 = 10 * a5 + 2 * (cos (1 * y) * b6)) (h4 : b4 = 8 * a4 + 2 * (cos (1 * y) * b5) - b6)
    (h3 : b3 = 6 * a3 + 2 * (cos (1 * y) * b4) - b5) (h2 : b2 = 4 * a2 + 2 * (cos (1 * y) * b3) - b4)
    (h1 : b1 = 2 * a1 + 2 * (cos (1 * y) * b2) - b3) :
    cos (1 * y) * b1 - b2 = 2 * (a1 * cos (1 * y)) + 4 * (a2 * cos (2 * y)) + 6 * (a3 * cos (3 * y)) +
      8 * (a4 * cos (4 * y)) + 10 * (a5 * cos (5 * y)) + 12 * (a6 * cos (6 * y)) := by
  have ch : ∀ x : ℝ, cos ((x + 1) * y) = 2 * (cos (1 * y) * cos (x * y)) - cos ((x - 1) * y) := by
    intro x
    rw [show (x + 1) * y = x * y + 1 * y by ring, show (x - 1) * y = x * y - 1 * y by ring, cos_add, cos_sub]; ring
  have c2 := ch 1
  have c3 := ch 2
  have c4 := ch 3
  have c5 := ch 4
  have c6 := ch 5
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, zero_mul, cos_zero] at c2
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at c3
  rw [show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at c4
  rw [show (4 : ℝ) + 1 = 5 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num] at c5
  rw [show (5 : ℝ) + 1 = 6 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] at c6
  rw [c6, c5, c4, c3, c2, h1, h2, h3, h4, h5, h6]
  ring

theorem x2_eighth {n : ℝ} (hn : |n| ≤ 1 / 500) :
    |(1 - n ^ 2) ^ 4 - (1 - 4 * n ^ 2 + 6 * n ^ 4 - 4 * n ^ 6)| ≤ ((1 : ℚ) : ℝ) * |n| ^ 7 := by
    have : |n| ^ 8 ≤ 1 * |n| ^ 7 := by rw [pow_succ']; gcongr; linarith
    rw [show (1 - n ^ 2) ^ 4 - (1 - 4 * n ^ 2 + 6 * n ^ 4 - 4 * n ^ 6) = n ^ 8 by ring, abs_pow]
    push_cast; exact this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **The two series of the exact `tmerc` meet the ellipsoid to the seventh power of `n`.** With `β` the conformal latitude
of the program at `φ` and `D = 1 + 2 n cos 2φ + n²`: the slope of `β` is `(1 - n)² cos β / (cos φ D)` to `C1 |n|⁷`, and the
slope of the rectifying latitude through `β`, times the rectifying radius, is that of the meridian arc. -/
theorem x2_seventh {n φ β : ℝ} (hn : |n| ≤ 1 / 500) (hφ : |φ| < π / 2) {f a : Array ℝ}
    (hf : f = (auxlat_coeffs n .Geographic .Conformal).getD default)
    (ha : a = (auxlat_coeffs n .Conformal .Rectifying).getD default) (hβ : β = auxlat_convert φ f) :
    |slope f φ * (1 + 2 * n * cos (2 * φ) + n ^ 2) - (1 - n) ^ 2 * (cos β / cos φ)| ≤ 436 * |n| ^ 7 ∧
    |((1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) * ((1 + ∑ k ∈ Finset.range 6, Rs.idx a k *
      (cos (2 * (k + 1) * β) * (2 * (k + 1)))) * slope f φ)) ^ 2 * (1 + 2 * n * cos (2 * φ) + n ^ 2) ^ 3 -
      (1 - n ^ 2) ^ 4| ≤ 17611 * |n| ^ 7 ∧
    0 < 1 + ∑ k ∈ Finset.range 6, Rs.idx a k * (cos (2 * (k + 1) * β) * (2 * (k + 1))) := by
  have cφ := cos_pos' hφ
  rw [x2_phi_to_chi, Option.getD_some] at hf
  rw [x2_chi_to_mu, Option.getD_some] at ha
  have sz : f.size = 6 := by rw [hf]; rfl
  rw [x2_auxlat_eq _ f (by rw [sz]; simp [Rs.loopFuel])] at hβ
  unfold slope
  rw [sz] at hβ ⊢
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = n ^ 1 * ((-(2)) + n * ((2 / 3) + n * ((4 / 3) + n * ((-(82 / 45)) + n * ((32 / 45) + n * (4642 / 4725)))))) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = n ^ 2 * ((5 / 3) + n * ((-(16 / 15)) + n * ((-(13 / 9)) + n * ((904 / 315) + n * (-(1522 / 945)))))) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f3, f3 = n ^ 3 * ((-(26 / 15)) + n * ((34 / 21) + n * ((8 / 5) + n * (-(12686 / 2835))))) := ⟨_, rfl⟩
  obtain ⟨f4, hf4⟩ : ∃ f4, f4 = n ^ 4 * ((1237 / 630) + n * ((-(12 / 5)) + n * (-(24832 / 14175)))) := ⟨_, rfl⟩
  obtain ⟨f5, hf5⟩ : ∃ f5, f5 = n ^ 5 * ((-(734 / 315)) + n * (109598 / 31185)) := ⟨_, rfl⟩
  obtain ⟨f6, hf6⟩ : ∃ f6, f6 = n ^ 6 * (444337 / 155925) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800)))))) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360)))))) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440)))) := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a4, a4 = n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600))) := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ a5, a5 = n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840))) := ⟨_, rfl⟩
  obtain ⟨a6, ha6⟩ : ∃ a6, a6 = n ^ 6 * (212378941 / 319334400) := ⟨_, rfl⟩
  rw [← hf1, ← hf2, ← hf3, ← hf4, ← hf5, ← hf6] at hf
  rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6] at ha
  have hy : ∀ x0 x1 x2 x3 x4 x5 : ℝ, #[x0, x1, x2, x3, x4, x5].getD 0 default = x0 ∧
      #[x0, x1, x2, x3, x4, x5].getD 1 default = x1 ∧ #[x0, x1, x2, x3, x4, x5].getD 2 default = x2 ∧
      #[x0, x1, x2, x3, x4, x5].getD 3 default = x3 ∧ #[x0, x1, x2, x3, x4, x5].getD 4 default = x4 ∧
      #[x0, x1, x2, x3, x4, x5].getD 5 default = x5 := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx : ∀ x0 x1 x2 x3 x4 x5 : ℝ, Rs.idx #[x0, x1, x2, x3, x4, x5] ((0 : ℕ) : ℤ) = x0 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((1 : ℕ) : ℤ) = x1 ∧ Rs.idx #[x0, x1, x2, x3, x4, x5] ((2 : ℕ) : ℤ) = x2 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((3 : ℕ) : ℤ) = x3 ∧ Rs.idx #[x0, x1, x2, x3, x4, x5] ((4 : ℕ) : ℤ) = x4 ∧
      Rs.idx #[x0, x1, x2, x3, x4, x5] ((5 : ℕ) : ℤ) = x5 := fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hf] at hβ ⊢
  rw [ha]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, (hy _ _ _ _ _ _).1, (hy _ _ _ _ _ _).2.1,
    (hy _ _ _ _ _ _).2.2.1, (hy _ _ _ _ _ _).2.2.2.1, (hy _ _ _ _ _ _).2.2.2.2.1, (hy _ _ _ _ _ _).2.2.2.2.2,
    (hx _ _ _ _ _ _).1, (hx _ _ _ _ _ _).2.1, (hx _ _ _ _ _ _).2.2.1, (hx _ _ _ _ _ _).2.2.2.1,
    (hx _ _ _ _ _ _).2.2.2.2.1, (hx _ _ _ _ _ _).2.2.2.2.2] at hβ ⊢
  clear hf ha hx hy
  push_cast at hβ ⊢
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * φ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = β - φ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = f1 * (1) + f2 * (2 * cos (1 * θ)) + f3 * (1 + 2 * cos (2 * θ)) + f4 * (2 * cos (1 * θ) + 2 * cos (3 * θ)) + f5 * (1 + 2 * cos (2 * θ) + 2 * cos (4 * θ)) + f6 * (2 * cos (1 * θ) + 2 * cos (3 * θ) + 2 * cos (5 * θ)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (1 / 2 - 1 / 2 * cos (2 * θ)) * (g * g) := ⟨_, rfl⟩
  have st : ∀ x : ℝ, 2 * sin θ * cos (x * θ) = sin ((x + 1) * θ) - sin ((x - 1) * θ) := by
    intro x
    rw [show (x + 1) * θ = x * θ + θ by ring, show (x - 1) * θ = x * θ - θ by ring, sin_add, sin_sub]; ring
  have δg : δ = sin θ * g := by
    have s1 := st 1
    have s2 := st 2
    have s3 := st 3
    have s4 := st 4
    have s5 := st 5
    norm_num at s1 s2 s3 s4 s5
    have e : ∀ x : ℝ, 2 * x * φ = x * θ := fun x => by rw [hθ]; ring
    rw [hδ, hβ, hg]
    simp only [e, one_mul, zero_add]
    norm_num
    linear_combination -(f2 + f4 + f6) * s1 - (f3 + f5) * s2 - (f4 + f6) * s3 - f5 * s4 - f6 * s5
  have Xδ : X = δ ^ 2 := by
    rw [hX, δg, cos_two_mul]
    linear_combination -(g ^ 2) * sin_sq_add_cos_sq θ
  have If1 : Is θ n (f1) ⟨[[], [-2], [2/3], [4/3], [-82/45], [32/45], [4642/4725]], 0⟩ := x2_is_lit (by rw [hf1]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have If2 : Is θ n (f2) ⟨[[], [], [5/3], [-16/15], [-13/9], [904/315], [-1522/945]], 0⟩ := x2_is_lit (by rw [hf2]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have If3 : Is θ n (f3) ⟨[[], [], [], [-26/15], [34/21], [8/5], [-12686/2835]], 0⟩ := x2_is_lit (by rw [hf3]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have If4 : Is θ n (f4) ⟨[[], [], [], [], [1237/630], [-12/5], [-24832/14175]], 0⟩ := x2_is_lit (by rw [hf4]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have If5 : Is θ n (f5) ⟨[[], [], [], [], [], [-734/315], [109598/31185]], 0⟩ := x2_is_lit (by rw [hf5]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have If6 : Is θ n (f6) ⟨[[], [], [], [], [], [], [444337/155925]], 0⟩ := x2_is_lit (by rw [hf6]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia1 : Is θ n (a1) ⟨[[], [1/2], [-2/3], [5/16], [41/180], [-127/288], [7891/37800]], 0⟩ := x2_is_lit (by rw [ha1]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia2 : Is θ n (a2) ⟨[[], [], [13/48], [-3/5], [557/1440], [281/630], [-1983433/1935360]], 0⟩ := x2_is_lit (by rw [ha2]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia3 : Is θ n (a3) ⟨[[], [], [], [61/240], [-103/140], [15061/26880], [167603/181440]], 0⟩ := x2_is_lit (by rw [ha3]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia4 : Is θ n (a4) ⟨[[], [], [], [], [49561/161280], [-179/168], [6601661/7257600]], 0⟩ := x2_is_lit (by rw [ha4]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia5 : Is θ n (a5) ⟨[[], [], [], [], [], [34729/80640], [-3418889/1995840]], 0⟩ := x2_is_lit (by rw [ha5]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Ia6 : Is θ n (a6) ⟨[[], [], [], [], [], [], [212378941/319334400]], 0⟩ := x2_is_lit (by rw [ha6]; simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have U1 : Is θ n (1) ⟨[[1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have U2 : Is θ n (2 * cos (1 * θ)) ⟨[[0, 2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have U3 : Is θ n (1 + 2 * cos (2 * θ)) ⟨[[1, 0, 2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have U4 : Is θ n (2 * cos (1 * θ) + 2 * cos (3 * θ)) ⟨[[0, 2, 0, 2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have U5 : Is θ n (1 + 2 * cos (2 * θ) + 2 * cos (4 * θ)) ⟨[[1, 0, 2, 0, 2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have U6 : Is θ n (2 * cos (1 * θ) + 2 * cos (3 * θ) + 2 * cos (5 * θ)) ⟨[[0, 2, 0, 2, 0, 2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T1 : Is θ n (cos (1 * θ)) ⟨[[0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T2 : Is θ n (cos (2 * θ)) ⟨[[0, 0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T3 : Is θ n (cos (3 * θ)) ⟨[[0, 0, 0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T4 : Is θ n (cos (4 * θ)) ⟨[[0, 0, 0, 0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T5 : Is θ n (cos (5 * θ)) ⟨[[0, 0, 0, 0, 0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have T6 : Is θ n (cos (6 * θ)) ⟨[[0, 0, 0, 0, 0, 0, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have g1' : Is θ n (f1 * (1)) ⟨[[], [-2], [2/3], [4/3], [-82/45], [32/45], [4642/4725]], 0⟩ := x2_is_to (x2_is_mul hn If1 U1) _ (by decide +kernel)
  have g2' : Is θ n (f2 * (2 * cos (1 * θ))) ⟨[[], [], [0, 10/3], [0, -32/15], [0, -26/9], [0, 1808/315], [0, -3044/945]], 0⟩ := x2_is_to (x2_is_mul hn If2 U2) _ (by decide +kernel)
  have G2 : Is θ n (_) ⟨[[], [-2], [2/3, 10/3], [4/3, -32/15], [-82/45, -26/9], [32/45, 1808/315], [4642/4725, -3044/945]], 0⟩ := x2_is_to (x2_is_add g1' g2') _ (by decide +kernel)
  have g3' : Is θ n (f3 * (1 + 2 * cos (2 * θ))) ⟨[[], [], [], [-26/15, 0, -52/15], [34/21, 0, 68/21], [8/5, 0, 16/5], [-12686/2835, 0, -25372/2835]], 0⟩ := x2_is_to (x2_is_mul hn If3 U3) _ (by decide +kernel)
  have G3 : Is θ n (_) ⟨[[], [-2], [2/3, 10/3], [-2/5, -32/15, -52/15], [-64/315, -26/9, 68/21], [104/45, 1808/315, 16/5], [-7072/2025, -3044/945, -25372/2835]], 0⟩ := x2_is_to (x2_is_add G2 g3') _ (by decide +kernel)
  have g4' : Is θ n (f4 * (2 * cos (1 * θ) + 2 * cos (3 * θ))) ⟨[[], [], [], [], [0, 1237/315, 0, 1237/315], [0, -24/5, 0, -24/5], [0, -49664/14175, 0, -49664/14175]], 0⟩ := x2_is_to (x2_is_mul hn If4 U4) _ (by decide +kernel)
  have G4 : Is θ n (_) ⟨[[], [-2], [2/3, 10/3], [-2/5, -32/15, -52/15], [-64/315, 109/105, 68/21, 1237/315], [104/45, 296/315, 16/5, -24/5], [-7072/2025, -95324/14175, -25372/2835, -49664/14175]], 0⟩ := x2_is_to (x2_is_add G3 g4') _ (by decide +kernel)
  have g5' : Is θ n (f5 * (1 + 2 * cos (2 * θ) + 2 * cos (4 * θ))) ⟨[[], [], [], [], [], [-734/315, 0, -1468/315, 0, -1468/315], [109598/31185, 0, 219196/31185, 0, 219196/31185]], 0⟩ := x2_is_to (x2_is_mul hn If5 U5) _ (by decide +kernel)
  have G5 : Is θ n (_) ⟨[[], [-2], [2/3, 10/3], [-2/5, -32/15, -52/15], [-64/315, 109/105, 68/21, 1237/315], [-2/105, 296/315, -92/63, -24/5, -1468/315], [3446/155925, -95324/14175, -59896/31185, -49664/14175, 219196/31185]], 0⟩ := x2_is_to (x2_is_add G4 g5') _ (by decide +kernel)
  have g6' : Is θ n (f6 * (2 * cos (1 * θ) + 2 * cos (3 * θ) + 2 * cos (5 * θ))) ⟨[[], [], [], [], [], [], [0, 888674/155925, 0, 888674/155925, 0, 888674/155925]], 0⟩ := x2_is_to (x2_is_mul hn If6 U6) _ (by decide +kernel)
  have G6 : Is θ n (_) ⟨[[], [-2], [2/3, 10/3], [-2/5, -32/15, -52/15], [-64/315, 109/105, 68/21, 1237/315], [-2/105, 296/315, -92/63, -24/5, -1468/315], [3446/155925, -31978/31185, -59896/31185, 9782/4455, 219196/31185, 888674/155925]], 0⟩ := x2_is_to (x2_is_add G5 g6') _ (by decide +kernel)
  have Ig : Is θ n (g) ⟨[[], [-2], [2/3, 10/3], [-2/5, -32/15, -52/15], [-64/315, 109/105, 68/21, 1237/315], [-2/105, 296/315, -92/63, -24/5, -1468/315], [3446/155925, -31978/31185, -59896/31185, 9782/4455, 219196/31185, 888674/155925]], 0⟩ := x2_is_eq G6 hg
  obtain ⟨bc1, bs1, bc2⟩ := x2_angle hn cφ hθ hδ (x2_is_lead hn Ig (2009 / 1000) (by decide +kernel)) δg Xδ
  obtain ⟨b6, hb6⟩ : ∃ b6, b6 = 12 * a6 := ⟨_, rfl⟩
  obtain ⟨b5, hb5⟩ : ∃ b5, b5 = 10 * a5 + 2 * (cos (1 * (2 * β)) * b6) := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ b4, b4 = 8 * a4 + 2 * (cos (1 * (2 * β)) * b5) - b6 := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 = 6 * a3 + 2 * (cos (1 * (2 * β)) * b4) - b5 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = 4 * a2 + 2 * (cos (1 * (2 * β)) * b3) - b4 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = 2 * a1 + 2 * (cos (1 * (2 * β)) * b2) - b3 := ⟨_, rfl⟩
  have cl := x2_clen (2 * β) hb6 hb5 hb4 hb3 hb2 hb1
  have b8 := x2_eighth hn
  have I1 : Is θ n (1) ⟨[[1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have s1' : Is θ n (f1 * cos (1 * θ)) ⟨[[], [0, -2], [0, 2/3], [0, 4/3], [0, -82/45], [0, 32/45], [0, 4642/4725]], 0⟩ := x2_is_to (x2_is_mul hn If1 T1) _ (by decide +kernel)
  have s2' : Is θ n (f2 * cos (2 * θ)) ⟨[[], [], [0, 0, 5/3], [0, 0, -16/15], [0, 0, -13/9], [0, 0, 904/315], [0, 0, -1522/945]], 0⟩ := x2_is_to (x2_is_mul hn If2 T2) _ (by decide +kernel)
  have s3' : Is θ n (f3 * cos (3 * θ)) ⟨[[], [], [], [0, 0, 0, -26/15], [0, 0, 0, 34/21], [0, 0, 0, 8/5], [0, 0, 0, -12686/2835]], 0⟩ := x2_is_to (x2_is_mul hn If3 T3) _ (by decide +kernel)
  have s4' : Is θ n (f4 * cos (4 * θ)) ⟨[[], [], [], [], [0, 0, 0, 0, 1237/630], [0, 0, 0, 0, -12/5], [0, 0, 0, 0, -24832/14175]], 0⟩ := x2_is_to (x2_is_mul hn If4 T4) _ (by decide +kernel)
  have s5' : Is θ n (f5 * cos (5 * θ)) ⟨[[], [], [], [], [], [0, 0, 0, 0, 0, -734/315], [0, 0, 0, 0, 0, 109598/31185]], 0⟩ := x2_is_to (x2_is_mul hn If5 T5) _ (by decide +kernel)
  have s6' : Is θ n (f6 * cos (6 * θ)) ⟨[[], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 444337/155925]], 0⟩ := x2_is_to (x2_is_mul hn If6 T6) _ (by decide +kernel)
  have Isl : Is θ n (1 + (2 * (f1 * cos (1 * θ)) + 4 * (f2 * cos (2 * θ)) + 6 * (f3 * cos (3 * θ)) + 8 * (f4 * cos (4 * θ)) + 10 * (f5 * cos (5 * θ)) + 12 * (f6 * cos (6 * θ)))) ⟨[[1], [0, -4], [0, 4/3, 20/3], [0, 8/3, -64/15, -52/5], [0, -164/45, -52/9, 68/7, 4948/315], [0, 64/45, 3616/315, 48/5, -96/5, -1468/63], [0, 9284/4725, -6088/945, -25372/945, -198656/14175, 219196/6237, 1777348/51975]], 0⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_add (x2_is_add (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (2) s1')) (x2_is_sc (4) s2')) (x2_is_sc (6) s3')) (x2_is_sc (8) s4')) (x2_is_sc (10) s5')) (x2_is_sc (12) s6')) _ (by decide +kernel)) (by push_cast; ring)
  have Igg : Is θ n (g * g) ⟨[[], [], [4], [-8/3, -40/3], [38/5, 584/45, 874/45], [-2152/315, -2228/105, -864/35, -8588/315], [11066/945, 76388/4725, 150056/4725, 28772/675, 178322/4725]], 22457/100⟩ := x2_is_to (x2_is_mul hn Ig Ig) _ (by decide +kernel)
  have Is2 : Is θ n (1 / 2 - 1 / 2 * cos (2 * θ)) ⟨[[1/2, 0, -1/2]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have IX' : Is θ n (_) ⟨[[], [], [2, 0, -2], [-4/3, -10/3, 4/3, 10/3], [-19/18, 146/45, 266/45, -146/45, -437/90], [124/45, 68/45, -2812/315, -2623/315, 216/35, 2147/315], [-469/225, -10418/1575, 53/90, 16321/945, 51647/4725, -7193/675, -89161/9450]], 22457/100⟩ := x2_is_to (x2_is_mul hn Is2 Igg) _ (by decide +kernel)
  have IX : Is θ n (X) ⟨[[], [], [2, 0, -2], [-4/3, -10/3, 4/3, 10/3], [-19/18, 146/45, 266/45, -146/45, -437/90], [124/45, 68/45, -2812/315, -2623/315, 216/35, 2147/315], [-469/225, -10418/1575, 53/90, 16321/945, 51647/4725, -7193/675, -89161/9450]], 22457/100⟩ := x2_is_eq IX' hX
  have IX2 : Is θ n (X * X) ⟨[[], [], [], [], [6, 0, -8, 0, 2], [-8, -40/3, 32/3, 20, -8/3, -20/3], [-34/15, 328/15, 427/15, -164/5, -622/15, 164/15, 229/15]], 9054/25⟩ := x2_is_to (x2_is_mul hn IX IX) _ (by decide +kernel)
  have IX3 : Is θ n (X * X * X) ⟨[[], [], [], [], [], [], [20, 0, -30, 0, 12, 0, -2]], 32993/100⟩ := x2_is_to (x2_is_mul hn IX2 IX) _ (by decide +kernel)
  have Icd' : Is θ n (1 - X / 2 + X * X / 24 - X * X * X / 720) ⟨[[1], [], [-1, 0, 1], [2/3, 5/3, -2/3, -5/3], [7/9, -73/45, -148/45, 73/45, 113/45], [-77/45, -59/45, 1546/315, 1574/315, -1007/315, -129/35], [23/25, 6644/1575, 14/15, -9452/945, -34066/4725, 3904/675, 25309/4725]], 3196/25⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (-1/2) IX)) (x2_is_sc (1/24) IX2)) (x2_is_sc (-1/720) IX3)) _ (by decide +kernel)) (by push_cast; ring)
  have Icd : Is θ n (cos δ) ⟨[[1], [], [-1, 0, 1], [2/3, 5/3, -2/3, -5/3], [7/9, -73/45, -148/45, 73/45, 113/45], [-77/45, -59/45, 1546/315, 1574/315, -1007/315, -129/35], [23/25, 6644/1575, 14/15, -9452/945, -34066/4725, 3904/675, 25309/4725]], 12787/100⟩ := x2_is_to (x2_is_err (3 / 100) Icd' bc1) _ (by decide +kernel)
  have Isn' : Is θ n (1 - X / 6 + X * X / 120) ⟨[[1], [], [-1/3, 0, 1/3], [2/9, 5/9, -2/9, -5/9], [61/270, -73/135, -142/135, 73/135, 223/270], [-71/135, -49/135, 298/189, 1469/945, -331/315, -1126/945], [887/2700, 1214/945, 751/5400, -44677/14175, -122887/56700, 3781/2025, 192749/113400]], 809/20⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (-1/6) IX)) (x2_is_sc (1/120) IX2)) _ (by decide +kernel)) (by push_cast; ring)
  have Isn : Is θ n (g * (1 - X / 6 + X * X / 120)) ⟨[[], [-2], [2/3, 10/3], [4/15, -32/15, -62/15], [-274/315, -22/35, 82/21, 1762/315], [10/63, 982/315, 478/315, -314/45, -2462/315], [98926/155925, -51074/31185, -237128/31185, -80114/31185, 377332/31185, 575698/51975]], 2227/50⟩ := x2_is_to (x2_is_mul hn Ig Isn') _ (by decide +kernel)
  have Im1 : Is θ n (-1 + cos (1 * θ)) ⟨[[-1, 1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have Its' : Is θ n ((-1 + cos (1 * θ)) * (g * (1 - X / 6 + X * X / 120))) ⟨[[], [2, -2], [1, -8/3, 5/3], [-4/3, 1/3, 46/15, -31/15], [5/9, 77/45, -64/45, -1147/315, 881/315], [7/5, -11/5, -362/105, 134/35, 1363/315, -1231/315], [-109/75, -7228/4725, 5198/945, 4552/945, -111218/14175, -783764/155925, 287849/51975]], 2227/25⟩ := x2_is_to (x2_is_mul hn Im1 Isn) _ (by decide +kernel)
  have Its : Is θ n (-(tan φ * sin δ)) ⟨[[], [2, -2], [1, -8/3, 5/3], [-4/3, 1/3, 46/15, -31/15], [5/9, 77/45, -64/45, -1147/315, 881/315], [7/5, -11/5, -362/105, 134/35, 1363/315, -1231/315], [-109/75, -7228/4725, 5198/945, 4552/945, -111218/14175, -783764/155925, 287849/51975]], 4457/50⟩ := x2_is_to (x2_is_err (6 / 100) Its' bs1) _ (by decide +kernel)
  have IK : Is θ n (cos δ + -(tan φ * sin δ)) ⟨[[1], [2, -2], [0, -8/3, 8/3], [-2/3, 2, 12/5, -56/15], [4/3, 4/45, -212/45, -212/105, 1672/315], [-14/45, -158/45, 92/63, 556/63, 356/315, -2392/315], [-8/15, 12704/4725, 1216/189, -140/27, -30488/2025, 23612/31185, 566248/51975]], 21701/100⟩ := x2_is_to (x2_is_add Icd Its) _ (by decide +kernel)
  have ID : Is θ n (1 + 2 * n * cos θ + n ^ 2) ⟨[[1], [0, 2], [1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; norm_num; try ring)
  have Ioo : Is θ n ((1 - n) ^ 2) ⟨[[1], [-2], [1]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have IL : Is θ n (_) ⟨[[1], [0, -2], [-3, 4/3, 8/3], [4/3, 16/3, -44/15, -56/15], [8/3, -296/45, -308/45, 572/105, 1672/315], [-164/45, -76/45, 4184/315, 2876/315, -332/35, -2392/315], [64/45, 46304/4725, -1132/945, -23488/945, -170216/14175, 497228/31185, 566248/51975]], 2297/20⟩ := x2_is_to (x2_is_mul hn Isl ID) _ (by decide +kernel)
  have IR : Is θ n (_) ⟨[[1], [0, -2], [-3, 4/3, 8/3], [4/3, 16/3, -44/15, -56/15], [8/3, -296/45, -308/45, 572/105, 1672/315], [-164/45, -76/45, 4184/315, 2876/315, -332/35, -2392/315], [64/45, 46304/4725, -1132/945, -23488/945, -170216/14175, 497228/31185, 566248/51975]], 6407/20⟩ := x2_is_to (x2_is_mul hn Ioo IK) _ (by decide +kernel)
  have C1 := x2_is_small (x2_is_add IL (x2_is_sc (-1) IR)) (436) (by decide +kernel)
  have Ic2' : Is θ n (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X)) ⟨[[1], [], [-4, 0, 4], [8/3, 20/3, -8/3, -20/3], [55/9, -292/45, -772/45, 292/45, 497/45], [-488/45, -536/45, 7864/315, 9446/315, -4448/315, -1898/105], [22/25, 43796/1575, 307/15, -53306/945, -238954/4725, 19306/675, 138091/4725]], 71991/100⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (-2) IX)) (x2_is_sc (2/3) IX2)) (x2_is_sc (-4/45) IX3)) _ (by decide +kernel)) (by push_cast; ring)
  have In2' : Is θ n (1 - 2 / 3 * X + 2 / 15 * (X * X)) ⟨[[1], [], [-4/3, 0, 4/3], [8/9, 20/9, -8/9, -20/9], [203/135, -292/135, -676/135, 292/135, 473/135], [-392/135, -376/135, 6968/945, 7766/945, -1408/315, -5134/945], [734/675, 34612/4725, 2297/675, -225202/14175, -181666/14175, 17338/2025, 23603/2835]], 19801/100⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (-2/3) IX)) (x2_is_sc (2/15) IX2)) _ (by decide +kernel)) (by push_cast; ring)
  have Iu1 : Is θ n (cos (1 * θ) * (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X))) ⟨[[0, 1], [], [0, -2, 0, 2], [10/3, 4/3, 0, -4/3, -10/3], [-146/45, -37/15, 0, -55/18, 146/45, 497/90], [-268/45, 172/105, 949/105, 244/45, 268/45, -2224/315, -949/105], [21898/1575, 1667/150, -9653/675, -142249/9450, -21898/1575, -1601/150, 9653/675, 138091/9450]], 71991/100⟩ := x2_is_to (x2_is_mul hn T1 Ic2') _ (by decide +kernel)
  have Iu2 : Is θ n (g * (1 - 2 / 3 * X + 2 / 15 * (X * X))) ⟨[[], [-2], [2/3, 10/3], [34/15, -32/15, -92/15], [-904/315, -197/35, 124/21, 3337/315], [-32/63, 608/63, 3796/315, -608/45, -1114/63], [697216/155925, -4412/31185, -121712/4455, -681803/31185, 174506/6237, 1500743/51975]], 20943/100⟩ := x2_is_to (x2_is_mul hn Ig In2') _ (by decide +kernel)
  have Iu3 : Is θ n ((1 / 2 - 1 / 2 * cos (2 * θ)) * (g * (1 - 2 / 3 * X + 2 / 15 * (X * X)))) ⟨[[], [-1, 0, 1], [1/3, 5/6, -1/3, -5/6], [8/3, -8/15, -21/5, 8/15, 23/15], [-131/45, -73/18, 1382/315, 8447/1260, -31/21, -3337/1260], [-49/15, 608/105, 107/10, -2888/315, -3734/315, 152/45, 557/126], [42836/4725, 20527/3780, -216317/9450, -1027109/56700, 649261/31185, 12413473/623700, -87253/12474, -1500743/207900]], 20943/100⟩ := x2_is_to (x2_is_mul hn Is2 Iu2) _ (by decide +kernel)
  have ICC' : Is θ n (cos (1 * θ) * (1 - 2 * X + 2 / 3 * (X * X) - 4 / 45 * (X * X * X)) - 2 * ((1 / 2 - 1 / 2 * cos (2 * θ)) * (g * (1 - 2 / 3 * X + 2 / 15 * (X * X))))) ⟨[[0, 1], [2, 0, -2], [-2/3, -11/3, 2/3, 11/3], [-2, 12/5, 42/5, -12/5, -32/5], [116/45, 254/45, -2764/315, -5186/315, 1952/315, 1136/105], [26/45, -348/35, -1298/105, 7484/315, 9344/315, -4352/315, -5632/315], [-2854/675, 1193/4725, 49582/1575, 42883/2025, -1237216/22275, -7870976/155925, 4411168/155925, 215696/7425]], 113877/100⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_sc (1) Iu1) (x2_is_sc (-2) Iu3)) _ (by decide +kernel)) (by push_cast; ring)
  have C'1 : Is θ n (cos (1 * (2 * β))) ⟨[[0, 1], [2, 0, -2], [-2/3, -11/3, 2/3, 11/3], [-2, 12/5, 42/5, -12/5, -32/5], [116/45, 254/45, -2764/315, -5186/315, 1952/315, 1136/105], [26/45, -348/35, -1298/105, 7484/315, 9344/315, -4352/315, -5632/315], [-2854/675, 1193/4725, 49582/1575, 42883/2025, -1237216/22275, -7870976/155925, 4411168/155925, 215696/7425]], 22929/20⟩ := x2_is_to (x2_is_err (768 / 100) ICC' bc2) _ (by decide +kernel)
  have Ib6' : Is θ n (12 * a6) ⟨[[], [], [], [], [], [], [212378941/26611200]], 0⟩ := x2_is_eq (x2_is_to (x2_is_sc (12) Ia6) _ (by decide +kernel)) (by push_cast; ring)
  have Ib6 : Is θ n (b6) ⟨[[], [], [], [], [], [], [212378941/26611200]], 0⟩ := x2_is_eq Ib6' hb6
  have M5 : Is θ n (cos (1 * (2 * β)) * b6) ⟨[[], [], [], [], [], [], [0, 212378941/26611200]], 3207/100⟩ := x2_is_to (x2_is_mul hn C'1 Ib6) _ (by decide +kernel)
  have Ib5' : Is θ n (10 * a5 + 2 * (cos (1 * (2 * β)) * b6)) ⟨[[], [], [], [], [], [34729/8064], [-3418889/199584, 212378941/13305600]], 3207/50⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_sc (10) Ia5) (x2_is_sc (2) M5)) _ (by decide +kernel)) (by push_cast; ring)
  have Ib5 : Is θ n (b5) ⟨[[], [], [], [], [], [34729/8064], [-3418889/199584, 212378941/13305600]], 3207/50⟩ := x2_is_eq Ib5' hb5
  have M4 : Is θ n (cos (1 * (2 * β)) * b5) ⟨[[], [], [], [], [], [0, 34729/8064], [441590341/26611200, -3418889/199584, -2404637/3801600]], 3491/25⟩ := x2_is_to (x2_is_mul hn C'1 Ib5) _ (by decide +kernel)
  have Ib4' : Is θ n (8 * a4 + 2 * (cos (1 * (2 * β)) * b5) - b6) ⟨[[], [], [], [], [49561/20160], [-179/21, 34729/4032], [2593351391/79833600, -3418889/99792, -2404637/1900800]], 6982/25⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (8) Ia4) (x2_is_sc (2) M4)) (x2_is_sc (-1) Ib6)) _ (by decide +kernel)) (by push_cast; ring)
  have Ib4 : Is θ n (b4) ⟨[[], [], [], [], [49561/20160], [-179/21, 34729/4032], [2593351391/79833600, -3418889/99792, -2404637/1900800]], 6982/25⟩ := x2_is_eq Ib4' hb4
  have M3 : Is θ n (cos (1 * (2 * β)) * b4) ⟨[[], [], [], [], [0, 49561/20160], [5903/640, -179/21, -24599/40320], [-17871059/498960, 179347321/5702400, 388307/249480, -6168619/26611200]], 38733/100⟩ := x2_is_to (x2_is_mul hn C'1 Ib4) _ (by decide +kernel)
  have Ib3' : Is θ n (6 * a3 + 2 * (cos (1 * (2 * β)) * b4) - b5) ⟨[[], [], [], [61/40], [-309/70, 49561/10080], [352841/20160, -358/21, -24599/20160], [-12214723/249480, 1873725671/39916800, 388307/124740, -6168619/13305600]], 4194/5⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (6) Ia3) (x2_is_sc (2) M3)) (x2_is_sc (-1) Ib5)) _ (by decide +kernel)) (by push_cast; ring)
  have Ib3 : Is θ n (b3) ⟨[[], [], [], [61/40], [-309/70, 49561/10080], [352841/20160, -358/21, -24599/20160], [-12214723/249480, 1873725671/39916800, 388307/124740, -6168619/13305600]], 4194/5⟩ := x2_is_eq Ib3' hb3
  have M2 : Is θ n (cos (1 * (2 * β)) * b3) ⟨[[], [], [], [0, 61/40], [111049/20160, -309/70, -11927/20160], [-1543/84, 217957/13440, 37/28, 871/13440], [576779873/11404800, -230744509/4989600, -6927509/1596672, 1982329/4989600, 2150663/8870400]], 49269/50⟩ := x2_is_to (x2_is_mul hn C'1 Ib3) _ (by decide +kernel)
  have Ib2' : Is θ n (4 * a2 + 2 * (cos (1 * (2 * β)) * b3) - b4) ⟨[[], [], [13/12], [-12/5, 61/20], [203729/20160, -309/35, -11927/10080], [-16651/630, 240113/10080, 37/14, 871/6720], [2577150193/39916800, -36318071/623700, -295878073/39916800, 1982329/2494800, 2150663/4435200]], 56251/25⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (4) Ia2) (x2_is_sc (2) M2)) (x2_is_sc (-1) Ib4)) _ (by decide +kernel)) (by push_cast; ring)
  have Ib2 : Is θ n (b2) ⟨[[], [], [13/12], [-12/5, 61/20], [203729/20160, -309/35, -11927/10080], [-16651/630, 240113/10080, 37/14, 871/6720], [2577150193/39916800, -36318071/623700, -295878073/39916800, 1982329/2494800, 2150663/4435200]], 56251/25⟩ := x2_is_eq Ib2' hb2
  have M1 : Is θ n (cos (1 * (2 * β)) * b2) ⟨[[], [], [0, 13/12], [443/120, -12/5, -77/120], [-626/63, 17321/2016, 349/315, 1333/4032], [547273/20160, -14839/630, -125093/40320, -7/30, -755/8064], [-80221997/1247400, 4590573193/79833600, 4545763/623700, 261857/1140480, -1029013/2494800, -2549003/26611200]], 122379/50⟩ := x2_is_to (x2_is_mul hn C'1 Ib2) _ (by decide +kernel)
  have Ib1' : Is θ n (2 * a1 + 2 * (cos (1 * (2 * β)) * b2) - b3) ⟨[[], [1], [-4/3, 13/6], [389/60, -24/5, -77/60], [-4726/315, 123649/10080, 698/315, 1333/2016], [144785/4032, -9469/315, -5583/1120, -7/15, -755/4032], [-98849573/1247400, 1358423761/19958400, 7149991/623700, 36835847/39916800, -1029013/1247400, -2549003/13305600]], 143349/25⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (2) Ia1) (x2_is_sc (2) M1)) (x2_is_sc (-1) Ib3)) _ (by decide +kernel)) (by push_cast; ring)
  have Ib1 : Is θ n (b1) ⟨[[], [1], [-4/3, 13/6], [389/60, -24/5, -77/60], [-4726/315, 123649/10080, 698/315, 1333/2016], [144785/4032, -9469/315, -5583/1120, -7/15, -755/4032], [-98849573/1247400, 1358423761/19958400, 7149991/623700, 36835847/39916800, -1029013/1247400, -2549003/13305600]], 143349/25⟩ := x2_is_eq Ib1' hb1
  have M0 : Is θ n (cos (1 * (2 * β)) * b1) ⟨[[], [0, 1], [37/12, -4/3, -11/12], [-86/15, 521/120, 14/15, 103/120], [308449/20160, -849/70, -15707/10080, -83/126, -1823/2240], [-44551/1260, 20201/672, 197/45, -4121/40320, 571/1260, 31373/40320], [3170868241/39916800, -21315733/311850, -882071831/79833600, 189293/4989600, 6582421/5702400, -1451981/4989600, -265537/354816]], 600593/100⟩ := x2_is_to (x2_is_mul hn C'1 Ib1) _ (by decide +kernel)
  have Ika : Is θ n (1 + (cos (1 * (2 * β)) * b1 - b2)) ⟨[[1], [0, 1], [2, -4/3, -11/12], [-10/3, 31/24, 14/15, 103/120], [187/36, -33/10, -3/8, -83/126, -1823/2240], [-1607/180, 4493/720, 1093/630, -9347/40320, 571/1260, 31373/40320], [26773/1800, -38263/3780, -1759489/483840, -7627/10080, 121459/181440, -1451981/4989600, -265537/354816]], 825597/100⟩ := x2_is_eq (x2_is_to (x2_is_add (x2_is_add (x2_is_sc (1) I1) (x2_is_sc (1) M0)) (x2_is_sc (-1) Ib2)) _ (by decide +kernel)) (by push_cast; ring)
  have IA : Is θ n (1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) ⟨[[1], [0], [1/4], [0], [1/64], [0], [1/256]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have W1 : Is θ n (_) ⟨[[1], [0, -3], [0, 0, 15/4], [0, 9/8, 0, -35/8], [0, 0, -15/8, 0, 315/64], [0, -3/16, 0, 315/128, 0, -693/128], [0, 0, 135/512, 0, -189/64, 0, 3003/512]], 213858/25⟩ := x2_is_to (x2_is_mul hn Ika Isl) _ (by decide +kernel)
  have W2 : Is θ n (_) ⟨[[1], [0, -3], [1/4, 0, 15/4], [0, 3/8, 0, -35/8], [1/64, 0, -15/16, 0, 315/64], [0, 3/64, 0, 175/128, 0, -693/128], [1/256, 0, -75/512, 0, -441/256, 0, 3003/512]], 213907/25⟩ := x2_is_to (x2_is_mul hn IA W1) _ (by decide +kernel)
  have W3 : Is θ n (_) ⟨[[1], [0, -6], [5, 0, 12], [0, -12, 0, -20], [6, 0, 12, 0, 30], [0, -12, 0, -10, 0, -42], [6, 0, 12, 0, 6, 0, 56]], 865187/50⟩ := x2_is_to (x2_is_mul hn W2 W2) _ (by decide +kernel)
  have D2 : Is θ n (_) ⟨[[1], [0, 4], [4, 0, 2], [0, 4], [1]], 0⟩ := x2_is_to (x2_is_mul hn ID ID) _ (by decide +kernel)
  have D3 : Is θ n (_) ⟨[[1], [0, 6], [9, 0, 6], [0, 18, 0, 2], [9, 0, 6], [0, 6], [1]], 0⟩ := x2_is_to (x2_is_mul hn D2 ID) _ (by decide +kernel)
  have W4 : Is θ n (_) ⟨[[1], [0, 0], [-4, 0, 0], [0, 0, 0, 0], [6, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [-4, 0, 0, 0, 0, 0, 0]], 440234/25⟩ := x2_is_to (x2_is_mul hn W3 D3) _ (by decide +kernel)
  have Io4' : Is θ n (1 - 4 * n ^ 2 + 6 * n ^ 4 - 4 * n ^ 6) ⟨[[1], [], [-4], [], [6], [], [-4]], 0⟩ := x2_is_lit (by simp only [evN, evC, zero_mul, cos_zero]; push_cast; ring)
  have Io4 : Is θ n ((1 - n ^ 2) ^ 4) ⟨[[1], [], [-4], [], [6], [], [-4]], 1⟩ := x2_is_to (x2_is_err 1 Io4' b8) _ (by decide +kernel)
  have C2 := x2_is_small (x2_is_add W4 (x2_is_sc (-1) Io4)) (17611) (by decide +kernel)
  have e : ∀ x : ℝ, 2 * x * φ = x * θ := fun x => by rw [hθ]; ring
  have e' : ∀ x : ℝ, 2 * x * β = x * (2 * β) := fun x => by ring
  have qβ : cos β / cos φ = cos δ + -(tan φ * sin δ) := by
    rw [show β = φ + δ by rw [hδ]; ring, cos_add, tan_eq_sin_div_cos]; field_simp; ring
  rw [← hθ, qβ]
  push_cast at C1 C2
  have sS : (1 + (0 + f1 * (cos (2 * (0 + 1) * φ) * (2 * (0 + 1))) + f2 * (cos (2 * (1 + 1) * φ) * (2 * (1 + 1))) + f3 * (cos (2 * (2 + 1) * φ) * (2 * (2 + 1))) + f4 * (cos (2 * (3 + 1) * φ) * (2 * (3 + 1))) + f5 * (cos (2 * (4 + 1) * φ) * (2 * (4 + 1))) + f6 * (cos (2 * (5 + 1) * φ) * (2 * (5 + 1))))) = (1 + (2 * (f1 * cos (1 * θ)) + 4 * (f2 * cos (2 * θ)) + 6 * (f3 * cos (3 * θ)) + 8 * (f4 * cos (4 * θ)) + 10 * (f5 * cos (5 * θ)) + 12 * (f6 * cos (6 * θ)))) := by
    simp only [e, one_mul, zero_add]
    norm_num
    ring
  have sK : (1 + (0 + a1 * (cos (2 * (0 + 1) * β) * (2 * (0 + 1))) + a2 * (cos (2 * (1 + 1) * β) * (2 * (1 + 1))) + a3 * (cos (2 * (2 + 1) * β) * (2 * (2 + 1))) + a4 * (cos (2 * (3 + 1) * β) * (2 * (3 + 1))) + a5 * (cos (2 * (4 + 1) * β) * (2 * (4 + 1))) + a6 * (cos (2 * (5 + 1) * β) * (2 * (5 + 1))))) = 1 + (cos (1 * (2 * β)) * b1 - b2) := by
    rw [cl]
    simp only [e', one_mul, zero_add]
    norm_num
    ring
  rw [sS, sK]
  have C3 := x2_is_one hn Ika (by decide +kernel)
  generalize (1 + (2 * (f1 * cos (1 * θ)) + 4 * (f2 * cos (2 * θ)) + 6 * (f3 * cos (3 * θ)) + 8 * (f4 * cos (4 * θ)) + 10 * (f5 * cos (5 * θ)) + 12 * (f6 * cos (6 * θ)))) = s at C1 C2 ⊢
  generalize 1 + (cos (1 * (2 * β)) * b1 - b2) = κ at C2 C3 ⊢
  generalize cos δ + -(tan φ * sin δ) = K at C1 ⊢
  refine ⟨?_, ?_, C3⟩
  · refine le_trans (le_of_eq ?_) C1
    congr 1
    ring
  · refine le_trans (le_of_eq ?_) C2
    congr 1
    ring

theorem x2_disc {n : ℝ} (hn : |n| ≤ 1 / 500) (x : ℝ) : 99 / 100 ≤ 1 + 2 * n * cos x + n ^ 2 := by
  have a : |n * cos x| ≤ 1 / 500 * 1 := by rw [abs_mul]; gcongr; exact abs_cos_le_one x
  linarith [(abs_le.mp a).1, sq_nonneg n]

/-- The lengths on the ground by the third flattening. -/
theorem x2_ground {e n phi : ℝ} (hn : |n| ≤ 1 / 500) (he : e ^ 2 * (1 + n) ^ 2 = 4 * n) :
    0 < 1 + 2 * n * cos (2 * phi) + n ^ 2 ∧
    par e phi = cos phi * (1 + n) / √(1 + 2 * n * cos (2 * phi) + n ^ 2) ∧
    mer e phi = (1 - n) ^ 2 * (1 + n) / √(1 + 2 * n * cos (2 * phi) + n ^ 2) ^ 3 := by
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  have p : 0 < 1 + n := by linarith
  have q : 0 < 1 - n := by linarith
  have w : 1 - e ^ 2 * sin phi ^ 2 = (1 + 2 * n * cos (2 * phi) + n ^ 2) / (1 + n) ^ 2 := by
    rw [eq_div_iff (by positivity), cos_two_mul]
    linear_combination -(sin phi ^ 2) * he - 4 * n * (sin_sq_add_cos_sq phi)
  have v : 1 - e ^ 2 = (1 - n) ^ 2 / (1 + n) ^ 2 := by
    rw [eq_div_iff (by positivity)]
    linear_combination -he
  have D : 0 < 1 + 2 * n * cos (2 * phi) + n ^ 2 := by
    linarith [x2_disc hn (2 * phi)]
  have s := sqrt_pos.mpr D
  unfold par mer
  rw [w, v, sqrt_div' _ (by positivity), sqrt_sq p.le]
  refine ⟨D, ?_, ?_⟩
  · field_simp
  · field_simp

/-- What the two series give on the scales, `N = |n|⁷`. -/
theorem x2_scale_alg {n k0 κ S C c D R N K d q : ℝ} (hn : |n| ≤ 1 / 500) (hk : 0 < k0) (S0 : 0 < S) (S1 : 19 / 20 ≤ S)
    (hc : 0 < c) (hC : 0 < C) (D1 : 99 / 100 ≤ D) (R0 : 0 < R) (R2 : R ^ 2 = D) (hκ : 0 < κ) (hq : 0 < q) (N0 : 0 ≤ N)
    (N1 : N ≤ 1 / 78125000) (c1 : |S * D - (1 - n) ^ 2 * (C / c)| ≤ 436 * N)
    (c2 : |(q * (κ * S)) ^ 2 * D ^ 3 - (1 - n ^ 2) ^ 4| ≤ 17611 * N)
    (hd : d = S / C * (c * (1 + n) / R) / ((1 - n) ^ 2 * (1 + n) / R ^ 3) - 1)
    (hK : K = k0 * (q / (1 + n)) * κ * (C / (c * (1 + n) / R))) :
    |d| ≤ 470 * N ∧ |K - k0| ≤ 10000 * k0 * N ∧ |K * (1 + d) - k0| ≤ 10000 * k0 * N := by
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  have p : 0 < 1 + n := by linarith
  have p' : 0 < 1 - n := by linarith
  have n3 : n ^ 2 ≤ 1 / 250000 := by
    calc n ^ 2 = |n| ^ 2 := (sq_abs n).symm
      _ ≤ (1 / 500) ^ 2 := by gcongr
      _ = _ := by norm_num
  have z0 : 249999 / 250000 ≤ 1 - n ^ 2 := by linarith
  have z1 : 0 < 1 - n ^ 2 := by linarith
  have w2 : 9999 / 10000 ≤ (1 - n ^ 2) ^ 4 := by
    calc (9999 / 10000 : ℝ) ≤ (249999 / 250000) ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - n) ^ 2 * (C / c) := ⟨_, rfl⟩
  have d1 : d * G = S * D - G := by
    rw [hd, hG, ← R2]; field_simp
  rw [← hG] at c1
  have q1 : 47 / 50 * (99 / 100) ≤ G := by
    have a := (abs_le.mp c1).2
    have b : 19 / 20 * (99 / 100) ≤ S * D := by gcongr
    linarith
  have q2 : 93 / 100 ≤ G := by linarith
  have dB : |d| ≤ 470 * N := by
    rw [← d1, abs_mul, abs_of_pos (by linarith : 0 < G)] at c1
    have := mul_le_mul_of_nonneg_left q2 (abs_nonneg d)
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = q * (κ * S) * R ^ 3 / (1 - n ^ 2) ^ 2 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have z : (1 - n ^ 2) ^ 2 ≠ 0 := by positivity
  have mm := (eq_div_iff z).mp hm
  have m1 : (m ^ 2 - 1) * (1 - n ^ 2) ^ 4 = (q * (κ * S)) ^ 2 * D ^ 3 - (1 - n ^ 2) ^ 4 := by
    rw [← R2]
    linear_combination (m * (1 - n ^ 2) ^ 2 + q * (κ * S) * R ^ 3) * mm
  have mB : |m - 1| ≤ 9000 * N := by
    rw [← m1, abs_mul, abs_of_pos (by linarith : 0 < (1 - n ^ 2) ^ 4)] at c2
    have a0 := mul_le_mul_of_nonneg_left w2 (abs_nonneg (m ^ 2 - 1))
    have a1 : |m ^ 2 - 1| ≤ 17700 * N := by linarith
    have a2 : |m ^ 2 - 1| = |m - 1| * (m + 1) := by
      rw [show m ^ 2 - 1 = (m - 1) * (m + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < m + 1)]
    have a3 : 99 / 100 ≤ m := by
      by_contra h
      push Not at h
      have a4 := (abs_le.mp a1).1
      have a5 := mul_le_mul h.le h.le m0.le (by norm_num : (0 : ℝ) ≤ 99 / 100)
      linarith
    rw [a2] at a1
    have := mul_le_mul_of_nonneg_left (show 199 / 100 ≤ m + 1 by linarith) (abs_nonneg (m - 1))
    linarith
  have Km : K * (1 + d) = k0 * m := by
    have : (1 - n ^ 2) = (1 - n) * (1 + n) := by ring
    rw [hK, hd, hm, this]; field_simp; ring
  have d2 := abs_le.mp dB
  have d3 : 0 < 1 + d := by linarith [d2.1]
  refine ⟨dB, ?_, ?_⟩
  · have e1 : K - k0 = k0 * ((m - 1) - d) / (1 + d) := by
      rw [eq_div_iff d3.ne']; linear_combination Km
    rw [e1, abs_div, abs_of_pos d3, div_le_iff₀ d3, abs_mul, abs_of_pos hk]
    have e2 : |m - 1 - d| ≤ 9470 * N := (abs_sub _ _).trans (by linarith)
    have e3 : 9470 * N ≤ 10000 * N * (1 + d) := by
      have := mul_le_mul_of_nonneg_left (show 99 / 100 ≤ 1 + d by linarith [d2.1]) N0
      linarith
    calc k0 * |m - 1 - d| ≤ k0 * (10000 * N * (1 + d)) := mul_le_mul_of_nonneg_left (e2.trans e3) hk.le
      _ = _ := by ring
  · rw [Km, show k0 * m - k0 = k0 * (m - 1) by ring, abs_mul, abs_of_pos hk]
    calc k0 * |m - 1| ≤ k0 * (10000 * N) := by gcongr; linarith
      _ = _ := by ring

/-- **True scale on the central meridian of `tmerc` and `utm`, and conformality to the seventh power of the third
flattening.** On the ellipsoid of eccentricity `e` and third flattening `n ≤ 1/500`, with the tables the program builds, at
any latitude under 90 degrees: the map `(kx, ky)` is conformal up to a ratio `1 + d` of its two scales with
`|d| ≤ 500 n⁷` (`2e-17` for the Earth) at every longitude under 90 degrees where the series does not fold, and on the
central meridian its scales along the parallel and along the meridian are both `k0` to `10000 k0 n⁷` (`4e-16 k0`). -/
theorem x2_tmerc_scale (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 e n phi : ℝ) (o : Tmerc ℝ)
    (ho : o = Tmerc.from_radians ell lam0 phi0 k0 x0 y0) (hk : 0 < k0) (hn : n = ell.n') (hn2 : |n| ≤ 1 / 500)
    (h0 : 0 ≤ e) (h1 : e < 1) (he : e ^ 2 * (1 + n) ^ 2 = 4 * n) (hp : |phi| < π / 2) :
    ∃ d, |d| ≤ 500 * |n| ^ 7 ∧
      (∀ lam, 0 < cos lam → 1 + series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) ≠ 0 → ∃ k, 0 < k ∧
        ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (par e phi) (mer e phi) lam phi k d) ∧
      ∃ k, |k - k0| ≤ 10000 * k0 * |n| ^ 7 ∧ |k * (1 + d) - k0| ≤ 10000 * k0 * |n| ^ 7 ∧
        ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (par e phi) (mer e phi) 0 phi k d := by
  obtain ⟨t1, t2, -, -⟩ := x2_tables hn2 (f := o.cbg) (a := o.gtu) (by rw [ho, hn]; rfl) (by rw [ho, hn]; rfl)
  have hf : o.cbg.size ≤ Rs.loopFuel := by rw [t1]; simp [Rs.loopFuel]
  obtain ⟨n1, n2⟩ := abs_le.mp hn2
  have p : 0 < 1 + n := by linarith
  have q : 0 < 1 - n := by linarith
  have qn : o.qn = k0 * ((1 + n ^ 2 / 4 + n ^ 4 / 64 + n ^ 6 / 256) / (1 + n)) := by
    rw [← x2_rectifying_radius_eq, ho, hn]; rfl
  have hq : 0 < o.qn := by rw [qn]; positivity
  obtain ⟨b1, b2, b3⟩ := x2_gentle hf t2 hp
  obtain ⟨c1, c2, hκ⟩ := x2_seventh hn2 hp (f := o.cbg) (a := o.gtu) (by rw [ho, hn]; rfl) (by rw [ho, hn]; rfl) rfl
  obtain ⟨D0, eP, eM⟩ := x2_ground (phi := phi) hn2 he
  obtain ⟨P, M, -⟩ := x2_par_mer h0 h1 hp
  have kr := fun lam (hl : 0 < cos lam) => x2_krueger_conformal o hq hf e lam phi _ h0 h1 hp rfl b1
    (by linarith [(abs_le.mp b2).1]) (Or.inl hl)
  have g0 : gauss 0 (auxlat_convert phi o.cbg) = ((auxlat_convert phi o.cbg : ℝ) : ℂ) := by
    have b := abs_lt.mp b1
    have a := Complex.arg_mul_cos_add_sin_mul_I one_pos (show auxlat_convert phi o.cbg ∈ Set.Ioc (-π) π from
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    unfold gauss
    rw [cos_zero, sin_zero, mul_one, mul_zero, artanh_zero]
    refine Complex.ext ?_ rfl
    simp only [Complex.ofReal_re]
    rw [Complex.ofReal_one, one_mul] at a
    rw [Complex.mk_eq_add_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, a]
  have s0 : 1 + series' o.gtu (gauss 0 (auxlat_convert phi o.cbg)) =
      ((1 + ∑ k ∈ Finset.range 6, Rs.idx o.gtu k * (cos (2 * (k + 1) * auxlat_convert phi o.cbg) * (2 * (k + 1))) : ℝ) :
        ℂ) := by
    rw [g0]; unfold series'; push_cast; rfl
  have cβ := cos_pos' b1
  have cφ := cos_pos' hp
  have kr0 := kr 0 (by simp)
  rw [s0] at kr0
  have nz : |n| ^ 7 ≤ (1 / 500) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hn2 7
  norm_num at nz
  have nz0 : 0 ≤ |n| ^ 7 := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = |n| ^ 7 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = slope o.cbg phi / cos (auxlat_convert phi o.cbg) * par e phi / mer e phi - 1 := ⟨_, rfl⟩
  rw [← hN] at c1 c2 nz nz0 ⊢
  simp only [← hd] at kr kr0
  have hs1 : 19 / 20 ≤ slope o.cbg phi := by linarith [(abs_le.mp b2).1]
  have D1 : 99 / 100 ≤ 1 + 2 * n * cos (2 * phi) + n ^ 2 := by
    exact x2_disc hn2 (2 * phi)
  have Kpos : ∀ lam, 1 + series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) ≠ 0 →
      (cos (auxlat_convert phi o.cbg) * sin lam) ^ 2 < 1 → 0 < o.qn *
        ‖1 + series' o.gtu (gauss lam (auxlat_convert phi o.cbg))‖ * (cos (auxlat_convert phi o.cbg) /
        (par e phi * √(1 - (cos (auxlat_convert phi o.cbg) * sin lam) ^ 2))) := by
    intro lam a b
    have := norm_pos_iff.mpr a
    have := sqrt_pos.mpr (show 0 < 1 - (cos (auxlat_convert phi o.cbg) * sin lam) ^ 2 by linarith)
    positivity
  rw [sin_zero, mul_zero] at kr0
  generalize (1 + ∑ k ∈ Finset.range 6, Rs.idx o.gtu k *
    (cos (2 * (k + 1) * auxlat_convert phi o.cbg) * (2 * (k + 1))) : ℝ) = κ at c2 kr0 s0 hκ
  obtain ⟨-, kr0⟩ := kr0 (Complex.ofReal_ne_zero.mpr hκ.ne')
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, zero_pow two_ne_zero, sub_zero, sqrt_one, mul_one] at kr0
  obtain ⟨K, hK⟩ : ∃ K, K = o.qn * κ * (cos (auxlat_convert phi o.cbg) / par e phi) := ⟨_, rfl⟩
  rw [← hK] at kr0
  have R0 := sqrt_pos.mpr D0
  have R2 := sq_sqrt D0.le
  rw [eP, eM] at hd
  rw [eP, qn] at hK
  obtain ⟨r1, r2, r3⟩ := x2_scale_alg hn2 hk (by linarith) hs1 cφ cβ D1 R0 R2 hκ (by positivity) nz0 (by linarith) c1 c2 hd hK
  refine ⟨d, r1.trans (by linarith), fun lam hl ne => ?_, K, r2, r3, kr0⟩
  obtain ⟨a, b⟩ := kr lam hl ne
  exact ⟨_, Kpos lam ne a, b⟩

/-- **`tmerc` and `utm` on the Earth, whole statement.** Third flattening `|n| ≤ 1/500`, `e` the eccentricity of the same
ellipsoid, any latitude under 90 degrees, up to 78 degrees from the central meridian: the kernel answers, within
`1e-19 qn` in the easting (`qn`: `k0` times the radius of the rectifying sphere) and exactly in the northing, the point of a map that keeps angles and orientation and has one scale to
`500 |n|⁷` of it (`2e-17` for the Earth). -/
theorem x2_utm (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 e n lam phi : ℝ) (o : Tmerc ℝ)
    (ho : o = Tmerc.from_radians ell lam0 phi0 k0 x0 y0) (hk : 0 < k0) (hn : n = ell.n') (hn2 : |n| ≤ 1 / 500)
    (h0 : 0 ≤ e) (h1 : e < 1) (he : e ^ 2 * (1 + n) ^ 2 = 4 * n) (hl : |lam| ≤ 78 * (π / 180)) (hp : |phi| < π / 2) :
    (∃ x, |x - kx o lam phi| ≤ o.qn * (1 / 10000000000000000000) ∧ Tmerc.fwd_unit o lam phi = .ok (x, ky o lam phi)) ∧
    ∃ k d, 0 < k ∧ |d| ≤ 500 * |n| ^ 7 ∧
      ConformalAt (fun l p => (.ok (kx o l p, ky o l p) : Except Unit (ℝ × ℝ))) (par e phi) (mer e phi) lam phi k d := by
  refine ⟨(x2_tmerc_earth ell lam0 phi0 k0 x0 y0 e lam phi o ho hk (hn ▸ hn2) h0 h1 hl hp).1, ?_⟩
  obtain ⟨d, hd, wide, -⟩ := x2_tmerc_scale ell lam0 phi0 k0 x0 y0 e n phi o ho hk hn hn2 h0 h1 he hp
  have hcl : 0 < cos lam := by
    have := abs_le.mp hl
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨-, -, -, t4⟩ := x2_tables hn2 (f := o.cbg) (a := o.gtu) (by rw [ho, hn]; rfl) (by rw [ho, hn]; rfl)
  have m2 := (x2_series_small o.gtu _ (x2_far (β := auxlat_convert phi o.cbg) hl).2).2
  have ne : 1 + series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) ≠ 0 := by
    intro h
    rw [show series' o.gtu (gauss lam (auxlat_convert phi o.cbg)) = -1 by linear_combination h, norm_neg, norm_one] at m2
    linarith
  obtain ⟨k, k1, k2⟩ := wide lam hcl ne
  exact ⟨k, d, k1, hd, k2⟩

end ProjModel.X2Tmerc
