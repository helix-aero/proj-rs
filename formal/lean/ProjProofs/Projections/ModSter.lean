import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.mod_ster.s01

/-! # `mod_ster`: the modified stereographic projections (`alsk`, `gs50`, `gs48`, `lee_os`, `mil_os`) -/

namespace ProjModel.Gen.projections.mod_ster

open Real LemmasB

/-- The complex number of a pair. -/
noncomputable def toC (z : Complex ℝ) : ℂ := ⟨z.re, z.im⟩

/-- The value of `Σ cₖ zᵏ`, highest coefficient first. -/
noncomputable def horner (w : ℂ) (l : List (Complex ℝ)) (a : ℂ) : ℂ := l.foldl (fun a c => toC c + w * a) a

/-- `zpoly1` is Horner's scheme on complex numbers, times `z`. -/
theorem zpoly1_eq (z : Complex ℝ) (coeff : Array (Complex ℝ)) :
    toC (zpoly1 z coeff) = toC z * horner (toC z) (Rs.slice coeff.reverse 1 (Int.ofNat coeff.reverse.size)).toList
      (toC (Rs.idx coeff ((Int.ofNat coeff.size) - 1))) := by
  have key : ∀ (l : List (Complex ℝ)) (a : Complex ℝ),
      toC (forIn (m := Id) l a fun term a => ForInStep.yield
        ({ re := term.re + z.re * a.re - z.im * a.im, im := term.im + z.re * a.im + z.im * a.re } : Complex ℝ)) =
      horner (toC z) l (toC a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons t l ih =>
      intro a
      simp only [List.forIn_cons, bind]
      rw [ih]
      unfold horner
      rw [List.foldl_cons]
      congr 1
      apply Complex.ext <;> simp [toC] <;> ring
  unfold zpoly1
  simp only [Id.run, ← Array.forIn_toList, bind, pure]
  num_goal
  rw [← key]
  apply Complex.ext <;> simp [toC] <;> ring

/-- The polynomial of the coefficients. -/
noncomputable def poly (coeff : Array (Complex ℝ)) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range coeff.size, toC (coeff.getD k default) * w ^ (k + 1)

/-- The top `j` coefficients, by Horner's rule. -/
noncomputable def top (coeff : Array (Complex ℝ)) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | j + 1, w => toC (coeff.getD (coeff.size - 1 - j) default) + w * top coeff j w

theorem top_eq (coeff : Array (Complex ℝ)) (w : ℂ) (j : ℕ) (h : j ≤ coeff.size) :
    top coeff j w = ∑ i ∈ Finset.range j, toC (coeff.getD (coeff.size - j + i) default) * w ^ i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [top, ih (by omega), Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show coeff.size - (j + 1) + (i + 1) = coeff.size - j + i by omega]; ring
    · rw [show coeff.size - (j + 1) + 0 = coeff.size - 1 - j by omega]; ring

theorem top_full (coeff : Array (Complex ℝ)) (w : ℂ) : w * top coeff coeff.size w = poly coeff w := by
  rw [top_eq coeff w _ le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.sub_self, zero_add]; ring

/-- `zpoly1` is the polynomial `Σ cₖ zᵏ⁺¹`: a holomorphic function, so the modified projection stays conformal. -/
theorem zpoly1_poly (z : Complex ℝ) (coeff : Array (Complex ℝ)) (h : 0 < coeff.size) :
    toC (zpoly1 z coeff) = poly coeff (toC z) := by
  rw [zpoly1_eq, ← top_full]
  congr 1
  have key : ∀ j : ℕ, j < coeff.size → horner (toC z) ((coeff.toList.reverse.drop 1).take j)
      (toC (coeff.getD (coeff.size - 1) default)) = top coeff (j + 1) (toC z) := by
    intro j
    induction j with
    | zero => intro _; simp [horner, top]
    | succ j ih =>
      intro hj
      have hl : j < (coeff.toList.reverse.drop 1).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hl]
      unfold horner at ih ⊢
      rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      show _ = toC (coeff.getD (coeff.size - 1 - (j + 1)) default) + toC z * top coeff (j + 1) (toC z)
      congr 2
      rw [List.getElem_drop, List.getElem_reverse, Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      simp only [Array.length_toList]
      omega
  have e := key (coeff.size - 1) (by omega)
  rw [show coeff.size - 1 + 1 = coeff.size by omega, List.take_of_length_le (by simp)] at e
  rw [← e]
  unfold Rs.slice Rs.idx
  congr 2
  · apply Array.ext'; simp
  · congr 1
    simp only [Int.ofNat_eq_natCast]; omega

/-- `zpolyd1` returns the value and the true derivative of the polynomial (two coefficients at least, as in every table). -/
theorem zpolyd1_poly (z : Complex ℝ) (coeff : Array (Complex ℝ)) (h : 2 ≤ coeff.size) (hf : coeff.size ≤ Rs.loopFuel) :
    toC (zpolyd1 z coeff).1 = poly coeff (toC z) ∧
      HasDerivAt (poly coeff) (toC (zpolyd1 z coeff).2) (toC z) := by
  unfold zpolyd1
  simp only [Id.run, bind, pure]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  generalize hs : forIn (m := Id) (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) ((Int.ofNat coeff.size - 1, Rs.idx coeff (Int.ofNat coeff.size - 1),
    Rs.idx coeff (Int.ofNat coeff.size - 1), true) : ℤ × Complex ℝ × Complex ℝ × Bool) _ = s
  have hP : toC s.2.1 = top coeff coeff.size (toC z) ∧ HasDerivAt (top coeff coeff.size) (toC s.2.2.1) (toC z) := by
    rw [← hs]
    refine forIn_rule_id _ (fun m (s : ℤ × Complex ℝ × Complex ℝ × Bool) => ∃ j : ℕ, 1 ≤ j ∧ j ≤ coeff.size ∧
        s.1 = coeff.size - j ∧ s.1 ≤ m ∧ toC s.2.1 = top coeff j (toC z) ∧
        ((s.2.2.2 = true ∧ j = 1 ∧ s.2.2.1 = s.2.1) ∨
          (s.2.2.2 = false ∧ 2 ≤ j ∧ HasDerivAt (top coeff j) (toC s.2.2.1) (toC z))))
      (fun s => toC s.2.1 = top coeff coeff.size (toC z) ∧ HasDerivAt (top coeff coeff.size) (toC s.2.2.1) (toC z))
      ?_ ?_ ?_ _ _ ?_
    · rintro m a ⟨i, u, v, f⟩ b' ⟨j, h1, h2, h3, h4, h5, h6⟩ hv
      simp only at h3 h4 h5 h6 hv
      have next : ∀ u' : Complex ℝ, u' = ⟨(Rs.idx coeff (i - 1)).re + z.re * u.re - z.im * u.im,
          (Rs.idx coeff (i - 1)).im + z.re * u.im + z.im * u.re⟩ → i > 0 → toC u' = top coeff (j + 1) (toC z) := by
        intro u' hu hi
        show _ = toC (coeff.getD (coeff.size - 1 - j) default) + toC z * top coeff j (toC z)
        rw [← h5, hu, show coeff.getD (coeff.size - 1 - j) default = Rs.idx coeff (i - 1) by
          unfold Rs.idx; congr 1; omega]
        apply Complex.ext <;> simp [toC] <;> ring
      split at hv
      · cases hv
      rename_i hi
      split at hv
      · rename_i hf
        cases hv
        refine ⟨j + 1, by omega, by omega, by push_cast; omega, by push_cast at h4 ⊢; omega, next _ rfl (by omega), .inr ⟨rfl, ?_⟩⟩
        rcases h6 with ⟨-, rfl, hb⟩ | ⟨h6, -⟩
        · refine ⟨le_rfl, ?_⟩
          simp only
          rw [hb, h5]
          have : top coeff (1 + 1) = fun w => toC (coeff.getD (coeff.size - 1 - 1) default) + w * top coeff 1 (toC z) := by
            funext w; simp [top]
          rw [this]
          simpa using ((hasDerivAt_id (toC z)).mul_const (top coeff 1 (toC z))).const_add
            (toC (coeff.getD (coeff.size - 1 - 1) default))
        · rw [hf] at h6; cases h6
      · rename_i hf
        cases hv
        rcases h6 with ⟨h6, -⟩ | ⟨h6, h7, h8⟩
        · exact absurd h6 hf
        refine ⟨j + 1, by omega, by omega, by push_cast; omega, by push_cast at h4 ⊢; omega, next _ rfl (by omega),
          .inr ⟨h6, by omega, ?_⟩⟩
        have hd := ((hasDerivAt_id (toC z)).mul h8).const_add (toC (coeff.getD (coeff.size - 1 - j) default))
        have e : toC (⟨u.re + z.re * v.re - z.im * v.im, u.im + z.re * v.im + z.im * v.re⟩ : Complex ℝ) =
            1 * top coeff j (toC z) + id (toC z) * toC v := by
          rw [← h5]
          apply Complex.ext <;> simp [toC] <;> ring
        simp only
        rw [e]
        exact hd
    · rintro m a ⟨i, u, v, f⟩ b' ⟨j, h1, h2, h3, h4, h5, h6⟩ hv
      simp only at h3 h4 h5 h6 hv
      split at hv
      · cases hv
        obtain rfl : j = coeff.size := by omega
        rcases h6 with ⟨-, h6, -⟩ | ⟨-, -, h8⟩
        · omega
        · exact ⟨h5, h8⟩
      · split at hv <;> cases hv
    · rintro ⟨i, u, v, f⟩ ⟨j, h1, h2, h3, h4, h5, h6⟩
      simp only at h3 h4 h5 h6 ⊢
      obtain rfl : j = coeff.size := by push_cast at h4; omega
      rcases h6 with ⟨-, h6, -⟩ | ⟨-, -, h8⟩
      · omega
      · exact ⟨h5, h8⟩
    · refine ⟨1, le_rfl, by omega, by simp, ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · simp only [List.length_range', Rs.loopFuel, Int.ofNat_eq_natCast] at *
        omega
      · simp only [top, mul_zero, add_zero, Rs.idx]
        congr 2
        simp only [Int.ofNat_eq_natCast]; omega
  clear hs
  obtain ⟨ha, hb⟩ := hP
  constructor
  · rw [← top_full, ← ha]
    apply Complex.ext <;> simp [toC] <;> ring
  · have hp : poly coeff = fun w => w * top coeff coeff.size w := by funext w; rw [top_full]
    rw [hp]
    have hd := (hasDerivAt_id (toC z)).mul hb
    rw [← ha] at hd
    refine HasDerivAt.congr_deriv hd ?_
    apply Complex.ext <;> simp [toC] <;> ring

/-- The real pair the inverse adds is Newton's step `-(f(z) - w) / f'(z)`, on complex numbers. -/
theorem newton_step (v d : Complex ℝ) (h : d.re * d.re + d.im * d.im ≠ 0) :
    toC ⟨-(v.re * d.re + v.im * d.im) / (d.re * d.re + d.im * d.im),
      -(v.im * d.re - v.re * d.im) / (d.re * d.re + d.im * d.im)⟩ = -toC v / toC d := by
  have hd : toC d ≠ 0 := by
    intro h0
    apply h
    have a := congrArg _root_.Complex.re h0
    have b := congrArg _root_.Complex.im h0
    simp only [toC, _root_.Complex.zero_re, _root_.Complex.zero_im] at a b
    rw [a, b]; ring
  rw [eq_div_iff hd]
  generalize hD : d.re * d.re + d.im * d.im = D at h
  apply Complex.ext <;> simp only [toC, _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.neg_re,
    _root_.Complex.neg_im] <;> field_simp <;> rw [← hD] <;> ring

/-- The true latitude is a fixed point of the inverse's iteration on the conformal latitude: at `φ`, with
`χ = conformal φ`, the step is zero. -/
theorem conformal_fixed {phi e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hp : |phi| < π / 2) :
    conformal_inverse_step (conformal phi e) phi (e * sin phi) e = 0 := by
  have hm := abs_lt.mp hp
  have hes : |e * sin phi| < 1 := by
    rw [abs_mul, abs_of_nonneg he0]
    calc e * |sin phi| ≤ e * 1 := by gcongr; exact abs_sin_le_one _
      _ < 1 := by linarith
  have hb := abs_lt.mp hes
  have p1 : 0 < 1 - e * sin phi := by linarith
  have p2 : 0 < 1 + e * sin phi := by linarith
  unfold conformal_inverse_step conformal
  num_goal
  have hr : ((1 - e * sin phi) / (1 + e * sin phi)) ^ (1 / 2 * e) * ((1 + e * sin phi) / (1 - e * sin phi)) ^ (1 / 2 * e) = 1 := by
    rw [← mul_rpow (by positivity) (by positivity)]
    rw [show (1 - e * sin phi) / (1 + e * sin phi) * ((1 + e * sin phi) / (1 - e * sin phi)) = 1 by field_simp, one_rpow]
  set A := ((1 - e * sin phi) / (1 + e * sin phi)) ^ (1 / 2 * e)
  set B := ((1 + e * sin phi) / (1 - e * sin phi)) ^ (1 / 2 * e)
  rw [show (π / 2 + (2 * arctan (tan ((π / 2 + phi) * (1 / 2)) * A) - π / 2)) * (1 / 2) =
    arctan (tan ((π / 2 + phi) * (1 / 2)) * A) by ring, tan_arctan, mul_assoc, hr, mul_one,
    arctan_tan (by linarith) (by linarith)]
  ring

/-- `aasin` answers inside `[-1, 1]` and a rounding beyond, never further; the answer is the arcsine. -/
theorem aasin_spec (v r : ℝ) (ok : aasin v = .ok r) : |v| ≤ ONE_TOL ∧ r = arcsin v := by
  have h1 : (1 : ℝ) < ONE_TOL := by show (1 : ℝ) < 1.00000000000001; norm_num
  unfold aasin at ok
  num_at ok
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h] at ok
    by_cases hv : ONE_TOL < |v|
    · rw [ite_eq_left hv] at ok
      cases ok
    · rw [ite_eq_right hv] at ok
      refine ⟨not_lt.mp hv, ?_⟩
      by_cases h0 : v < 0
      · rw [abs_of_neg h0] at h
        simp only [ite_eq_left h0, Except.ok.injEq] at ok
        rw [← ok, arcsin_of_le_neg_one (by linarith)]
      · rw [abs_of_nonneg (not_lt.mp h0)] at h
        simp only [ite_eq_right h0, Except.ok.injEq] at ok
        rw [← ok, arcsin_of_one_le h]
  · rw [ite_eq_right h] at ok
    simp only [Except.ok.injEq] at ok
    exact ⟨(not_le.mp h).le.trans h1.le, ok.symm⟩

end ProjModel.Gen.projections.mod_ster
