import ProjProofs.LemmasA
import ProjModel.Gen.projections.patterson.s01

/-! # `patterson` -/

namespace ProjModel.Gen.projections.patterson

open Real ProjModel.LotA

theorem Patterson.odd (self : Patterson) (lam phi x y : ℝ) (h : Patterson.forward self lam phi = .ok (x, y)) :
    Patterson.forward self (-lam) (-phi) = .ok (-x, -y) := by
  simp only [Patterson.forward, Except.ok.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  constructor <;> ring

/-- The ordinate, its slope and its curvature. -/
noncomputable def F (t : ℝ) : ℝ := t * (K1 + t * t * (t * t) * (K2 + t * t * (K3 + K4 * (t * t))))
noncomputable def F' (t : ℝ) : ℝ := C1 + t * t * (t * t) * (C2 + t * t * (C3 + C4 * (t * t)))
noncomputable def F'' (t : ℝ) : ℝ := 4.637 * t ^ 3 - 6.08958 * t ^ 5 + 1.73232 * t ^ 7

theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (F' t) t := by
  have : F = fun t : ℝ => 1.0148 * t + 0.23185 * t ^ 5 - 0.14499 * t ^ 7 + 0.02406 * t ^ 9 := by
    funext t; unfold F K1 K2 K3 K4; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_id t).const_mul 1.0148).add ((hasDerivAt_pow 5 t).const_mul 0.23185)).sub
    ((hasDerivAt_pow 7 t).const_mul 0.14499) |>.add ((hasDerivAt_pow 9 t).const_mul 0.02406)).congr_deriv ?_
  unfold F' C1 C2 C3 C4 K1 K2 K3 K4; norm_num; ring

theorem hasDerivAt_F' (t : ℝ) : HasDerivAt F' (F'' t) t := by
  have : F' = fun t : ℝ => 1.0148 + 1.15925 * t ^ 4 - 1.01493 * t ^ 6 + 0.21654 * t ^ 8 := by
    funext t; unfold F' C1 C2 C3 C4 K1 K2 K3 K4; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_pow 4 t).const_mul 1.15925).const_add 1.0148).sub
    ((hasDerivAt_pow 6 t).const_mul 1.01493) |>.add ((hasDerivAt_pow 8 t).const_mul 0.21654)).congr_deriv ?_
  unfold F''; norm_num; ring

theorem slope {t : ℝ} (h : |t| ≤ 1.5709) : 0.83 ≤ F' t := by
  have h1 : t ^ 2 ≤ 2.468 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  have h0 := sq_nonneg t
  have e : F' t = 1.0148 + t ^ 2 * t ^ 2 * (1.15925 - 1.01493 * t ^ 2 + 0.21654 * t ^ 2 * t ^ 2) := by
    unfold F' C1 C2 C3 C4 K1 K2 K3 K4; norm_num; ring
  rw [e]
  generalize t ^ 2 = u at *
  have h2 : -0.0301 ≤ 1.15925 - 1.01493 * u + 0.21654 * u * u := by norm_num; nlinarith [sq_nonneg (u - 2.3435)]
  have h3 : u * u ≤ 6.0911 := by norm_num at h1 ⊢; nlinarith
  norm_num at h2 h3 ⊢
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h2)]

theorem curvature {t : ℝ} (h : |t| ≤ 1.5709) : |F'' t| ≤ 120 := by
  have p : ∀ n : ℕ, |t ^ n| ≤ 1.5709 ^ n := fun n => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
  have h3 := abs_le.mp (p 3); have h5 := abs_le.mp (p 5); have h7 := abs_le.mp (p 7)
  unfold F''
  norm_num at h3 h5 h7 ⊢
  rw [abs_le]; constructor <;> linarith

/-- An answer of the inverse that is on the sphere is the right one, to `2e-20`. -/
theorem Patterson.round_trip (self : Patterson) (lam phi x y lam' phi' : ℝ) (h : |phi| ≤ π / 2)
    (ok : Patterson.forward self lam phi = .ok (x, y)) (hy : |y| ≤ MAX_Y)
    (inv : Patterson.inverse self x y = .ok (lam', phi')) (h' : |phi'| ≤ π / 2) :
    lam' = lam ∧ |phi' - phi| ≤ 2e-20 := by
  have hpi := pi_lt_d4
  have hf : Patterson.forward self lam phi = .ok (lam, F phi) := rfl
  rw [hf] at ok; cases ok
  unfold Patterson.inverse EPS11 at inv
  have hy' := abs_le.mp hy
  simp only [num_abs, pure_ok, throw_error] at inv
  rw [ite_eq_right (not_lt.mpr hy'.2), ite_eq_right (not_lt.mpr hy'.1)] at inv
  generalize hm : (forIn (Rs.rangeI 0 100) _ _ : Except Gen.engine.TransformError _) = m at inv
  match m with
  | .error e => cases inv
  | .ok (r, false) => cases inv
  | .ok (r, true) =>
    cases inv
    obtain ⟨z, -, e, hz⟩ := flag_loop (Rs.rangeI 0 100) (fun z => (F z - F phi) / F' z) (tol := 1.0e-11)
      (fun a s => rfl) hm rfl (I := Set.univ) trivial (fun _ _ => trivial)
    refine ⟨rfl, (newton_answer hasDerivAt_F hasDerivAt_F' (B := 1.5709) (by norm_num) (fun z => slope) (fun z => curvature)
      ?_ ?_ e hz).trans (by norm_num)⟩ <;> norm_num at hpi ⊢ <;> linarith

end ProjModel.Gen.projections.patterson
