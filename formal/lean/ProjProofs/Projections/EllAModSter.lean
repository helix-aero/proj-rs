import ProjProofs.Projections.ModSter
import ProjProofs.LemmasC

/-! # `mod_ster`: the inverse at the origin of the plane -/

namespace ProjModel.Gen.projections.mod_ster

open Real LemmasB

/-- The inverse of `(0, 0)` is longitude 0 and the latitude of origin, when the first coefficient is not zero. -/
theorem ModSter.inverse_origin (self : ModSter ℝ) (h : 2 ≤ self.coeff.size) (hf : self.coeff.size ≤ Rs.loopFuel)
    (h0 : toC (self.coeff.getD 0 default) ≠ 0) : ModSter.inverse self 0 0 = .ok (0, self.phi0) := by
  obtain ⟨ha, hd⟩ := zpolyd1_poly ⟨0, 0⟩ self.coeff h hf
  have z : toC (⟨0, 0⟩ : Complex ℝ) = 0 := rfl
  rw [z] at ha hd
  have p0 : poly self.coeff 0 = 0 := by
    unfold poly
    exact Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [p0] at ha
  have dp : HasDerivAt (poly self.coeff) (toC (self.coeff.getD 0 default)) 0 := by
    have s : HasDerivAt (fun w : ℂ => ∑ k ∈ Finset.range self.coeff.size, toC (self.coeff.getD k default) * w ^ (k + 1))
        (∑ k ∈ Finset.range self.coeff.size,
          toC (self.coeff.getD k default) * (((k + 1 : ℕ) : ℂ) * (0 : ℂ) ^ k)) 0 :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (k + 1) (0 : ℂ)).const_mul _
    have e : (∑ k ∈ Finset.range self.coeff.size,
        toC (self.coeff.getD k default) * (((k + 1 : ℕ) : ℂ) * (0 : ℂ) ^ k)) = toC (self.coeff.getD 0 default) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        rw [zero_pow hk, mul_zero, mul_zero]
      · intro hn
        exact absurd (Finset.mem_range.mpr (by omega)) hn
    rw [e] at s
    exact s
  have hb := hd.unique dp
  have a1 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) self.coeff).1.re = 0 := congrArg _root_.Complex.re ha
  have a2 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) self.coeff).1.im = 0 := congrArg _root_.Complex.im ha
  set d := (zpolyd1 (⟨0, 0⟩ : Complex ℝ) self.coeff).2 with hdd
  have den : d.re * d.re + d.im * d.im ≠ 0 := by
    intro c
    apply h0
    rw [← hb]
    have r0 : d.re = 0 := by nlinarith [mul_self_nonneg d.re, mul_self_nonneg d.im]
    have i0 : d.im = 0 := by nlinarith [mul_self_nonneg d.re, mul_self_nonneg d.im]
    exact _root_.Complex.ext r0 i0
  have r : Rs.rangeI 0 20 = #[0] ++ Rs.rangeI 1 20 := ProjModel.LotC.rangeI_cons 0 20 (by norm_num)
  have eps : (0 : ℝ) ≤ 1.0e-12 := by norm_num
  unfold ModSter.inverse
  simp only [r, ← Array.forIn_toList, Array.toList_append, List.cons_append, List.nil_append,
    List.forIn_cons]
  num_goal
  norm_num [a1, a2, ← hdd, den, eps, EPSLN, bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.projections.mod_ster
