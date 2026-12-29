import ProjProofs.Projections.Nzmg
import ProjProofs.LemmasC
import ProjModel.Gen.projections.nzmg.s02

/-! # `nzmg`: the series, the origin of the grid and the exit of the Newton loop -/

namespace ProjModel.Gen.projections.nzmg

open Real LemmasB

/-- `horner` is the polynomial `Σ cₖ vᵏ⁺¹`, without constant term (on the two tables of the grid). -/
theorem horner_tables (v : ℝ) :
    horner v TPHI = ∑ k ∈ Finset.range 9, (TPHI : Array ℝ).getD k 0 * v ^ (k + 1) ∧
      horner v TPSI = ∑ k ∈ Finset.range 10, (TPSI : Array ℝ).getD k 0 * v ^ (k + 1) := by
  constructor
  all_goals
    unfold horner
    simp only [TPHI, TPSI, Rs.slice, Rs.idx, Id.run, ← Array.forIn_toList, List.size_toArray, List.length_cons,
      List.length_nil, List.reverse_toArray, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    norm_num [Finset.sum_range_succ, List.forIn_cons, bind, pure]
    ring

/-- `+proj=nzmg`: the origin of the grid is 173° E, 41° S. -/
theorem build_origin (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) :
    ∃ o : Nzmg ℝ, build "nzmg" params frame = .ok (some (Nzmg.toStep o)) ∧ o.frame = frame ∧
      o.lam0 = 173 * π / 180 ∧ o.phi0 = -(41 * π / 180) := by
  refine ⟨⟨frame, Rs.toRadians 173.0, -(Rs.toRadians 41.0)⟩, ?_, rfl, ?_, ?_⟩
  · unfold build
    simp only [ne_eq, not_true_eq_false, ite_false, pure_bind]
    rfl
  · show Rs.toRadians (173.0 : ℝ) = _
    unfold Rs.toRadians
    num_goal
    norm_num; ring
  · show -Rs.toRadians (41.0 : ℝ) = _
    unfold Rs.toRadians
    num_goal
    norm_num; ring

/-- The derivative of the series of the grid at the origin is its first coefficient. -/
theorem deriv_origin : HasDerivAt (poly BF) (0.7557853228 : ℂ) 0 := by
  have h : ∀ k ∈ Finset.range (BF : Array (Complex ℝ)).size,
      HasDerivAt (fun w : ℂ => toC ((BF : Array (Complex ℝ)).getD k default) * w ^ (k + 1))
        (toC ((BF : Array (Complex ℝ)).getD k default) * ((k + 1 : ℕ) * (0 : ℂ) ^ k)) 0 :=
    fun k _ => (hasDerivAt_pow (k + 1) 0).const_mul _
  have s := HasDerivAt.fun_sum h
  refine s.congr_deriv ?_
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.cast_one, zero_add, pow_zero, mul_one]
    apply Complex.ext <;> simp [toC, BF] <;> norm_num
  · intro k _ hk
    rw [zero_pow hk, mul_zero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (show 0 < (BF : Array (Complex ℝ)).size by simp [BF])) h0

/-- The inverse of the origin of the grid is the origin: the Newton loop stops at once, and the latitude is `phi0`. -/
theorem Nzmg.inverse_origin (self : Nzmg ℝ) : Nzmg.unit_inverse self 0 0 = .ok (0, self.phi0) := by
  obtain ⟨-, ha, hd⟩ := table ⟨0, 0⟩
  have z : toC (⟨0, 0⟩ : Complex ℝ) = 0 := rfl
  rw [z] at ha hd
  have p0 : poly BF 0 = 0 := by
    unfold poly
    exact Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [p0] at ha
  have hb := hd.unique deriv_origin
  have a1 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) BF).1.re = 0 := congrArg _root_.Complex.re ha
  have a2 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) BF).1.im = 0 := congrArg _root_.Complex.im ha
  have b1 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) BF).2.re = 0.7557853228 := by
    have := congrArg _root_.Complex.re hb
    simpa [toC] using this
  have b2 : (zpolyd1 (⟨0, 0⟩ : Complex ℝ) BF).2.im = 0 := by
    have := congrArg _root_.Complex.im hb
    simpa [toC] using this
  have h0 : horner (0 : ℝ) TPHI = 0 := by
    rw [(horner_tables 0).1]
    exact Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  have r : Rs.rangeI 0 20 = #[0] ++ Rs.rangeI 1 20 := ProjModel.LotC.rangeI_cons 0 20 (by norm_num)
  unfold Nzmg.unit_inverse
  simp only [r, ← Array.forIn_toList, Array.toList_append, List.cons_append, List.nil_append,
    List.forIn_cons, a1, a2, b1, b2]
  num_goal
  norm_num [a1, a2, b1, b2, h0, EPSLN, bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.projections.nzmg
