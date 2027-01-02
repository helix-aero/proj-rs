import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjProofs.Core.Tmerc
import ProjProofs.Core.TmercMeridian

/-! # Exact `tmerc` inverse: the mirror symmetry about the central meridian -/

namespace ProjModel.Gen.projections.FinalA

open Real LemmasB LotC
open ProjModel.Gen.tmerc ProjModel.Gen.projmath

/-- Conjugation, restated here since a new file cannot import another new one. -/
private theorem clenshaw_conj_inv (a : Array ℝ) (ξ η : ℝ) :
    clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (-Real.sinh (2 * η)) (Real.cosh (2 * η)) =
      ((clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).1,
        -(clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).2) := by
  have p := clenshaw_complex_eq a ξ η
  have m := clenshaw_complex_eq a ξ (-η)
  rw [show (2 : ℝ) * -η = -(2 * η) by ring, Real.sinh_neg, Real.cosh_neg] at m
  have c := congrArg (starRingEnd ℂ) p
  have e : (starRingEnd ℂ) (∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) *
        Complex.sin (2 * (k + 1) * (ξ + η * Complex.I))) =
      ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (ξ + ((-η : ℝ) : ℂ) * Complex.I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.sin_conj]
    congr 2
    simp [map_ofNat]
  rw [e, ← m, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I] at c
  have c1 := congrArg Complex.re c
  have c2 := congrArg Complex.im c
  simp at c1 c2
  exact Prod.ext c1.symm (by simp only; linarith)

/-- The exact inverse, `x -> -x`: opposite longitude, same latitude (unless the longitude is exactly 180 degrees). -/
theorem inv_unit_mirror (self : Tmerc ℝ) (x y lam phi : ℝ) (ok : Tmerc.inv_unit self x y = .ok (lam, phi))
    (hl : lam ≠ π) : Tmerc.inv_unit self (-x) y = .ok (-lam, phi) := by
  have hdom : |x / self.qn| ≤ CE_LIMIT := (Tmerc.inverse_domain self x y).mp ⟨_, ok⟩
  set cn := (y - self.zb) / self.qn with hcn
  set ce := x / self.qn with hce
  have half : ∀ a : ℝ, (1 / 2 : ℝ) * Real.exp (2 * a) - 1 / 2 / Real.exp (2 * a) = Real.sinh (2 * a) ∧
      (1 / 2 : ℝ) * Real.exp (2 * a) + 1 / 2 / Real.exp (2 * a) = Real.cosh (2 * a) := by
    intro a
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    constructor <;> ring
  set d := clenshaw_complex self.utg (sin (2 * cn)) (cos (2 * cn)) (Real.sinh (2 * ce)) (Real.cosh (2 * ce)) with hd
  have odd : ∀ a : ℝ, Gen.fmath.sinh (-a) = -Gen.fmath.sinh a := by
    intro a
    unfold Gen.fmath.sinh
    num_goal
    simp only [abs_neg, neg_mul_neg, Real.sinh_neg]
    split_ifs <;> ring
  have hyp : ∀ a b : ℝ, Gen.fmath.hypot (-a) b = Gen.fmath.hypot a b := by
    intro a b
    rw [fmath_hypot, fmath_hypot, neg_sq]
  have m : -x / self.qn = -ce := by rw [hce, neg_div]
  unfold Tmerc.inv_unit at ok ⊢
  num_at ok
  num_goal
  rw [m, abs_neg, ← hcn]
  rw [← hcn, ← hce] at ok
  rw [ite_eq_right (not_lt.mpr hdom)] at ok ⊢
  rw [(half ce).1, (half ce).2] at ok
  rw [(half (-ce)).1, (half (-ce)).2]
  rw [mul_neg 2 ce, Real.sinh_neg, Real.cosh_neg, clenshaw_conj_inv, ← hd]
  rw [← hd] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨o1, o2⟩ := ok
  have s : Gen.fmath.sinh (-ce + -d.2) = -Gen.fmath.sinh (ce + d.2) := by rw [← neg_add, odd]
  rw [s]
  constructor
  · have c : (⟨cos (cn + d.1), -Gen.fmath.sinh (ce + d.2)⟩ : ℂ) =
        (starRingEnd ℂ) ⟨cos (cn + d.1), Gen.fmath.sinh (ce + d.2)⟩ := by
      apply Complex.ext <;> simp
    rw [c, Complex.arg_conj, o1, if_neg hl]
  · rw [hyp]; exact o2

end ProjModel.Gen.projections.FinalA
