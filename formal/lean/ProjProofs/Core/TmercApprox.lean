import ProjProofs.LemmasB
import ProjModel.Gen.tmerc_approx.s00

/-! # `tmerc_approx`: the transverse Mercator projection of Evenden and Snyder, by series -/

namespace ProjModel.Gen.tmerc_approx

open Real LemmasB

/-- The forward answers exactly within `90°` of the central meridian. -/
theorem ApproxTmerc.domain (self : ApproxTmerc ℝ) (lam phi : ℝ) :
    (∃ xy, ApproxTmerc.fwd_unit self lam phi = .ok xy) ↔ |lam| ≤ π / 2 := by
  unfold ApproxTmerc.fwd_unit
  num_goal
  rw [abs_le]
  constructor
  · rintro ⟨xy, h⟩
    split at h
    · cases h
    · rename_i hn
      rw [not_or, not_lt, not_lt] at hn
      exact hn
  · intro h
    rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; exact h)]
    exact ⟨_, rfl⟩

/-- The central meridian is straight and at the scale `k0`: `x = 0`, `y = k0 (M(φ) - M(φ₀))`; the inverse keeps it
there, and answers the inverse of the meridian series at its forward. -/
theorem ApproxTmerc.central_meridian (self : ApproxTmerc ℝ) (hk : self.k0 ≠ 0) (phi : ℝ)
    (hp : |Gen.projmath.Meridian.inverse self.meridian (Gen.projmath.Meridian.forward self.meridian phi)| < π / 2) :
    ApproxTmerc.fwd_unit self 0 phi =
        .ok (0, self.k0 * (Gen.projmath.Meridian.forward self.meridian phi - self.ml0)) ∧
      ApproxTmerc.inv_unit self 0 (self.k0 * (Gen.projmath.Meridian.forward self.meridian phi - self.ml0)) =
        (0, Gen.projmath.Meridian.inverse self.meridian (Gen.projmath.Meridian.forward self.meridian phi)) := by
  have hpi := pi_pos
  constructor
  · unfold ApproxTmerc.fwd_unit
    num_goal
    rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; constructor <;> linarith)]
    simp
  · unfold ApproxTmerc.inv_unit
    simp only [Id.run]
    num_goal
    rw [mul_div_cancel_left₀ _ hk, add_sub_cancel]
    rw [ite_eq_right (not_le.mpr hp)]
    simp

/-- The map is symmetric about the central meridian. -/
theorem ApproxTmerc.symmetric (self : ApproxTmerc ℝ) (lam phi x y : ℝ)
    (ok : ApproxTmerc.fwd_unit self lam phi = .ok (x, y)) : ApproxTmerc.fwd_unit self (-lam) phi = .ok (-x, y) := by
  have hl := (ApproxTmerc.domain self lam phi).mp ⟨_, ok⟩
  have hd := abs_le.mp hl
  unfold ApproxTmerc.fwd_unit at ok ⊢
  num_at ok; num_goal
  rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; constructor <;> linarith)] at ok
  rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; constructor <;> linarith)]
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  have e : cos phi * -lam * (cos phi * -lam) = cos phi * lam * (cos phi * lam) := by ring
  rw [e, ← ok.1, ← ok.2]
  constructor <;> simp only [mul_neg, neg_mul, neg_div, neg_neg]

end ProjModel.Gen.tmerc_approx
