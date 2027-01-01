import ProjProofs.LemmasB
import ProjModel.Gen.projections.labrd.s00
import ProjModel.Gen.projections.labrd.s01
import ProjModel.Gen.projections.labrd.s02

/-! # `labrd`: Laborde's oblique projection -/

namespace ProjModel.Gen.projections.labrd

open Real LemmasB

/-- Without the azimuth's cubic terms, the central meridian is a straight line. -/
theorem Labrd.central_meridian (self : Labrd ℝ) (ha : self.ca = 0) (hb : self.cb = 0) (phi x y : ℝ)
    (ok : Labrd.forward self 0 phi = .ok (x, y)) : x = 0 := by
  unfold Labrd.forward at ok
  num_at ok
  simp only [ha, hb, Except.ok.injEq, Prod.mk.injEq] at ok
  rw [← ok.1]
  simp only [mul_zero, zero_mul, add_zero]

/-- Without the cubic terms the projection is symmetric about the central meridian. -/
theorem Labrd.symmetric (self : Labrd ℝ) (ha : self.ca = 0) (hb : self.cb = 0) (lam phi x y : ℝ)
    (ok : Labrd.forward self lam phi = .ok (x, y)) : Labrd.forward self (-lam) phi = .ok (-x, y) := by
  unfold Labrd.forward at ok ⊢
  num_at ok
  num_goal
  simp only [ha, hb, Except.ok.injEq, Prod.mk.injEq, neg_mul_neg] at ok ⊢
  rw [← ok.1, ← ok.2]
  constructor
  · simp only [zero_mul, add_zero, mul_neg, neg_mul]
  · simp only [zero_mul, add_zero, sub_zero]

/-- The azimuth adds a multiple of `z³` to the point `z = x + iy` drawn without it: `z - (ca - i cb) z³`, a holomorphic
correction, so it keeps the angles. -/
theorem Labrd.cubic (self : Labrd ℝ) (lam phi x0 y0 x y : ℝ)
    (h0 : Labrd.forward { self with ca := 0, cb := 0 } lam phi = .ok (x0, y0))
    (h : Labrd.forward self lam phi = .ok (x, y)) :
    (⟨x, y⟩ : ℂ) = ⟨x0, y0⟩ - (⟨self.ca, -self.cb⟩ : ℂ) * (⟨x0, y0⟩ : ℂ) ^ 3 := by
  unfold Labrd.forward at h h0
  num_at h
  num_at h0
  simp only [Except.ok.injEq, Prod.mk.injEq, zero_mul, add_zero, sub_zero] at h h0
  have n3 : (3.0 : ℝ) = 3 := by norm_num
  rw [h0.1, h0.2, n3] at h
  rw [← h.1, ← h.2]
  apply Complex.ext <;> simp [pow_succ] <;> ring

end ProjModel.Gen.projections.labrd
