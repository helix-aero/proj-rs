import ProjProofs.Projections.Globe
import ProjProofs.LemmasA
import ProjModel.Gen.projections.col_urban.s01
import ProjModel.Gen.projections.col_urban.s02

/-! # `col_urban`: Colombia Urban -/

namespace ProjModel.Gen.projections.col_urban

open Real ProjModel.LotA

/-- The origin goes to `(0, 0)` and comes back. -/
theorem Urban.origin (self : Urban ℝ) (hp : |self.phi0| ≤ π / 2) : Urban.forward self 0 self.phi0 = .ok (0, 0) ∧
    Urban.inverse self 0 0 = .ok (0, self.phi0) := by
  constructor
  · unfold Urban.forward
    simp only [zero_mul, mul_zero, sub_self, add_zero]
  · unfold Urban.inverse
    simp only [zero_div, mul_zero, sub_zero, add_zero]
    exact globe.on_globe_ok hp rfl rfl

/-- East and west are images of each other. -/
theorem Urban.even_lon (self : Urban ℝ) (lam phi x y : ℝ) (ok : Urban.forward self lam phi = .ok (x, y)) :
    Urban.forward self (-lam) phi = .ok (-x, y) := by
  unfold Urban.forward at *
  simp only [lit1, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨rfl, rfl⟩ := ok
  constructor <;> ring

/-- The inverse formula gives the longitude back up to the ratio of the two heights the source uses, `a_coeff` at the
latitude of the origin and `c_coeff` without its normal, and the normals of the two latitudes: that of the forward and the one found, whose
nearest latitude is given. -/
theorem Urban.lon_ratio (self : Urban ℝ) (lam phi x y lam' phi' : ℝ) (ok : Urban.forward self lam phi = .ok (x, y))
    (inv : Urban.inverse self x y = .ok (lam', phi')) :
    ∃ p, phi' = globe.cap p ∧ |p| ≤ π / 2 + 1e-9 ∧
      lam' = lam * (self.a_coeff / self.c_coeff) * (nu self.es (sin phi) * cos phi / (nu self.es (sin p) * cos p)) := by
  cases ok
  unfold Urban.inverse at inv
  obtain ⟨h1, h2, h3⟩ := globe.on_globe_sound inv
  refine ⟨_, h2.symm, h3, ?_⟩
  rw [← h1]; simp only [num_sin, num_cos]
  simp only [div_eq_mul_inv, mul_inv]; ring

end ProjModel.Gen.projections.col_urban
