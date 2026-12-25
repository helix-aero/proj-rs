import ProjProofs.LemmasA
import ProjModel.Gen.projections.col_urban.s01

/-! # `col_urban`: Colombia Urban -/

namespace ProjModel.Gen.projections.col_urban

open Real ProjModel.LotA

/-- The origin goes to `(0, 0)` and comes back. -/
theorem Urban.origin (self : Urban ℝ) : Urban.forward self 0 self.phi0 = .ok (0, 0) ∧
    Urban.inverse self 0 0 = .ok (0, self.phi0) := by
  constructor
  · unfold Urban.forward
    simp only [zero_mul, mul_zero, sub_self, add_zero]
  · unfold Urban.inverse
    simp only [zero_div, mul_zero, sub_zero, add_zero]

/-- East and west are images of each other. -/
theorem Urban.even_lon (self : Urban ℝ) (lam phi x y : ℝ) (ok : Urban.forward self lam phi = .ok (x, y)) :
    Urban.forward self (-lam) phi = .ok (-x, y) := by
  unfold Urban.forward at *
  simp only [lit1, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨rfl, rfl⟩ := ok
  constructor <;> ring

/-- The inverse formula gives the longitude back up to the ratio of the two heights the source uses, `a_coeff` at the
latitude of the origin and `c_coeff` without its normal, and the normals of the two latitudes. -/
theorem Urban.lon_ratio (self : Urban ℝ) (lam phi x y lam' phi' : ℝ) (ok : Urban.forward self lam phi = .ok (x, y))
    (inv : Urban.inverse self x y = .ok (lam', phi')) :
    lam' = lam * (self.a_coeff / self.c_coeff) * (nu self.es (sin phi) * cos phi / (nu self.es (sin phi') * cos phi')) := by
  cases ok
  unfold Urban.inverse at inv
  simp only [Except.ok.injEq, Prod.mk.injEq] at inv
  obtain ⟨h1, h2⟩ := inv
  rw [h2] at h1
  rw [← h1]; simp only [num_sin, num_cos]
  simp only [div_eq_mul_inv, mul_inv]; ring

end ProjModel.Gen.projections.col_urban
