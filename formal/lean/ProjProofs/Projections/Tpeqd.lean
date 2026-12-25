import ProjProofs.LemmasA
import ProjModel.Gen.projections.tpeqd.s01

/-! # `tpeqd`: the two-point equidistant projection -/

namespace ProjModel.Gen.projections.tpeqd

open Real ProjModel.LotA

theorem acos_or_eq {v a : ℝ} (h : acos_or v = .ok a) : a = arccos v := by
  unfold acos_or at h
  by_cases hv : |v| ≤ 1.00000000000001
  · rw [aacos_ok hv] at h; cases h; rfl
  · rw [aacos_error (not_le.mp hv)] at h; cases h

/-- What the projection is made for: the distance on the plane to each of the two control points, `(±z0 / 2, 0)`, is the
angular distance on the sphere (`arccos` of the scalar product). The last hypothesis is the triangle inequality, that the
source does not check: it takes 0 for the root of a negative number. -/
theorem Tpeqd.distances (self : Tpeqd ℝ) (z0 lam phi x y : ℝ) (hz : z0 ≠ 0) (h1 : self.r2z0 = 1 / 2 / z0) (h2 : self.z02 = z0 * z0)
    (h3 : self.hz0 = 1 / 2 * z0) (ok : Tpeqd.forward self lam phi = .ok (x, y)) :
    ∃ d1 d2, d1 = arccos (self.sp1 * sin phi + self.cp1 * cos phi * cos (lam + self.dlam2)) ∧
      d2 = arccos (self.sp2 * sin phi + self.cp2 * cos phi * cos (lam - self.dlam2)) ∧
      ((z0 ^ 2 - (d1 ^ 2 - d2 ^ 2)) ^ 2 ≤ 4 * z0 ^ 2 * d2 ^ 2 →
        (x + self.hz0) ^ 2 + y ^ 2 = d1 ^ 2 ∧ (x - self.hz0) ^ 2 + y ^ 2 = d2 ^ 2) := by
  refine ⟨_, _, rfl, rfl, fun hd => ?_⟩
  unfold Tpeqd.forward at ok
  simp only [num_sin, num_cos, lit0, lit4, asqrt_eq, pure_ok] at ok
  match ha : acos_or (self.sp1 * sin phi + self.cp1 * cos phi * cos (lam + self.dlam2)) with
  | .error e => rw [ha] at ok; cases ok
  | .ok z1 =>
    rw [ha] at ok
    simp only [ok_bind] at ok
    match hb : acos_or (self.sp2 * sin phi + self.cp2 * cos phi * cos (lam - self.dlam2)) with
    | .error e => rw [hb] at ok; cases ok
    | .ok z2 =>
      rw [hb] at ok
      simp only [ok_bind] at ok
      rw [← acos_or_eq ha, ← acos_or_eq hb] at hd ⊢
      have hr : 0 ≤ 4 * self.z02 * (z2 * z2) - (self.z02 - (z1 * z1 - z2 * z2)) * (self.z02 - (z1 * z1 - z2 * z2)) := by
        rw [h2]; nlinarith
      have hxy : x = self.r2z0 * (z1 * z1 - z2 * z2) ∧ y ^ 2 = self.r2z0 ^ 2 *
          (4 * self.z02 * (z2 * z2) - (self.z02 - (z1 * z1 - z2 * z2)) * (self.z02 - (z1 * z1 - z2 * z2))) := by
        split at ok
        · cases ok; exact ⟨rfl, by rw [neg_sq, mul_pow, sq_sqrt hr]⟩
        · cases ok; exact ⟨rfl, by rw [mul_pow, sq_sqrt hr]⟩
      obtain ⟨rfl, hy⟩ := hxy
      rw [hy, h1, h2, h3]
      constructor <;> (field_simp; ring)

end ProjModel.Gen.projections.tpeqd
