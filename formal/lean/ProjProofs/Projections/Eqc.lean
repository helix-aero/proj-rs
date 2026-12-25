import ProjProofs.LemmasA
import ProjModel.Gen.projections.eqc.s01

/-! # `eqc`: the plate carrée -/

namespace ProjModel.Gen.projections.eqc

open Real ProjModel.LotA

/-- On the sphere the round trip is exact, for every point. -/
theorem Eqc.round_trip_sphere (self : Eqc ℝ) (lam phi x y : ℝ) (hr : self.rc ≠ 0) (hs : self.meridian = none)
    (ok : Eqc.forward self lam phi = .ok (x, y)) : Eqc.inverse self x y = .ok (lam, phi) := by
  unfold Eqc.forward at ok
  simp only [hs] at ok
  cases ok
  unfold Eqc.inverse
  simp only [num_eq, lit0, hr, ite_false, hs, pure_ok]
  congr 2
  · field_simp
  · ring

/-- On the ellipsoid it is as good as the meridian arc: what `Meridian.inverse` makes of `Meridian.forward`. -/
theorem Eqc.round_trip_ellipsoid (self : Eqc ℝ) (m : Gen.projmath.Meridian ℝ) (lam phi x y : ℝ) (hr : self.rc ≠ 0)
    (hs : self.meridian = some m) (ok : Eqc.forward self lam phi = .ok (x, y)) :
    Eqc.inverse self x y = .ok (lam, m.inverse (m.forward phi)) := by
  unfold Eqc.forward at ok
  simp only [hs] at ok
  cases ok
  unfold Eqc.inverse
  simp only [num_eq, lit0, hr, ite_false, hs, pure_ok, sub_add_cancel]
  congr 2; field_simp

theorem Eqc.inverse_error_iff (self : Eqc ℝ) (x y : ℝ) :
    Eqc.inverse self x y = .error .OutsideDomain ↔ self.rc = 0 := by
  unfold Eqc.inverse
  simp only [num_eq, lit0]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

end ProjModel.Gen.projections.eqc
