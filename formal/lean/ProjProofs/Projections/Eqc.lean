import ProjProofs.Projections.Globe
import ProjProofs.LemmasA
import ProjModel.Gen.projections.eqc.s01
import ProjModel.Gen.projections.eqc.s02

/-! # `eqc`: the plate carrée -/

namespace ProjModel.Gen.projections.eqc

open Real ProjModel.LotA

/-- On the sphere the round trip is exact, for every latitude. -/
theorem Eqc.round_trip_sphere (self : Eqc ℝ) (lam phi x y : ℝ) (hr : self.rc ≠ 0) (hs : self.meridian = none)
    (hp : |phi| ≤ π / 2) (ok : Eqc.forward self lam phi = .ok (x, y)) : Eqc.inverse self x y = .ok (lam, phi) := by
  unfold Eqc.forward at ok
  simp only [hs] at ok
  cases ok
  unfold Eqc.inverse
  simp only [num_eq, lit0, hr, ite_false, hs, pure_ok]
  refine globe.on_globe_ok hp ?_ ?_
  · field_simp
  · ring

/-- On the ellipsoid it is as good as the meridian arc: what `Meridian.inverse` makes of `Meridian.forward`, no farther than the pole. -/
theorem Eqc.round_trip_ellipsoid (self : Eqc ℝ) (m : Gen.projmath.Meridian ℝ) (lam phi x y : ℝ) (hr : self.rc ≠ 0)
    (hs : self.meridian = some m) (near : |m.inverse (m.forward phi)| ≤ π / 2 + 1e-9) (ok : Eqc.forward self lam phi = .ok (x, y)) :
    Eqc.inverse self x y = .ok (lam, globe.cap (m.inverse (m.forward phi))) := by
  unfold Eqc.forward at ok
  simp only [hs] at ok
  cases ok
  unfold Eqc.inverse
  simp only [num_eq, lit0, hr, ite_false, hs, pure_ok, sub_add_cancel]
  rw [globe.on_globe_cap near]; congr 2; field_simp

/-- The latitude that the inverse finds, before it is checked. -/
noncomputable def Eqc.found (self : Eqc ℝ) (y : ℝ) : ℝ :=
  match self.meridian with
  | some m => m.inverse (y + self.origin)
  | none => y + self.phi0

/-- The inverse refuses a map without width, and a point whose latitude is more than `1e-9` rad beyond a pole: nothing else. -/
theorem Eqc.inverse_error_iff (self : Eqc ℝ) (x y : ℝ) :
    Eqc.inverse self x y = .error .OutsideDomain ↔ self.rc = 0 ∨ π / 2 + 1e-9 < |self.found y| := by
  unfold Eqc.inverse Eqc.found
  simp only [num_eq, lit0]
  split
  · next h => exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · next h =>
    cases self.meridian <;> simp only [globe.on_globe_eq] <;> split
    all_goals first
      | (next k => exact ⟨fun _ => .inr k, fun _ => rfl⟩)
      | (next k => exact ⟨fun h' => (by cases h'), fun h' => (h'.elim h k).elim⟩)

end ProjModel.Gen.projections.eqc
