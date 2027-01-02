import ProjProofs.Core.GeodSeries
import ProjProofs.Core.GeodSphere
import ProjModel.Gen.geod

/-! # `geod`: `Geod::new(a, 0)` is a sphere, and the direct problem on it with no internal hypothesis -/

namespace ProjModel.Gen.geodesic.FullF1

open LotC ProjModel.Gen.geodesic

/-- `Geod::new(a, 0)` holds the constants of the sphere of radius `a`. -/
theorem geod_new_sphere (a : ℝ) : Sphere (ProjModel.Gen.geod.Geod.new a 0).earth a := by
  obtain ⟨-, hf, hf1, -, hep, -, hb, -⟩ := geodesic_new_fields a 0
  exact ⟨hf, by show (Geodesic.new a 0).f1 = 1; rw [hf1]; ring, by show (Geodesic.new a 0).ep2 = 0; rw [hep]; simp,
    by show (Geodesic.new a 0).b = a; rw [hb]; ring⟩

/-- **`Geod::new(a, 0)`, `line`, `position`**: the great circle direct problem at arc `s / a`, for a start off the
poles and a destination not at a pole. -/
theorem geod_new_line_position (a lat1 lon1 azi1 s : ℝ) (h : OffPole lat1) :
    let φ := lat1 * (Real.pi / 180)
    let α := azi1 * (Real.pi / 180)
    let σ := s / a
    let north := Real.cos φ * Real.cos α * Real.cos σ - Real.sin φ * Real.sin σ
    let east := Real.sin α * Real.cos φ
    let up := Real.sin φ * Real.cos σ + Real.cos φ * Real.cos α * Real.sin σ
    √(east ^ 2 + north ^ 2) ≠ 0 →
    let r := ((ProjModel.Gen.geod.Geod.new a 0).line lat1 lon1 azi1).position s
    r.1 = Real.arcsin up / (Real.pi / 180) ∧ r.2.2 = atan2dx east north ∧
      r.2.1 = ang_normalize (ang_normalize lon1 + ang_normalize (Complex.arg
        ⟨Real.cos φ * Real.cos σ - Real.sin φ * Real.cos α * Real.sin σ, Real.sin α * Real.sin σ⟩ / (Real.pi / 180))) := by
  intro φ α σ north east up hne r
  have e : r = (GeodesicLine.plain (ProjModel.Gen.geod.Geod.new a 0).earth lat1 lon1 azi1).position_azimuth s := rfl
  obtain ⟨h1, h2, h3⟩ := position_sphere _ a lat1 lon1 azi1 s (geod_new_sphere a) h hne
  rw [e]
  exact ⟨h1.trans (latitude_arcsin φ α σ hne), h2, h3⟩

end ProjModel.Gen.geodesic.FullF1
