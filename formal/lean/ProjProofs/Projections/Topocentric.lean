import ProjProofs.LemmasC
import ProjModel.Gen.projections.topocentric.s02

/-! # `topocentric`: geocentric to local east, north, up -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.topocentric

open LotC

/-- What `build` makes: the sines and cosines of two angles. -/
def Topo.At (self : Topo ℝ) (lam phi : ℝ) : Prop :=
  self.sinphi = Real.sin phi ∧ self.cosphi = Real.cos phi ∧ self.sinlam = Real.sin lam ∧ self.coslam = Real.cos lam

/-- Forward then inverse is the identity, for every origin. -/
theorem Topo.round_trip (self : Topo ℝ) (lam phi : ℝ) (h : self.At lam phi) (c q : Gen.engine.Coord ℝ)
    (ok : self.forward c = .ok q) : self.inverse q = .ok c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := Real.sin_sq_add_cos_sq lam
  have hp := Real.sin_sq_add_cos_sq phi
  obtain ⟨x, y, z, t⟩ := c
  simp only [forward, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg] at ok
  cases ok
  simp only [inverse, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg, h1, h2, h3, h4]
  show Except.ok _ = _
  congr 2 <;> grind

/-- Inverse then forward is the identity. -/
theorem Topo.round_trip' (self : Topo ℝ) (lam phi : ℝ) (h : self.At lam phi) (c q : Gen.engine.Coord ℝ)
    (ok : self.inverse c = .ok q) : self.forward q = .ok c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := Real.sin_sq_add_cos_sq lam
  have hp := Real.sin_sq_add_cos_sq phi
  obtain ⟨x, y, z, t⟩ := c
  simp only [inverse, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg] at ok
  cases ok
  simp only [forward, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg, h1, h2, h3, h4]
  show Except.ok _ = _
  congr 2 <;> grind

/-- Distances to the origin are kept: east² + north² + up² is the squared length of the geocentric offset. -/
theorem Topo.isometry (self : Topo ℝ) (lam phi : ℝ) (h : self.At lam phi) (c q : Gen.engine.Coord ℝ)
    (ok : self.forward c = .ok q) :
    q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = (c.x - self.x0) ^ 2 + (c.y - self.y0) ^ 2 + (c.z - self.z0) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := Real.sin_sq_add_cos_sq lam
  have hp := Real.sin_sq_add_cos_sq phi
  simp only [forward, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg] at ok
  cases ok
  simp only [h1, h2, h3, h4]
  generalize c.x - self.x0 = a
  generalize c.y - self.y0 = b
  generalize c.z - self.z0 = d
  grind

/-- The origin goes to zero. -/
theorem Topo.origin (self : Topo ℝ) (t : ℝ) :
    self.forward ⟨self.x0, self.y0, self.z0, t⟩ = .ok ⟨0, 0, 0, t⟩ := by
  simp only [forward, num_isNan, Bool.false_eq_true, or_false, if_false, num_add, num_sub, num_mul, num_neg]
  show Except.ok _ = _
  simp

end ProjModel.Gen.projections.topocentric
