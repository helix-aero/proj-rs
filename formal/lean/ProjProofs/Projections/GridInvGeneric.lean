import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift` inverse: the single step of the biquadratic case, and the first approximation at a grid edge -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- With a biquadratic plan the inverse does not iterate: it is the point minus the shift read at the point, height
included. -/
theorem GridInv.generic_biquadratic_one_step (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String)
    (c : engine.Coord ℝ) (set : GridSet ℝ) (id : ℤ) (plan : Plan) (nx ny : ℝ) (r : Shift ℝ)
    (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (biq : plan.bilinear = false)
    (hz : normalize_xy (Rs.idx set.nodes id).extent c.x c.y = (nx, ny))
    (hs : g_interpolate set id (nx, ny) plan = some r) :
    self.one sets kind .Full c .Inverse (.At set id) = .ok (⟨if (Rs.idx set.nodes id).extent.geographic = true then
      angle.adjlon (nx - r.x) else nx - r.x, ny - r.y, c.z - r.z, c.t⟩ : engine.Coord ℝ) := by
  unfold Generic.one
  dsimp only
  rw [hp]
  simp only [Rs.okOr, except_bind_ok, hz, hs, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, biq,
    num_sub]
  rfl

/-- There and back with that single step: the forward of the answer misses the point by the change of the shift between
the point and the answer. It is zero only where the grid gives the same shift at both. -/
theorem GridInv.generic_biquadratic_miss (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String)
    (c q : engine.Coord ℝ) (set : GridSet ℝ) (id : ℤ) (plan : Plan) (r s : Shift ℝ)
    (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (biq : plan.bilinear = false)
    (flat : (Rs.idx set.nodes id).extent.geographic = false)
    (hs : g_interpolate set id (c.x, c.y) plan = some r)
    (hs' : g_interpolate set id (c.x - r.x, c.y - r.y) plan = some s)
    (h : self.one sets kind .Full c .Inverse (.At set id) = .ok q) :
    ∃ p : engine.Coord ℝ, self.one sets kind .Full q .Forward (.At set id) = .ok p ∧
      p.x - c.x = s.x - r.x ∧ p.y - c.y = s.y - r.y ∧ p.z - c.z = s.z - r.z := by
  have hz : ∀ x y : ℝ, normalize_xy (Rs.idx set.nodes id).extent x y = (x, y) := by
    intro x y; simp [normalize_xy, flat]
  rw [GridInv.generic_biquadratic_one_step self sets kind c set id plan c.x c.y r hp biq (hz _ _) hs, flat] at h
  cases h
  refine ⟨⟨c.x - r.x + s.x, c.y - r.y + s.y, c.z - r.z + s.z, c.t⟩, ?_, by ring, by ring, by ring⟩
  unfold Generic.one
  dsimp only
  simp only [Bool.false_eq_true, if_false]
  rw [hp]
  simp only [Rs.okOr, except_bind_ok, hz, hs', num_isFinite, not_true, or_self, if_false, Bool.false_eq_true,
    not_false_eq_true, if_true, num_add]
  rfl

/-- Bilinear: the first guess leaves the grid and no grid of the set holds it. The inverse answers `Ok` with that first
guess, and the height is moved by the shift read at the point. PROJ 9.9.1 keeps the guess too but takes the height shift
of the failed read, which is zero there. -/
theorem GridInv.generic_first_approximation (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String)
    (c : engine.Coord ℝ) (set : GridSet ℝ) (id : ℤ) (plan : Plan) (nx ny : ℝ) (r : Shift ℝ)
    (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (bil : plan.bilinear = true)
    (hz : normalize_xy (Rs.idx set.nodes id).extent c.x c.y = (nx, ny))
    (hs : g_interpolate set id (nx, ny) plan = some r)
    (out : g_interpolate set id (nx - r.x, ny - r.y) plan = none)
    (lost : find_typed sets kind (nx - r.x) (ny - r.y) = none) :
    self.one sets kind .Full c .Inverse (.At set id) = .ok (⟨if (Rs.idx set.nodes id).extent.geographic = true then
      angle.adjlon (nx - r.x) else nx - r.x, ny - r.y, c.z - r.z, c.t⟩ : engine.Coord ℝ) := by
  unfold Generic.one
  dsimp only
  rw [hp]
  simp only [Rs.okOr, except_bind_ok, hz, hs, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, bil,
    if_true, num_sub]
  obtain ⟨n, hN⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨999999, rfl⟩
  rw [hN, Std.Legacy.Range.forIn_eq_forIn_range']
  have sz : (Std.Legacy.Range.size [0:n + 1]) = n + 1 := by simp [Std.Legacy.Range.size]
  rw [sz, List.range'_succ, List.forIn_cons]
  simp only [MAX_ITER, show ¬ ¬ ((10 : ℤ) > 0) by decide, if_false, out, num_add, num_sub, lost, except_pure,
    except_bind_ok]
  rw [if_neg (by decide)]

end ProjModel.Gen.projections.gridshift
