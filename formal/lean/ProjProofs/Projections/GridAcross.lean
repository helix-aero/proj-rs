import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: the inverse that goes from a grid to its neighbour -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The first guess leaves the grid of the point; the next grid, a parent grid or another file of `+grids`, gives the shift `s`
at the guess and at the point moved back by it. The inverse is the point moved back by `s`, height included. -/
theorem Generic.inverse_across_grids (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String) (c : engine.Coord ℝ)
    (set next : GridSet ℝ) (id nid : ℤ) (plan plan' : Plan) (nx ny nx' ny' : ℝ) (r s : Shift ℝ)
    (hp : plan_for set id kind self.model.interpolation self.model.height = some plan) (bil : plan.bilinear = true)
    (hz : normalize_xy (Rs.idx set.nodes id).extent c.x c.y = (nx, ny))
    (hs : g_interpolate set id (nx, ny) plan = some r)
    (out : g_interpolate set id (nx - r.x, ny - r.y) plan = none)
    (hf : find_typed sets kind (nx - r.x) (ny - r.y) = some (.At next nid))
    (other : ¬ (nid = id ∧ same_set set next = true))
    (hp' : plan_for next nid kind self.model.interpolation self.model.height = some plan')
    (hz' : normalize_xy (Rs.idx next.nodes nid).extent c.x c.y = (nx', ny'))
    (hs1 : g_interpolate next nid (nx - r.x, ny - r.y) plan' = some s)
    (hs2 : g_interpolate next nid (nx' - s.x, ny' - s.y) plan' = some s) :
    self.one sets kind .Full c .Inverse (.At set id) = .ok (⟨if (Rs.idx next.nodes nid).extent.geographic = true then
      angle.adjlon (nx' - s.x) else nx' - s.x, ny' - s.y, c.z - s.z, c.t⟩ : engine.Coord ℝ) := by
  unfold Generic.one
  dsimp only
  rw [hp]
  simp only [Rs.okOr, except_bind_ok, hz, hs, num_isFinite, not_true, or_self, if_false, Bool.false_eq_true, bil, if_true, num_sub]
  have tol : (0 : ℝ) * 0 + 0 * 0 ≤ TOL2 := by
    simp only [TOL2]; norm_num
  obtain ⟨n, hN⟩ : ∃ n, Rs.loopFuel = n + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN, Std.Legacy.Range.forIn_eq_forIn_range']
  have sz : (Std.Legacy.Range.size [0:n + 1 + 1 + 1]) = n + 1 + 1 + 1 := by simp [Std.Legacy.Range.size]
  rw [sz, List.range'_succ, List.range'_succ, List.range'_succ, List.forIn_cons]
  have back (g s e : ℝ) : g - (g + s - e) = e - s := by ring
  have zero (e s : ℝ) : e - s + s - e = 0 := by ring
  simp only [MAX_ITER, show ¬ ¬ ((10 : ℤ) > 0) by decide, if_false, out, num_add, num_sub, hf, if_neg other, hp', hz',
    except_pure, except_bind_ok]
  rw [List.forIn_cons]
  simp only [show ¬ ¬ ((10 - 1 : ℤ) > 0) by decide, if_false, hs1, num_isFinite, not_true, num_add, num_sub, num_mul, num_le, back,
    except_pure, except_bind_ok]
  split_ifs with near geo geo
  · simp only [except_bind_ok]; rw [if_neg (by decide)]; simp [geo, except_bind_ok]
  · simp only [except_bind_ok]; rw [if_neg (by decide)]; simp [geo, except_bind_ok]
  all_goals
    simp only [except_bind_ok]
    rw [List.forIn_cons]
    simp only [show ¬ ¬ ((10 - 1 - 1 : ℤ) > 0) by decide, if_false, hs2, num_isFinite, not_true, num_add, num_sub, num_mul, num_le, zero,
      sub_zero, if_pos tol, except_pure, except_bind_ok]
    rw [if_neg (by decide)]
    simp [geo, except_bind_ok]

end ProjModel.Gen.projections.gridshift
