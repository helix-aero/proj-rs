import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `hgridshift`: forward and inverse where the shift is the same at both ends -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The forward adds the shift interpolated at the point to the coordinates that `enter` gives. -/
theorem Horizontal.forward_adds_shift (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ) (set : GridSet ℝ)
    (id : ℤ) (a b : ℝ) (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Forward c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hs : h_interpolate (Rs.idx set.nodes id) (h_normalize (Rs.idx set.nodes id).extent c'.x c'.y).1
      (h_normalize (Rs.idx set.nodes id).extent c'.x c'.y).2 = some (a, b)) :
    self.apply sets c .Forward = .ok { x := c'.x + a, y := c'.y + b, z := c'.z, t := c'.t } := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, hs]
  rfl

/-- Where the grid gives the same shift `(a, b)` at the point and at the point moved back by it, the inverse is that
moved point: the iteration stops on its first step. Its longitude is brought back by `adjlon`. -/
theorem Horizontal.inverse_of_locally_constant (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set : GridSet ℝ) (id : ℤ) (east north a b : ℝ) (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = (east, north))
    (hs : h_interpolate (Rs.idx set.nodes id) east north = some (a, b))
    (hs' : h_interpolate (Rs.idx set.nodes id) (east - a) (north - b) = some (a, b)) :
    self.apply sets c .Inverse = .ok (⟨angle.adjlon (east - a + (Rs.idx set.nodes id).extent.west),
      north - b + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, hz, hs, not_true, num_sub]
  have e1 : east - a + a - east = 0 := by ring
  have e2 : north - b + b - north = 0 := by ring
  have tol : (0 : ℝ) * 0 + 0 * 0 ≤ TOL2 := by
    simp only [TOL2]; norm_num
  obtain ⟨n, hN⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨999999, rfl⟩
  rw [hN, Std.Legacy.Range.forIn_eq_forIn_range']
  have sz : (Std.Legacy.Range.size [0:n + 1]) = n + 1 := by simp [Std.Legacy.Range.size]
  rw [sz, List.range'_succ, List.forIn_cons]
  simp only [MAX_ITER, show ¬ ¬ ((10 : ℤ) > 0) by decide, if_false, hs', num_add, num_sub, num_mul, num_le, e1, e2, sub_zero, if_pos tol]
  simp only [except_pure, except_bind_ok]
  rfl

/-- From a grid to its neighbour, a parent grid or another file of `+grids`: the first guess leaves the grid of the point, the next
grid gives the shift `(p, q)` at the guess and at the point moved back by it. The inverse is the point moved back by `(p, q)`,
the shift of the grid that holds the answer. -/
theorem Horizontal.inverse_across_grids (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set next : GridSet ℝ) (id nid : ℤ) (east north a b east' north' p q : ℝ)
    (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = (east, north))
    (hs : h_interpolate (Rs.idx set.nodes id) east north = some (a, b))
    (out : h_interpolate (Rs.idx set.nodes id) (east - a) (north - b) = none)
    (hf' : find_horizontal sets (east - a + (Rs.idx set.nodes id).extent.west) (north - b + (Rs.idx set.nodes id).extent.south) =
      some (.At next nid))
    (other : ¬ (nid = id ∧ same_set next set = true))
    (hz' : h_normalize (Rs.idx next.nodes nid).extent c'.x c'.y = (east', north'))
    (hs1 : h_interpolate (Rs.idx next.nodes nid)
      (east - a + (Rs.idx set.nodes id).extent.west - (Rs.idx next.nodes nid).extent.west)
      (north - b + (Rs.idx set.nodes id).extent.south - (Rs.idx next.nodes nid).extent.south) = some (p, q))
    (hs2 : h_interpolate (Rs.idx next.nodes nid) (east' - p) (north' - q) = some (p, q)) :
    self.apply sets c .Inverse = .ok (⟨angle.adjlon (east' - p + (Rs.idx next.nodes nid).extent.west),
      north' - q + (Rs.idx next.nodes nid).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, hz, hs, not_true, num_sub]
  have tol : (0 : ℝ) * 0 + 0 * 0 ≤ TOL2 := by
    simp only [TOL2]; norm_num
  obtain ⟨n, hN⟩ : ∃ n, Rs.loopFuel = n + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN, Std.Legacy.Range.forIn_eq_forIn_range']
  have sz : (Std.Legacy.Range.size [0:n + 1 + 1 + 1]) = n + 1 + 1 + 1 := by simp [Std.Legacy.Range.size]
  rw [sz, List.range'_succ, List.range'_succ, List.range'_succ, List.forIn_cons]
  have back (g s e : ℝ) : g - (g + s - e) = e - s := by ring
  have zero (e s : ℝ) : e - s + s - e = 0 := by ring
  simp only [MAX_ITER, show ¬ ¬ ((10 : ℤ) > 0) by decide, if_false, out, num_add, num_sub, hf', if_neg other, hz',
    except_pure, except_bind_ok]
  rw [List.forIn_cons]
  simp only [show ¬ ¬ ((10 - 1 : ℤ) > 0) by decide, if_false, hs1, num_add, num_sub, num_mul, num_le, back, except_pure, except_bind_ok]
  split_ifs with near
  · rfl
  · simp only [except_bind_ok]
    rw [List.forIn_cons]
    simp only [show ¬ ¬ ((10 - 1 - 1 : ℤ) > 0) by decide, if_false, hs2, num_add, num_sub, num_mul, num_le, zero, sub_zero, if_pos tol,
      except_pure, except_bind_ok]
    rfl

end ProjModel.Gen.projections.gridshift
