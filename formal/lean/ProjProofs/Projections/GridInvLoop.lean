import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `hgridshift` inverse: the first approximation returned at a grid edge -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- The first guess leaves the grid and no grid of `+grids` holds it: the inverse answers `Ok` with that first guess,
the point minus the shift read at the point, although the forward cannot be applied there. -/
theorem GridInv.inverse_first_approximation (self : Horizontal ℝ) (sets : Array (GridSet ℝ)) (c c' : engine.Coord ℝ)
    (set : GridSet ℝ) (id : ℤ) (east north a b : ℝ) (hn : sets.all (fun s => s.null) = false) (he : sets.isEmpty = false)
    (hc : enter self.prepare .Inverse c = .ok c') (hf : find_horizontal sets c'.x c'.y = some (.At set id))
    (hz : h_normalize (Rs.idx set.nodes id).extent c'.x c'.y = (east, north))
    (hs : h_interpolate (Rs.idx set.nodes id) east north = some (a, b))
    (out : h_interpolate (Rs.idx set.nodes id) (east - a) (north - b) = none)
    (lost : find_horizontal sets (east - a + (Rs.idx set.nodes id).extent.west)
      (north - b + (Rs.idx set.nodes id).extent.south) = none) :
    self.apply sets c .Inverse = .ok (⟨angle.adjlon (east - a + (Rs.idx set.nodes id).extent.west),
      north - b + (Rs.idx set.nodes id).extent.south, c'.z, c'.t⟩ : engine.Coord ℝ) := by
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by simp [hn]), hc]
  simp only [except_bind_ok, he, Bool.false_eq_true, if_false, hf, hz, hs, not_true, num_sub]
  obtain ⟨n, hN⟩ : ∃ n, Rs.loopFuel = n + 1 := ⟨999999, rfl⟩
  rw [hN, Std.Legacy.Range.forIn_eq_forIn_range']
  have sz : (Std.Legacy.Range.size [0:n + 1]) = n + 1 := by simp [Std.Legacy.Range.size]
  rw [sz, List.range'_succ, List.forIn_cons]
  simp only [MAX_ITER, show ¬ ¬ ((10 : ℤ) > 0) by decide, if_false, out, num_add, num_sub, lost, except_pure,
    except_bind_ok]
  rfl

end ProjModel.Gen.projections.gridshift
