import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # `gridshift`: a height-only generic shift there and back -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- A plan with no horizontal band never moves the point. -/
theorem g_interpolate_height_only (set : GridSet ℝ) (id : ℤ) (xy : ℝ × ℝ) (plan : Plan) (hx : plan.x = none) (hy : plan.y = none)
    (s : Shift ℝ) (h : g_interpolate set id xy plan = some s) : s.x = 0 ∧ s.y = 0 := by
  have fin : ∀ t : Shift ℝ, finish_shift t plan = t := by
    intro t; unfold finish_shift; simp [hx]
  have bil : ∀ ix iy fx fy, (g_bilinear (Rs.idx set.nodes id) ix iy fx fy plan).x = 0 ∧
      (g_bilinear (Rs.idx set.nodes id) ix iy fx fy plan).y = 0 := by
    intro ix iy fx fy
    unfold g_bilinear
    simp [hx, hy, fin, zero_lit]
  have biq : ∀ ix iy fx fy t, g_biquad (Rs.idx set.nodes id) ix iy fx fy plan = some t → t.x = 0 ∧ t.y = 0 := by
    intro ix iy fx fy t ht
    unfold g_biquad at ht
    simp only [hx, hy, fin, zero_lit] at ht
    cases hz : plan.z with
    | none => rw [hz] at ht; cases ht; exact ⟨rfl, rfl⟩
    | some z =>
      rw [hz] at ht
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at ht
      obtain ⟨v, -, ht⟩ := Option.bind_eq_some_iff.mp ht
      cases ht; exact ⟨rfl, rfl⟩
  unfold g_interpolate at h
  dsimp only at h
  generalize floor_i32 ((xy.1 - (Rs.idx set.nodes id).extent.west) * (Rs.idx set.nodes id).extent.inv_x) = i at h
  generalize floor_i32 ((xy.2 - (Rs.idx set.nodes id).extent.south) * (Rs.idx set.nodes id).extent.inv_y) = j at h
  obtain ⟨px, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨py, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hb : plan.bilinear = true
  · rw [if_pos hb] at h
    cases h
    exact bil _ _ _ _
  · rw [if_neg hb] at h
    split_ifs at h <;> exact biq _ _ _ _ _ h

/-- `gridshift` with a height-only grid: the inverse at the point the forward answers gives the point back. -/
theorem Generic.height_round_trip (self : Generic ℝ) (sets : Array (GridSet ℝ)) (kind : String) (set : GridSet ℝ) (id : ℤ)
    (c q : engine.Coord ℝ) (plan : Plan) (hp : plan_for set id kind self.model.interpolation self.model.height = some plan)
    (hx : plan.x = none) (hy : plan.y = none)
    (h : self.one sets kind .Vertical c .Forward (.At set id) = .ok q) :
    q.x = c.x ∧ q.y = c.y ∧ self.one sets kind .Vertical q .Inverse (.At set id) = .ok c := by
  unfold Generic.one at h ⊢
  dsimp only at h ⊢
  rw [hp] at h ⊢
  simp only [Rs.okOr, except_bind_ok] at h ⊢
  generalize hn : normalize_xy (Rs.idx set.nodes id).extent c.x c.y = n at h
  cases hg : g_interpolate set id (n.1, n.2) plan with
  | none => rw [hg] at h; cases h
  | some s =>
    rw [hg] at h
    obtain ⟨sx, sy⟩ := g_interpolate_height_only set id _ plan hx hy s hg
    simp only [num_isFinite, sx, sy, not_true, or_self, if_false, Bool.false_eq_true, not_false_eq_true, if_true, num_add, add_zero] at h
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [hn, hg, num_isFinite, sx, sy, not_true, or_self, if_false, if_true, num_sub, num_add, add_sub_cancel_right]
    rfl

end ProjModel.Gen.projections.gridshift
