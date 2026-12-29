import ProjProofs.Core.DatumOps

/-! # `datum_ops`: the two conventions, the pivot of Molodensky-Badekas, the reference epoch -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.datum_ops

open LotC

/-- `position_vector` and `coordinate_frame` are transposed of each other, with and without `+exact`. -/
theorem rotation_matrix_conventions (rx ry rz : ℝ) (a : AngleLaw) :
    asMatrix (rotation_matrix rx ry rz a .PositionVector) =
      (asMatrix (rotation_matrix rx ry rz a .CoordinateFrame)).transpose := by
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [asMatrix, rot_exact_cf, rot_exact_pv, rot_linear_cf, rot_linear_pv]

/-- To first order, changing the convention is changing the sign of the three angles. -/
theorem rotation_matrix_linear_signs (rx ry rz : ℝ) :
    rotation_matrix rx ry rz .Linear .PositionVector = rotation_matrix (-rx) (-ry) (-rz) .Linear .CoordinateFrame := by
  rw [rot_linear_pv, rot_linear_cf]; simp

/-- The reference point `(px, py, pz)` is the centre of Molodensky-Badekas: `molobadekas` folds it into the
translation, so it moves by `(x, y, z)` exactly, whatever the rotation and the scale. -/
theorem spatial_pivot (s rx ry rz x y z px py pz : ℝ) (a : AngleLaw) (c : Convention) :
    spatial_kernel (⟨x + px, y + py, z + pz, s, rx, ry, rz, px, py, pz, a, c⟩ : SpatialNow ℝ) px py pz .Forward =
      (px + x, py + y, pz + z) := by
  simp only [spatial_kernel, matvec, num_add, num_sub, num_mul, sub_self, mul_zero, add_zero, zero_add]
  simp only [add_comm]

/-- With no rotation and no scale, the shift is the translation `(x, y, z)`, whatever the reference point. -/
theorem spatial_translation (x y z px py pz u v w : ℝ) (a : AngleLaw) (c : Convention) :
    spatial_kernel (⟨x + px, y + py, z + pz, 0, 0, 0, 0, px, py, pz, a, c⟩ : SpatialNow ℝ) u v w .Forward =
      (u + x, v + y, w + z) := by
  cases a <;> cases c <;>
  · simp [spatial_kernel, matvec, rot_exact_cf, rot_exact_pv, rot_linear_cf, rot_linear_pv, one_lit]

/-- At the reference epoch the rates of a spatial transformation have no effect. -/
theorem EpochShift.apply_at_epoch (self : EpochShift ℝ) (coord : Gen.engine.Coord ℝ) (sense : Sense)
    (angles : AngleLaw) (c : Convention) (ppm dppm rx ry rz drx dry drz px py pz : ℝ)
    (hl : self.law = .Spatial angles c ppm dppm rx ry rz drx dry drz px py pz) (ht : coord.t = self.t_epoch) :
    self.apply coord sense =
      EpochShift.apply { self with dtx := 0, dty := 0, dtz := 0,
                                   law := .Spatial angles c ppm 0 rx ry rz 0 0 0 px py pz } coord sense := by
  cases sense <;>
    simp only [EpochShift.apply, EpochShift.observed_dt, hl, ht, num_isFinite, if_true, num_sub, num_add, num_mul,
      sub_self, mul_zero, zero_mul, add_zero]

/-- The batches use the precomputed matrix exactly when the transformation is spatial and has no rate at all. -/
theorem fixed_iff_static (shift : EpochShift ℝ) :
    (helmert_batch.Fixed.new shift).isSome = true ↔
      ∃ angles c ppm rx ry rz px py pz, shift.law = .Spatial angles c ppm 0 rx ry rz 0 0 0 px py pz ∧
        shift.dtx = 0 ∧ shift.dty = 0 ∧ shift.dtz = 0 := by
  unfold helmert_batch.Fixed.new
  cases hl : shift.law with
  | Planar => simp
  | Spatial angles c ppm dppm rx ry rz drx dry drz px py pz =>
    simp only [Id.run, num_eq, num_isFinite, Law.Spatial.injEq]
    split_ifs with hr
    · simp at hr
      simp only [pure, Option.isSome_none, Bool.false_eq_true, false_iff, zero_lit] at hr ⊢
      rintro ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, hp, _, _, _, ha, hb, hc, _⟩, hx, hy, hz⟩
      simp [hp, ha, hb, hc, hx, hy, hz] at hr
    · simp at hr
      simp only [pure, Option.isSome_some, true_iff, zero_lit] at hr ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      exact ⟨angles, c, ppm, rx, ry, rz, px, py, pz, by simp [h4, h5, h6, h7], h1, h2, h3⟩

end ProjModel.Gen.engine.datum_ops
