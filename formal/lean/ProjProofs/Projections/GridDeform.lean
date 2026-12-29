import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.deformation_generic.s08

/-! # `deformation_generic`: the bilinear sample of three bands -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.deformation_generic

open LotC ProjModel.Gen.projections.gridshift

/-- The column `bilinear3` reads at: the longitude moved by a turn when outside the extent. -/
noncomputable def column (grid : public'.Grid ℝ) (lam : ℝ) : ℝ :=
  if lam < grid.extent.west then (lam + 2 * Real.pi - grid.extent.west) / grid.extent.res_x
  else if grid.extent.east < lam then (lam - 2 * Real.pi - grid.extent.west) / grid.extent.res_x
  else (lam - grid.extent.west) / grid.extent.res_x

noncomputable def row (grid : public'.Grid ℝ) (phi : ℝ) : ℝ := (phi - grid.extent.south) / grid.extent.res_y

/-- The part of `bilinear3` after the grid coordinates: a helper, tied to the code by `bilinear3_eq`. -/
private noncomputable def tail (grid : public'.Grid ℝ) (bands : Array ℤ) (grid_x grid_y : ℝ) :
    Except engine.TransformError (ℝ × ℝ × ℝ) := do
  let t'1 ← (Gen.projections.models.deformation.index (α := ℝ)) ((Gen.projections.models.deformation.trunc_i32 (α := ℝ)) grid_x)
  let ix := t'1
  let t'2 ← (Gen.projections.models.deformation.index (α := ℝ)) ((Gen.projections.models.deformation.trunc_i32 (α := ℝ)) grid_y)
  let iy := t'2
  if (ix ≥ (Gen.projections.gridshift.public'.Grid.width (α := ℝ) grid)) ∨ (iy ≥ (Gen.projections.gridshift.public'.Grid.height (α := ℝ) grid)) then
    throw Gen.engine.TransformError.OutsideGrid
  let ix2 := Rs.imin (ix + (1 : Int)) ((Gen.projections.gridshift.public'.Grid.width (α := ℝ) grid) - (1 : Int))
  let iy2 := Rs.imin (iy + (1 : Int)) ((Gen.projections.gridshift.public'.Grid.height (α := ℝ) grid) - (1 : Int))
  let corner := (fun x y => (do
          let mut out := Array.replicate (Int.toNat (3 : Int)) (0.0 : ℝ)
          for t'4 in Rs.rangeI 0 (Rs.imin (Int.ofNat out.size) (Int.ofNat bands.size)) do
            let t'7 := t'4
            let band := Rs.idx bands t'4
            let t'8 ← Rs.okOr (Option.map (fun x => x) (Gen.projections.gridshift.public'.Grid.value_at (α := ℝ) grid x y band)) Gen.engine.TransformError.OutsideGrid
            out := Rs.setIdx out t'7 t'8
          return out))
  let t'9 ← corner ix iy
  let c00 := t'9
  let t'10 ← corner ix2 iy
  let c10 := t'10
  let t'11 ← corner ix iy2
  let c01 := t'11
  let t'12 ← corner ix2 iy2
  let c11 := t'12
  let frct_x := grid_x - ((Gen.projections.models.deformation.dim (α := ℝ)) ix)
  let frct_y := grid_y - ((Gen.projections.models.deformation.dim (α := ℝ)) iy)
  let m10 := frct_x * ((1.0 : ℝ) - frct_y)
  let m11 := frct_x * frct_y
  let m01 := ((1.0 : ℝ) - frct_x) * frct_y
  let m00 := ((1.0 : ℝ) - frct_x) * ((1.0 : ℝ) - frct_y)
  let mix := fun (band : Int) => (((m00 * (Rs.idx c00 band)) + (m10 * (Rs.idx c10 band))) + (m01 * (Rs.idx c01 band))) + (m11 * (Rs.idx c11 band))
  return (mix (0 : Int), mix (1 : Int), mix (2 : Int))

private theorem bilinear3_eq (grid : public'.Grid ℝ) (lam phi : ℝ) (bands : Array ℤ) (hg : grid.extent.is_geographic = true) :
    bilinear3 grid lam phi bands = tail grid bands (column grid lam) (row grid phi) := by
  unfold bilinear3 column row tail
  dsimp only
  rw [if_neg (not_not.mpr hg)]
  by_cases c1 : lam < grid.extent.west <;> by_cases c2 : grid.extent.east < lam <;>
    simp only [num_lt, num_gt, num_sub, num_mul, num_add, num_div, num_pi, show (2.0 : ℝ) = 2 by norm_num, c1, c2, if_true, if_false] <;> rfl

/-- An answer implies a geographic grid, a cell inside it and the next node (the last one repeated at the edge), and
each band is the bilinear combination of the four nodes read, at the offsets of the point from the cell corner. -/
theorem bilinear3_cell (grid : public'.Grid ℝ) (lam phi : ℝ) (b0 b1 b2 : ℤ) (r : ℝ × ℝ × ℝ)
    (h : bilinear3 grid lam phi #[b0, b1, b2] = .ok r) :
    grid.extent.is_geographic = true ∧
    ∃ ix iy ix2 iy2 : ℤ, (0 ≤ ix ∧ ix < grid.width) ∧ (0 ≤ iy ∧ iy < grid.height) ∧
      ix2 = min (ix + 1) (grid.width - 1) ∧ iy2 = min (iy + 1) (grid.height - 1) ∧
      ix = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) (column grid lam) ∧ iy = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) (row grid phi) ∧
      ∀ band v, (band = b0 ∧ v = r.1) ∨ (band = b1 ∧ v = r.2.1) ∨ (band = b2 ∧ v = r.2.2) →
        ∃ a b c d, grid.value_at ix iy band = some a ∧ grid.value_at ix2 iy band = some b ∧
          grid.value_at ix iy2 band = some c ∧ grid.value_at ix2 iy2 band = some d ∧
          v = bilinear (column grid lam - ix) (row grid phi - iy) a b c d := by
  by_cases hg : grid.extent.is_geographic = true
  swap
  · unfold bilinear3 at h
    dsimp only at h
    rw [if_pos hg] at h; cases h
  refine ⟨hg, ?_⟩
  rw [bilinear3_eq grid lam phi _ hg] at h
  generalize column grid lam = X at h ⊢
  generalize row grid phi = Y at h ⊢
  unfold tail at h
  obtain ⟨ix, hix, h⟩ := bind_eq_ok h
  obtain ⟨iy, hiy, h⟩ := bind_eq_ok h
  have idx : ∀ v i : ℤ, models.deformation.index (α := ℝ) v = .ok i → i = v ∧ 0 ≤ v := by
    intro v i hv
    unfold models.deformation.index at hv
    split_ifs at hv with c <;> cases hv
    exact ⟨rfl, c.1⟩
  obtain ⟨ex, px⟩ := idx _ _ hix
  obtain ⟨ey, py⟩ := idx _ _ hiy
  by_cases hr : ix ≥ grid.width ∨ iy ≥ grid.height
  · rw [if_pos hr] at h; cases h
  rw [if_neg hr] at h
  push Not at hr
  have three : Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat (3 : ℤ)) (0.0 : ℝ)).size) (Int.ofNat (#[b0, b1, b2] : Array ℤ).size))
      = #[0, 1, 2] := by
    have : Rs.imin (Int.ofNat (Array.replicate (Int.toNat (3 : ℤ)) (0.0 : ℝ)).size) (Int.ofNat (#[b0, b1, b2] : Array ℤ).size) = 3 := by
      simp [Rs.imin]
    rw [this, rangeI_cons 0 3 (by norm_num), rangeI_cons (0 + 1) 3 (by norm_num), rangeI_cons (0 + 1 + 1) 3 (by norm_num),
      rangeI_nil (0 + 1 + 1 + 1) 3 (by norm_num)]
    rfl
  simp only [three, except_pure, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil] at h
  simp only [idx0, idx1, idx2, Option.map_id'] at h
  have im : ∀ a b : ℤ, Rs.imin a b = min a b := fun a b => by unfold Rs.imin; omega
  simp only [im] at h
  cases hv00 : grid.value_at ix iy b0 with
  | none => simp [hv00, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v00 =>
  simp only [hv00, Rs.okOr, except_bind_ok] at h
  cases hv01 : grid.value_at ix iy b1 with
  | none => simp [hv01, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v01 =>
  simp only [hv01, Rs.okOr, except_bind_ok] at h
  cases hv02 : grid.value_at ix iy b2 with
  | none => simp [hv02, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v02 =>
  simp only [hv02, Rs.okOr, except_bind_ok] at h
  cases hv10 : grid.value_at (min (ix + 1) (grid.width - 1)) iy b0 with
  | none => simp [hv10, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v10 =>
  simp only [hv10, Rs.okOr, except_bind_ok] at h
  cases hv11 : grid.value_at (min (ix + 1) (grid.width - 1)) iy b1 with
  | none => simp [hv11, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v11 =>
  simp only [hv11, Rs.okOr, except_bind_ok] at h
  cases hv12 : grid.value_at (min (ix + 1) (grid.width - 1)) iy b2 with
  | none => simp [hv12, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v12 =>
  simp only [hv12, Rs.okOr, except_bind_ok] at h
  cases hv20 : grid.value_at ix (min (iy + 1) (grid.height - 1)) b0 with
  | none => simp [hv20, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v20 =>
  simp only [hv20, Rs.okOr, except_bind_ok] at h
  cases hv21 : grid.value_at ix (min (iy + 1) (grid.height - 1)) b1 with
  | none => simp [hv21, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v21 =>
  simp only [hv21, Rs.okOr, except_bind_ok] at h
  cases hv22 : grid.value_at ix (min (iy + 1) (grid.height - 1)) b2 with
  | none => simp [hv22, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v22 =>
  simp only [hv22, Rs.okOr, except_bind_ok] at h
  cases hv30 : grid.value_at (min (ix + 1) (grid.width - 1)) (min (iy + 1) (grid.height - 1)) b0 with
  | none => simp [hv30, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v30 =>
  simp only [hv30, Rs.okOr, except_bind_ok] at h
  cases hv31 : grid.value_at (min (ix + 1) (grid.width - 1)) (min (iy + 1) (grid.height - 1)) b1 with
  | none => simp [hv31, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v31 =>
  simp only [hv31, Rs.okOr, except_bind_ok] at h
  cases hv32 : grid.value_at (min (ix + 1) (grid.width - 1)) (min (iy + 1) (grid.height - 1)) b2 with
  | none => simp [hv32, Rs.okOr, except_bind_ok, except_bind_error] at h
  | some v32 =>
  simp only [hv32, Rs.okOr, except_bind_ok] at h
  have eX : ix = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) X := ex
  have eY : iy = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) Y := ey
  refine ⟨ix, iy, _, _, ⟨by omega, hr.1⟩, ⟨by omega, hr.2⟩, rfl, rfl, eX, eY, ?_⟩
  cases h
  have mix : ∀ a b c d : ℝ, (1.0 - (X - ↑ix)) * (1.0 - (Y - ↑iy)) * a + (X - ↑ix) * (1.0 - (Y - ↑iy)) * b
      + (1.0 - (X - ↑ix)) * (Y - ↑iy) * c + (X - ↑ix) * (Y - ↑iy) * d = bilinear (X - ix) (Y - iy) a b c d := by
    intro a b c d
    simp only [bilinear, id_run, id_pure, num_add, num_sub, num_mul, one_lit]
  rintro band v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨v00, v10, v20, v30, hv00, hv10, hv20, hv30, mix _ _ _ _⟩
  · exact ⟨v01, v11, v21, v31, hv01, hv11, hv21, hv31, mix _ _ _ _⟩
  · exact ⟨v02, v12, v22, v32, hv02, hv12, hv22, hv32, mix _ _ _ _⟩

end ProjModel.Gen.projections.models.deformation_generic
