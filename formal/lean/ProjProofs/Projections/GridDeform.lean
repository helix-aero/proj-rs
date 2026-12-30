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

/-- The three samples of a node, zeros when the node has no weight: a helper, tied to the code by `bilinear3_eq`. -/
private noncomputable def corner (grid : public'.Grid ℝ) (bands : Array ℤ) (x y : ℤ) (weight : ℝ) :
    Except engine.TransformError (Array ℝ) := do
  let mut out := Array.replicate (Int.toNat (3 : Int)) (0.0 : ℝ)
  if Num.eq weight (0.0 : ℝ) then
    return out
  for t'4 in Rs.rangeI 0 (Rs.imin (Int.ofNat out.size) (Int.ofNat bands.size)) do
    let t'7 := t'4
    let band := Rs.idx bands t'4
    let t'8 ← Rs.okOr (Option.map (fun x => x) ((Gen.projections.gridshift.public'.Grid.value_at (α := ℝ) grid x y band).filter (fun (value : ℝ) => !(Gen.projections.gridshift.public'.Grid.is_nodata (α := ℝ) grid value (1.0 : ℝ))))) Gen.engine.TransformError.OutsideGrid
    out := Rs.setIdx out t'7 t'8
  return out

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
  let frct_x := grid_x - ((Gen.projections.models.deformation.dim (α := ℝ)) ix)
  let frct_y := grid_y - ((Gen.projections.models.deformation.dim (α := ℝ)) iy)
  let m10 := frct_x * ((1.0 : ℝ) - frct_y)
  let m11 := frct_x * frct_y
  let m01 := ((1.0 : ℝ) - frct_x) * frct_y
  let m00 := ((1.0 : ℝ) - frct_x) * ((1.0 : ℝ) - frct_y)
  let c00 ← corner grid bands ix iy m00
  let c10 ← corner grid bands ix2 iy m10
  let c01 ← corner grid bands ix iy2 m01
  let c11 ← corner grid bands ix2 iy2 m11
  let mix := fun (band : Int) => (((m00 * (Rs.idx c00 band)) + (m10 * (Rs.idx c10 band))) + (m01 * (Rs.idx c01 band))) + (m11 * (Rs.idx c11 band))
  return (mix (0 : Int), mix (1 : Int), mix (2 : Int))

private theorem bilinear3_eq (grid : public'.Grid ℝ) (lam phi : ℝ) (bands : Array ℤ) (hg : grid.extent.is_geographic = true) :
    bilinear3 grid lam phi bands = tail grid bands (column grid lam) (row grid phi) := by
  unfold bilinear3 column row tail corner
  dsimp only
  rw [if_neg (not_not.mpr hg)]
  by_cases c1 : lam < grid.extent.west <;> by_cases c2 : grid.extent.east < lam <;>
    simp only [num_lt, num_gt, num_sub, num_mul, num_add, num_div, num_pi, show (2.0 : ℝ) = 2 by norm_num, c1, c2, if_true, if_false] <;> rfl

/-- What the sample of a node is: read and valid when the node has a weight, zero when it has none. -/
def NodeRead (grid : public'.Grid ℝ) (x y band : ℤ) (weight a : ℝ) : Prop :=
  (weight ≠ 0 → grid.value_at x y band = some a ∧ grid.is_nodata a 1 = false) ∧ (weight = 0 → a = 0)

private theorem corner_read (grid : public'.Grid ℝ) (b0 b1 b2 x y : ℤ) (w : ℝ) (out : Array ℝ)
    (h : corner grid #[b0, b1, b2] x y w = .ok out) :
    NodeRead grid x y b0 w (Rs.idx out 0) ∧ NodeRead grid x y b1 w (Rs.idx out 1) ∧ NodeRead grid x y b2 w (Rs.idx out 2) := by
  unfold corner at h
  dsimp only at h
  by_cases hw : w = 0
  · rw [if_pos (by rw [zero_lit]; exact hw)] at h
    cases h
    have z : ∀ k : ℤ, k = 0 ∨ k = 1 ∨ k = 2 → Rs.idx (Array.replicate (Int.toNat (3 : Int)) (0.0 : ℝ)) k = 0 := by
      rintro k (rfl | rfl | rfl) <;> simp [Rs.idx, zero_lit]
    exact ⟨⟨fun n => absurd hw n, fun _ => z 0 (by simp)⟩, ⟨fun n => absurd hw n, fun _ => z 1 (by simp)⟩,
      ⟨fun n => absurd hw n, fun _ => z 2 (by simp)⟩⟩
  rw [if_neg (by rw [zero_lit]; exact hw)] at h
  have three : Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat (3 : ℤ)) (0.0 : ℝ)).size) (Int.ofNat (#[b0, b1, b2] : Array ℤ).size))
      = #[0, 1, 2] := by
    have : Rs.imin (Int.ofNat (Array.replicate (Int.toNat (3 : ℤ)) (0.0 : ℝ)).size) (Int.ofNat (#[b0, b1, b2] : Array ℤ).size) = 3 := by
      simp [Rs.imin]
    rw [this, rangeI_cons 0 3 (by norm_num), rangeI_cons (0 + 1) 3 (by norm_num), rangeI_cons (0 + 1 + 1) 3 (by norm_num),
      rangeI_nil (0 + 1 + 1 + 1) 3 (by norm_num)]
    rfl
  simp only [three, except_pure, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil] at h
  simp only [idx0, idx1, idx2, Option.map_id'] at h
  have known : ∀ b v, Rs.okOr ((grid.value_at x y b).filter fun value => !(grid.is_nodata value (1.0 : ℝ))) engine.TransformError.OutsideGrid = .ok v →
      grid.value_at x y b = some v ∧ grid.is_nodata v 1 = false := by
    intro b v hv
    rw [one_lit] at hv
    cases hs : grid.value_at x y b with
    | none => rw [hs] at hv; cases hv
    | some a =>
      rw [hs, Option.filter_some] at hv
      split_ifs at hv with hn
      · cases hv; exact ⟨rfl, by simpa using hn⟩
      · cases hv
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases h
  obtain ⟨t0, q0, hs⟩ := bind_eq_ok hs
  obtain ⟨v0, k0, q0⟩ := bind_eq_ok q0
  cases q0
  dsimp only at hs
  obtain ⟨t1, q1, hs⟩ := bind_eq_ok hs
  obtain ⟨v1, k1, q1⟩ := bind_eq_ok q1
  cases q1
  dsimp only at hs
  obtain ⟨t2, q2, hs⟩ := bind_eq_ok hs
  obtain ⟨v2, k2, q2⟩ := bind_eq_ok q2
  cases q2
  cases hs
  have r0 := known _ _ k0
  have r1 := known _ _ k1
  have r2 := known _ _ k2
  exact ⟨⟨fun _ => r0, fun n => absurd n hw⟩, ⟨fun _ => r1, fun n => absurd n hw⟩, ⟨fun _ => r2, fun n => absurd n hw⟩⟩

/-- An answer implies a geographic grid, a cell inside it and the next node (the last one repeated at the edge), and
each band is the bilinear combination of the four nodes, at the offsets of the point from the cell corner. A node with
a weight was read and is not nodata; a node without one counts for zero, whatever the file holds there. -/
theorem bilinear3_cell (grid : public'.Grid ℝ) (lam phi : ℝ) (b0 b1 b2 : ℤ) (r : ℝ × ℝ × ℝ)
    (h : bilinear3 grid lam phi #[b0, b1, b2] = .ok r) :
    grid.extent.is_geographic = true ∧
    ∃ ix iy ix2 iy2 : ℤ, (0 ≤ ix ∧ ix < grid.width) ∧ (0 ≤ iy ∧ iy < grid.height) ∧
      ix2 = min (ix + 1) (grid.width - 1) ∧ iy2 = min (iy + 1) (grid.height - 1) ∧
      ix = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) (column grid lam) ∧ iy = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) (row grid phi) ∧
      ∀ band v, (band = b0 ∧ v = r.1) ∨ (band = b1 ∧ v = r.2.1) ∨ (band = b2 ∧ v = r.2.2) →
        ∃ a b c d, NodeRead grid ix iy band ((1 - (column grid lam - ix)) * (1 - (row grid phi - iy))) a ∧
          NodeRead grid ix2 iy band ((column grid lam - ix) * (1 - (row grid phi - iy))) b ∧
          NodeRead grid ix iy2 band ((1 - (column grid lam - ix)) * (row grid phi - iy)) c ∧
          NodeRead grid ix2 iy2 band ((column grid lam - ix) * (row grid phi - iy)) d ∧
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
  have im : ∀ a b : ℤ, Rs.imin a b = min a b := fun a b => by unfold Rs.imin; omega
  have dx : (models.deformation.dim (α := ℝ) ix) = (ix : ℝ) := rfl
  have dy : (models.deformation.dim (α := ℝ) iy) = (iy : ℝ) := rfl
  simp only [im, dx, dy, one_lit, num_sub, num_mul] at h
  obtain ⟨c00, h00, h⟩ := bind_eq_ok h
  obtain ⟨c10, h10, h⟩ := bind_eq_ok h
  obtain ⟨c01, h01, h⟩ := bind_eq_ok h
  obtain ⟨c11, h11, h⟩ := bind_eq_ok h
  have r00 := corner_read _ _ _ _ _ _ _ _ h00
  have r10 := corner_read _ _ _ _ _ _ _ _ h10
  have r01 := corner_read _ _ _ _ _ _ _ _ h01
  have r11 := corner_read _ _ _ _ _ _ _ _ h11
  have eX : ix = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) X := ex
  have eY : iy = Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) Y := ey
  refine ⟨ix, iy, _, _, ⟨by omega, hr.1⟩, ⟨by omega, hr.2⟩, rfl, rfl, eX, eY, ?_⟩
  cases h
  rintro band v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨_, _, _, _, r00.1, r10.1, r01.1, r11.1, by simp only [bilinear, num_add, num_mul, Id.run_pure, one_lit]⟩
  · exact ⟨_, _, _, _, r00.2.1, r10.2.1, r01.2.1, r11.2.1, by simp only [bilinear, num_add, num_mul, Id.run_pure, one_lit]⟩
  · exact ⟨_, _, _, _, r00.2.2, r10.2.2, r01.2.2, r11.2.2, by simp only [bilinear, num_add, num_mul, Id.run_pure, one_lit]⟩

end ProjModel.Gen.projections.models.deformation_generic
