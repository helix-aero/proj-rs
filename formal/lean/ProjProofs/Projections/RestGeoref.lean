import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.geotiff.georef.s02

/-! # GeoTIFF grids: where the first and last nodes are placed -/

namespace ProjModel.Gen.projections.gridshift.geotiff.georef

open Real LemmasB ProjModel.LotC

/-- The extent built from the node `(west, north)` (degrees), steps `sx`, `sy > 0` and `w`, `h` nodes. -/
noncomputable def nodesE7 (west north sx sy : ℝ) (w h : ℤ) :
    Except Unit (Gen.projections.gridshift.Extent ℝ) :=
  Gen.projections.gridshift.Extent.try_new .Geographic (west * (π / 180)) ((north - sy * ((w * 0 + h - 1 : ℤ) : ℝ)) * (π / 180))
    ((west + sx * ((w - 1 : ℤ) : ℝ)) * (π / 180)) (north * (π / 180)) (sx * (π / 180)) (sy * (π / 180))

variable (d0 d1 d2 d3 d4 : Gen.outside.Decoder) (w h : ℤ) (i j k X Y Z sx sy sz : ℝ)

/-- Pixel scale and tie point, no GeoKeys and no matrix (pixel is point, geographic): node `(i, j)` of the image is at
the tie point `(X, Y)`; the west and north nodes are `X - i sx` and `Y + j sy`, the far ones `(w-1)` and `(h-1)`
steps away. Sizes between 1 and `2^32`, `sy >= 0`. -/
theorem read_extent_pointE7 (hw : 1 ≤ w) (hw' : w ≤ 2 ^ 32) (hh : 1 ≤ h) (hh' : h ≤ 2 ^ 32) (hsy : 0 ≤ sy)
    (keys : tags.optional_u16s (α := ℝ) d0 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_KEYS (α := ℝ))) = .ok (none, d1))
    (matrix : tags.optional_f64s (α := ℝ) d1 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_MATRIX (α := ℝ))) = .ok (none, d2))
    (scale : tags.optional_f64s (α := ℝ) d2 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_PIXEL_SCALE (α := ℝ))) =
      .ok (some #[sx, sy, sz], d3))
    (tie : tags.optional_f64s (α := ℝ) d3 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_TIE_POINTS (α := ℝ))) =
      .ok (some #[i, j, k, X, Y, Z], d4)) :
    read_extent d0 w h = (nodesE7 (X - i * sx) (Y + j * sy) sx sy w h).map (fun e => ((e, false), d4)) := by
  have mx : Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (w - 1)) = w - 1 := by
    show max 0 (min (2 ^ 32 - 1) _) = _; omega
  have my : Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (h - 1)) = h - 1 := by
    show max 0 (min (2 ^ 32 - 1) _) = _; omega
  have hv : ¬ sy < 0 := not_lt.mpr hsy
  unfold read_extent nodesE7
  simp only [keys, matrix, scale, tie, mx, my, bind, Except.bind, pure, Except.pure, Option.filter, Rs.okOr]
  have z1 : (Int.ofNat #[sx, sy, sz].size) = 3 := rfl
  have z2 : (Int.ofNat #[i, j, k, X, Y, Z].size) = 6 := rfl
  have s0 : Rs.idx #[sx, sy, sz] 0 = sx := rfl
  have s1 : Rs.idx #[sx, sy, sz] 1 = sy := rfl
  have t0 : Rs.idx #[i, j, k, X, Y, Z] 0 = i := rfl
  have t1 : Rs.idx #[i, j, k, X, Y, Z] 1 = j := rfl
  have t3 : Rs.idx #[i, j, k, X, Y, Z] 3 = X := rfl
  have t4 : Rs.idx #[i, j, k, X, Y, Z] 4 = Y := rfl
  have fu : ∀ n : ℤ, (f64_u32 n : ℝ) = (n : ℝ) := fun _ => rfl
  have n180 : (180.0 : ℝ) = 180 := by norm_num
  simp only [z1, z2, s0, s1, t0, t1, t3, t4, fu, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true, ite_true]
  num_goal
  simp only [n180, abs_of_nonneg hsy, hv, decide_false, ite_false, ite_true, mul_zero, zero_mul, zero_add]
  generalize Gen.projections.gridshift.Extent.try_new (α := ℝ) _ _ _ _ _ _ _ = r
  cases r <;> rfl

/-- `PixelIsArea` (GeoKey 1025 = 1), otherwise as `read_extent_pointE7`: the nodes are the pixel centres, half a step
east and half a step south of the pixel corners. -/
theorem read_extent_areaE7 (hw : 1 ≤ w) (hw' : w ≤ 2 ^ 32) (hh : 1 ≤ h) (hh' : h ≤ 2 ^ 32) (hsy : 0 ≤ sy)
    (keys : tags.optional_u16s (α := ℝ) d0 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_KEYS (α := ℝ))) = .ok (some #[1, 1, 0, 1, 1025, 0, 1, 1], d1))
    (matrix : tags.optional_f64s (α := ℝ) d1 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_MATRIX (α := ℝ))) = .ok (none, d2))
    (scale : tags.optional_f64s (α := ℝ) d2 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_PIXEL_SCALE (α := ℝ))) =
      .ok (some #[sx, sy, sz], d3))
    (tie : tags.optional_f64s (α := ℝ) d3 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_TIE_POINTS (α := ℝ))) =
      .ok (some #[i, j, k, X, Y, Z], d4)) :
    read_extent d0 w h = (nodesE7 (X - i * sx + sx / 2) (Y + j * sy - sy / 2) sx sy w h).map (fun e => ((e, false), d4)) := by
  have mx : Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (w - 1)) = w - 1 := by
    show max 0 (min (2 ^ 32 - 1) _) = _; omega
  have my : Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (h - 1)) = h - 1 := by
    show max 0 (min (2 ^ 32 - 1) _) = _; omega
  have hv : ¬ sy < 0 := not_lt.mpr hsy
  have k1 : ¬ ((Int.ofNat (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int).size < 4 ∨
      Int.tmod (Int.ofNat (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int).size) 4 ≠ 0) ∨
      Rs.idx (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int) 0 ≠ 1) := by decide
  unfold read_extent nodesE7
  simp only [keys, matrix, scale, tie, mx, my, bind, Except.bind, pure, Except.pure, Option.filter, Rs.okOr,
    if_neg k1]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999998 + 1 + 1 from rfl, List.range'_succ, List.forIn_cons,
    List.range'_succ]
  have c1 : (4 : Int) + 3 < Int.ofNat (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int).size := by decide
  have c2 : ¬ (4 : Int) + 4 + 3 < Int.ofNat (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int).size := by decide
  have v1 : Rs.idx (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int) 4 = 1025 := rfl
  have v2 : Rs.idx (#[1, 1, 0, 1, 1025, 0, 1, 1] : Array Int) (4 + 3) = 1 := rfl
  simp only [c1, c2, v1, v2, not_true_eq_false, not_false_eq_true, ite_false, ite_true, and_self,
    show ¬ (1025 : Int) = 1024 by decide, bind, Except.bind, pure, Except.pure, List.forIn_cons]
  have z1 : (Int.ofNat #[sx, sy, sz].size) = 3 := rfl
  have z2 : (Int.ofNat #[i, j, k, X, Y, Z].size) = 6 := rfl
  have s0 : Rs.idx #[sx, sy, sz] 0 = sx := rfl
  have s1 : Rs.idx #[sx, sy, sz] 1 = sy := rfl
  have t0 : Rs.idx #[i, j, k, X, Y, Z] 0 = i := rfl
  have t1 : Rs.idx #[i, j, k, X, Y, Z] 1 = j := rfl
  have t3 : Rs.idx #[i, j, k, X, Y, Z] 3 = X := rfl
  have t4 : Rs.idx #[i, j, k, X, Y, Z] 4 = Y := rfl
  have fu : ∀ n : ℤ, (f64_u32 n : ℝ) = (n : ℝ) := fun _ => rfl
  have n180 : (180.0 : ℝ) = 180 := by norm_num
  simp only [z1, z2, s0, s1, t0, t1, t3, t4, fu, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true, ite_true]
  num_goal
  simp only [n180, abs_of_nonneg hsy, hv, decide_false, ite_false, ite_true, mul_zero, zero_mul, zero_add]
  have h05 : (0.5 : ℝ) = 1 / 2 := by norm_num
  simp only [h05, show 1 / 2 * sx = sx / 2 by ring, show 1 / 2 * sy = sy / 2 by ring]
  generalize Gen.projections.gridshift.Extent.try_new (α := ℝ) _ _ _ _ _ _ _ = r
  cases r <;> rfl

end ProjModel.Gen.projections.gridshift.geotiff.georef
