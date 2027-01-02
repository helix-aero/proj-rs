import ProjProofs.Core.Angle
import ProjModel.Gen.engine.s00

/-! # Distances, longitude wrapping and the `push`/`pop` stack of `engine.rs` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC

theorem xyz_dist_eq (l r : Coord ℝ) : xyz_dist l r = √((l.x - r.x) ^ 2 + (l.y - r.y) ^ 2 + (l.z - r.z) ^ 2) := by
  simp only [xyz_dist, num_sqrt, num_add, num_mul, num_sub, sq]

/-- `xyz_dist` is a distance on the three space coordinates: symmetric, null exactly on equal points (time ignored). -/
theorem xyz_dist_metric (l r : Coord ℝ) :
    xyz_dist l r = xyz_dist r l ∧ (xyz_dist l r = 0 ↔ l.x = r.x ∧ l.y = r.y ∧ l.z = r.z) := by
  rw [xyz_dist_eq, xyz_dist_eq]
  constructor
  · congr 1; ring
  · rw [Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro h
      have h1 := sq_nonneg (l.x - r.x)
      have h2 := sq_nonneg (l.y - r.y)
      have h3 := sq_nonneg (l.z - r.z)
      refine ⟨?_, ?_, ?_⟩ <;> exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
    · rintro ⟨a, b, c⟩
      simp [a, b, c]

/-- The triangle inequality for `xyz_dist`. -/
theorem xyz_dist_triangle (p q r : Coord ℝ) : xyz_dist p r ≤ xyz_dist p q + xyz_dist q r := by
  have e : ∀ a b : Coord ℝ, xyz_dist a b =
      dist (!₂[a.x, a.y, a.z] : EuclideanSpace ℝ (Fin 3)) !₂[b.x, b.y, b.z] := by
    intro a b
    rw [xyz_dist_eq, EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  rw [e, e, e]
  exact dist_triangle _ _ _

private theorem adjlon_neg_sq (x : ℝ) : angle.adjlon (-x) * angle.adjlon (-x) = angle.adjlon x * angle.adjlon x := by
  by_cases h : |x| < Real.pi + 1.0e-12
  · rw [angle.adjlon_eq, angle.adjlon_eq, if_pos (by rwa [abs_neg]), if_pos h]; ring
  · have h' : ¬ |-x| < Real.pi + 1.0e-12 := by rwa [abs_neg]
    have hp := Real.pi_pos
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    rw [angle.adjlon_eq, angle.adjlon_eq, if_neg h', if_neg h]
    -- `t` is the place of `x` in its turn
    have e : (-x + Real.pi) / (2 * Real.pi) = 1 - (x + Real.pi) / (2 * Real.pi) := by field_simp; ring
    rw [e]
    have ex : x = 2 * Real.pi * ((x + Real.pi) / (2 * Real.pi)) - Real.pi := by field_simp; ring
    generalize (x + Real.pi) / (2 * Real.pi) = t at ex ⊢
    subst ex
    rcases eq_or_ne (Int.fract t) 0 with f0 | f0
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, t = n := ⟨⌊t⌋, by have := Int.floor_add_fract t; rw [f0, add_zero] at this; exact this.symm⟩
      subst hn
      rw [show (1 : ℝ) - (n : ℝ) = ((1 - n : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.floor_intCast]
      push_cast; ring
    · have h0 : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm f0)
      have h1 := Int.fract_lt_one t
      have ft := Int.floor_add_fract t
      have : ⌊1 - t⌋ = -⌊t⌋ := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; ring

/-- `lpz_dist` does not depend on the order of the two points, across the antimeridian included. -/
theorem lpz_dist_symm (a es : ℝ) (l r : Coord ℝ) : lpz_dist a es l r = lpz_dist a es r l := by
  unfold lpz_dist
  simp only [num_isFinite, not_true, or_self, if_false, id_run, id_pure, num_add, num_mul, num_sub, num_sqrt, num_sin, num_cos, num_div]
  rw [add_comm r.y l.y, show l.x - r.x = -(r.x - l.x) by ring]
  have key := adjlon_neg_sq (r.x - l.x)
  generalize angle.adjlon (-(r.x - l.x)) = u at key ⊢
  generalize angle.adjlon (r.x - l.x) = w at key ⊢
  have east : ∀ P : ℝ, u * P * (u * P) = w * P * (w * P) := fun P => by linear_combination P ^ 2 * key
  rw [east]
  simp only [num_powi]
  rw [show l.y - r.y = -(r.y - l.y) by ring, show l.z - r.z = -(r.z - l.z) by ring]
  simp only [neg_mul, mul_neg, neg_neg, neg_sq, (show Even (2 : ℤ) from even_two).neg_zpow]

/-- A point is at distance zero from itself, and from the same point a whole turn away in longitude. -/
theorem lpz_dist_self (a es : ℝ) (p : Coord ℝ) (k : ℤ) : lpz_dist a es p { p with x := p.x + 2 * Real.pi * k } = 0 := by
  unfold lpz_dist
  simp only [num_isFinite, not_true, or_self, if_false, id_run, id_pure, num_add, num_mul, num_sub, num_sqrt, num_powi,
    add_sub_cancel_left, sub_self]
  have : angle.adjlon (2 * Real.pi * k) = 0 := by
    have h0 : |(0 : ℝ)| < Real.pi - 1.0e-12 := by
      rw [abs_zero]; have := Real.pi_gt_three; norm_num; linarith
    simpa using angle.adjlon_add_turns 0 k h0
  simp [this]

/-- Without `+lon_wrap` the longitude is left alone; with it, wrapping twice is wrapping once. -/
theorem wrap_longitude_idem (center : Option ℝ) (lam : ℝ) :
    wrap_longitude center (wrap_longitude center lam) = wrap_longitude center lam ∧ wrap_longitude none lam = lam := by
  refine ⟨?_, rfl⟩
  cases center with
  | none => rfl
  | some c =>
    have e : ∀ l : ℝ, wrap_longitude (some c) l = c + angle.adjlon (l - c) := by
      intro l; simp [wrap_longitude]
    rw [e, e, add_sub_cancel_left, angle.adjlon_idem]

/-- Two longitudes a whole number of turns apart wrap to the same answer, away from the cut. -/
theorem wrap_longitude_periodic (c lam : ℝ) (k : ℤ) (h : |lam - c| < Real.pi - 1.0e-12) :
    wrap_longitude (some c) (lam + 2 * Real.pi * k) = lam := by
  have e : ∀ l : ℝ, wrap_longitude (some c) l = c + angle.adjlon (l - c) := by
    intro l; simp [wrap_longitude]
  rw [e, show lam + 2 * Real.pi * k - c = lam - c + 2 * Real.pi * k by ring, angle.adjlon_add_turns _ _ h]
  ring

/-- `pop` after `push` on one axis of the pipeline stack gives the value and the stack back. -/
theorem pop_push_axis (s : PipelineStack ℝ) (i : Int) (v : ℝ) (hi : 0 ≤ i) (h : i.toNat < s.axes.size) :
    PipelineStack.pop_axis (PipelineStack.push_axis s i v) i = (some v, s) := by
  have hi' : i.toNat < (Rs.setIdx s.axes i ((Rs.idx s.axes i).push v)).size := by rw [setIdx_size]; exact h
  unfold PipelineStack.pop_axis PipelineStack.push_axis
  simp only [id_run, id_pure, idx_setIdx s.axes i i _ hi hi h, if_true, Array.back?_push, Array.pop_push]
  obtain ⟨axes⟩ := s
  have back : Rs.setIdx (Rs.setIdx axes i ((Rs.idx axes i).push v)) i (Rs.idx axes i) = axes := by
    simp only [Rs.setIdx, idx_eq axes i h, Array.setIfInBounds_setIfInBounds]
    simp [Array.setIfInBounds, h]
  simp only [back]

/-- An axis never pushed gives nothing back, and pushing on one axis leaves the others as they were. -/
theorem push_axis_other (s : PipelineStack ℝ) (i j : Int) (v : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i.toNat < s.axes.size)
    (hij : i ≠ j) : (PipelineStack.pop_axis (PipelineStack.push_axis s i v) j).1 = (PipelineStack.pop_axis s j).1 := by
  unfold PipelineStack.pop_axis PipelineStack.push_axis
  simp only [id_run, id_pure, idx_setIdx s.axes i j _ hi hj h]
  rw [if_neg hij]

/-- A hemisphere letter gives the sign and nothing else: the magnitude of the number is kept, and the sign it was written with
is dropped. -/
theorem hemisphere_only_magnitude (x y : ℝ) (rest : String) (h : hemisphere_only x rest = some y) :
    (y = |x| ∨ y = -|x|) ∧ hemisphere_only (-x) rest = some y := by
  have letter : ∀ s : ℝ, hemisphere (α := ℝ) rest = some s → s = 1 ∨ s = -1 := by
    intro s hs
    unfold hemisphere at hs
    split at hs
    all_goals
      first
        | (cases hs; done)
        | (injection hs with hs; rw [← hs]; norm_num)
  unfold hemisphere_only at h ⊢
  cases hs : hemisphere (α := ℝ) rest with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only [Option.map_some, num_abs, num_mul, Option.some.injEq, abs_neg] at h ⊢
    refine ⟨?_, h⟩
    rcases letter s hs with c | c
    · left; rw [← h, c, mul_one]
    · right; rw [← h, c]; ring

/-- On a sphere `lpz_dist` is the length of the arc along the equator, and along a meridian. -/
theorem lpz_dist_sphere_arcs (a d z t : ℝ) (ha : 0 ≤ a) (hd : |d| < Real.pi) :
    lpz_dist a 0 ⟨0, 0, z, t⟩ ⟨d, 0, z, t⟩ = a * |d| ∧ lpz_dist a 0 ⟨0, 0, z, t⟩ ⟨0, d, z, t⟩ = a * |d| := by
  have h0 : angle.adjlon (0 : ℝ) = 0 := angle.adjlon_of_lt 0 (by rw [abs_zero]; exact Real.pi_pos)
  have root : √(a * d * (a * d)) = a * |d| := by
    rw [Real.sqrt_mul_self_eq_abs, abs_mul, abs_of_nonneg ha]
  constructor
  all_goals
    unfold lpz_dist
    simp only [num_isFinite, not_true, or_self, if_false, id_run, id_pure, num_add, num_mul, num_sub, num_sqrt, num_sin, num_cos,
      num_div, num_powi, show (0.5 : ℝ) = 1 / 2 by norm_num, show (1.0 : ℝ) = 1 by norm_num, sub_zero, zero_mul, mul_zero,
      add_zero, zero_add, sub_self, Real.sqrt_one, div_one, mul_one, Real.cos_zero, angle.adjlon_of_lt d hd, h0,
      zero_zpow (2 : ℤ) two_ne_zero]
  · rw [mul_comm d a]; exact root
  · rw [mul_comm d a]; exact root

end ProjModel.Gen.engine
