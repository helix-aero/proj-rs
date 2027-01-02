import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjProofs.Projections.ModelsDefmodel

/-! # `defmodel`: the forward pass of a one component model inside a grid cell -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC Real

/-- The cell index the evaluator picks, for a grid index `i + f` inside a grid of `w` samples. -/
theorem defm_cell_index (i w : ℤ) (f : ℝ) (i0 : 0 ≤ i) (i1 : i ≤ w - 2) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (last : f = 1 → i = w - 2) (hw : w < 2147483647) :
    Rs.imin (trunc_nonneg ((i : ℝ) + f)) (w - 2) = i := by
  have hi : (i : ℝ) ≤ (w : ℝ) - 2 := by exact_mod_cast i1
  have hw' : (w : ℝ) < 2147483647 := by exact_mod_cast hw
  rw [trunc_nonneg_floor _ (by linarith), Int.floor_intCast_add]
  unfold Rs.imin
  rcases eq_or_lt_of_le f1 with h | h
  · have := last h
    rw [h, Int.floor_one]
    omega
  · rw [Int.floor_eq_iff.mpr (show ((0 : ℤ) : ℝ) ≤ f ∧ f < ((0 : ℤ) : ℝ) + 1 by simpa using ⟨f0, h⟩)]
    omega

/-- The point `(x, y)` lies in the cell `(i, j)` of the grid `g`, at the fractions `(fx, fy)`. -/
structure DefmInCell (g : Grid ℝ) (x y : ℝ) (i j : ℤ) (fx fy : ℝ) : Prop where
  ex : (x - g.min_x) / g.res_x = i + fx
  ey : (y - g.min_y) / g.res_y = j + fy
  i0 : 0 ≤ i
  i1 : i ≤ g.width - 2
  j0 : 0 ≤ j
  j1 : j ≤ g.height - 2
  fx0 : 0 ≤ fx
  fx1 : fx ≤ 1
  fy0 : 0 ≤ fy
  fy1 : fy ≤ 1
  lastx : fx = 1 → i = g.width - 2
  lasty : fy = 1 → j = g.height - 2
  wmax : g.width < 2147483647
  hmax : g.height < 2147483647

/-- The bilinear weights at the fractions `(fx, fy)`. -/
def defmWeights (fx fy : ℝ) : Weights ℝ :=
  { m00 := (1 - fx) * (1 - fy), m10 := fx * (1 - fy), m01 := (1 - fx) * fy, m11 := fx * fy }

/-- The point is inside the bounds. -/
def DefmInside (b : Bounds ℝ) (x y : ℝ) : Prop := b.minx ≤ x ∧ x ≤ b.maxx ∧ b.miny ≤ y ∧ y ≤ b.maxy

theorem defm_bbox_inside (x y eps m : ℝ) (p : Pass) (b : Bounds ℝ) (he : 0 ≤ eps) (h : DefmInside b x y) :
    bbox_check x y p b eps m = (true, x, y) := by
  obtain ⟨a, b', c, d⟩ := h
  have : ((x ≥ b.minx - eps ∧ x ≤ b.maxx + eps) ∧ y ≥ b.miny - eps) ∧ y ≤ b.maxy + eps :=
    ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  simp only [bbox_check, id_run, id_pure, num_ge, num_le, num_sub, num_add]
  rw [if_pos this]

/-- **Vertical component, projected CRS.** Inside the model, the time window and a grid cell, a model of one vertical
component leaves `x`, `y` alone and adds to the height the time factor times the bilinear value of the four nodes. -/
theorem defm_vertical_forward (self : Evaluator ℝ) (c : Component ℝ) (bl : Bool) (set : GridSet ℝ) (g : Grid ℝ)
    (x y z t fx fy z00 z10 z01 z11 : ℝ) (i j : ℤ) (p : Pass)
    (hc : self.model.components = #[c]) (hs : self.slots = #[{ bilinear := bl, grid_set := some set }])
    (hg : self.geographic = false) (hh : self.horizontal_degree = false) (ha : self.addition = true)
    (hm : DefmInside (self.model.extent.normalized false) x y) (hk : DefmInside (c.extent.normalized false) x y)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (hf : c.time_function.evaluate_at t ≠ 0) (hd : c.displacement = .Vertical)
    (hgrid : set.grid_at x y = some g) (hcell : DefmInCell g x y i j fx fy)
    (n00 : g.z_offset i j = some z00) (n10 : g.z_offset (i + 1) j = some z10)
    (n01 : g.z_offset i (j + 1) = some z01) (n11 : g.z_offset (i + 1) (j + 1) = some z11) :
    self.forward x y z t p = some #[x, y, z + c.time_function.evaluate_at t *
      (z00 * ((1 - fx) * (1 - fy)) + z01 * ((1 - fx) * fy) + z10 * (fx * (1 - fy)) + z11 * (fx * fy))] := by
  unfold Evaluator.forward
  have ng : ¬ self.geographic = true := by simp [hg]
  have nt : ¬ (t < self.model.time_extent.first.decimal_year ∨ t > self.model.time_extent.last.decimal_year) := by
    push Not; exact ⟨t0, t1⟩
  have e5 : (0 : ℝ) ≤ 1.0e-5 := by norm_num
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have hx1 : min (max x (c.extent.normalized false).minx) (c.extent.normalized false).maxx = x := by
    rw [max_eq_left hk.1, min_eq_left hk.2.1]
  have hy1 : min (max y (c.extent.normalized false).miny) (c.extent.normalized false).maxy = y := by
    rw [max_eq_left hk.2.2.1, min_eq_left hk.2.2.2]
  have nw : ¬ (g.width < 2 ∨ g.height < 2) := by
    have := hcell.i0; have := hcell.i1; have := hcell.j0; have := hcell.j1; omega
  have ci := defm_cell_index i g.width fx hcell.i0 hcell.i1 hcell.fx0 hcell.fx1 hcell.lastx hcell.wmax
  have cj := defm_cell_index j g.height fy hcell.j0 hcell.j1 hcell.fy0 hcell.fy1 hcell.lasty hcell.hmax
  have nout : ¬ (((((i : ℝ) + fx < -1.0e-5 ∨ (j : ℝ) + fy < -1.0e-5) ∨
      (i : ℝ) + fx + 1.0 ≥ (g.width : ℝ) + 1.0e-5) ∨ (j : ℝ) + fy + 1.0 ≥ (g.height : ℝ) + 1.0e-5)) := by
    have a : (0 : ℝ) ≤ i := by exact_mod_cast hcell.i0
    have b : (0 : ℝ) ≤ j := by exact_mod_cast hcell.j0
    have c' : (i : ℝ) ≤ (g.width : ℝ) - 2 := by exact_mod_cast hcell.i1
    have d : (j : ℝ) ≤ (g.height : ℝ) - 2 := by exact_mod_cast hcell.j1
    have := hcell.fx0; have := hcell.fx1; have := hcell.fy0; have := hcell.fy1
    rw [one_lit]
    have e : (0 : ℝ) < 1.0e-5 := by norm_num
    push Not; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  simp only [hg, Bool.false_eq_true, if_false, defm_bbox_inside _ _ _ _ _ _ e5 hm, not_true_eq_false, nt,
    hc, hs, ← Array.forIn_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
    List.forIn_nil, defm_bbox_inside _ _ _ _ _ _ e5 hk, num_min, num_max, hx1, hy1, num_eq, z0, hf, hgrid, nw,
    num_sub, num_div, num_add, num_mul, num_neg, num_lt, num_ge, dim, num_ofInt, hcell.ex, hcell.ey, nout, ci, cj, hd,
    if_true, Cell.read, n00, n10, n01, n11, Option.map_some]
  simp [Cell.first, hh, ha, one_lit, z0]


/-- At the lower left node, the geocentric cell is the `enu` vector of that node's offsets, at longitude `-res_x/2`
and at the latitude of the node's row. -/
theorem defm_geocentric_cell_node (g : Grid ℝ) (j : ℤ) (c : Cell ℝ) :
    geocentric_cell g j c { m00 := 1, m10 := 0, m01 := 0, m11 := 0 } =
      enu (-sin (g.res_x / 2)) (cos (g.res_x / 2)) (sin (g.min_y + j * g.res_y)) (cos (g.min_y + j * g.res_y))
        c.c00.1 c.c00.2.1 := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  simp only [geocentric_cell, dim, num_ofInt, num_sin, num_cos, num_add, num_sub, num_mul, num_neg, num_div, two,
    one_mul, zero_mul, add_zero]

/-- How far the offsets rotated back with approximate sine and cosine `s1`, `c1` are from the node's offsets. -/
theorem defm_rotate_back (e n s0 c0 sh ch s1 c1 δ : ℝ) (p : s0 ^ 2 + c0 ^ 2 = 1) (q : sh ^ 2 + ch ^ 2 = 1)
    (hs : |sh - s1| ≤ δ) (hc : |ch - c1| ≤ δ) :
    let v := enu (-sh) ch s0 c0 e n
    |(-v.1) * (-s1) + v.2.1 * c1 - e| ≤ (|e| + |n|) * (2 * δ) ∧
    |((-v.1) * c1 - v.2.1 * (-s1)) * s0 + v.2.2 * c0 - n| ≤ (|e| + |n|) * (2 * δ) := by
  intro v
  have s01 : |s0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have sh1 : |sh| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have ch1 : |ch| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have d0 : 0 ≤ δ := (abs_nonneg _).trans hs
  have m : ∀ a b B : ℝ, |a| ≤ 1 → |b| ≤ B → |a * b| ≤ B := fun a b B ha hb => by
    rw [abs_mul]
    calc |a| * |b| ≤ 1 * B := mul_le_mul ha hb (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have A : |-(sh * (sh - s1)) - ch * (ch - c1)| ≤ 2 * δ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith [m sh _ δ sh1 hs, m ch _ δ ch1 hc]
  have B : |ch * (sh - s1) - sh * (ch - c1)| ≤ 2 * δ := by
    refine (abs_sub _ _).trans ?_
    linarith [m ch _ δ ch1 hs, m sh _ δ sh1 hc]
  have v1 : v.1 = -(e * -sh) - n * s0 * ch := by
    show (-e) * (-sh) - n * s0 * ch = _
    ring
  have v2 : v.2.1 = e * ch - n * s0 * -sh := rfl
  have v3 : v.2.2 = n * c0 := rfl
  have tri : ∀ a b X Y : ℝ, |X| ≤ 2 * δ → |Y| ≤ 2 * δ → |a| ≤ |e| → |b| ≤ |n| →
      |a * X + b * Y| ≤ (|e| + |n|) * (2 * δ) := by
    intro a b X Y hX hY ha hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul ha hX (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hb hY (abs_nonneg _) (abs_nonneg _))
  constructor
  · have E : (-v.1) * (-s1) + v.2.1 * c1 - e =
        e * (-(sh * (sh - s1)) - ch * (ch - c1)) + (n * s0) * (ch * (sh - s1) - sh * (ch - c1)) := by
      rw [v1, v2]; linear_combination e * q
    rw [E]
    refine tri _ _ _ _ A B le_rfl ?_
    rw [mul_comm]; exact m _ _ _ s01 le_rfl
  · have E : ((-v.1) * c1 - v.2.1 * (-s1)) * s0 + v.2.2 * c0 - n =
        (e * s0) * (-(ch * (sh - s1) - sh * (ch - c1))) + (n * s0 ^ 2) * (-(sh * (sh - s1)) - ch * (ch - c1)) := by
      rw [v1, v2, v3]; linear_combination (n * s0 ^ 2) * q + n * p
    rw [E]
    have h2 : |(n * s0 ^ 2)| ≤ |n| := by
      rw [mul_comm]
      refine m _ _ _ ?_ le_rfl
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg c0]
    have h1 : |e * s0| ≤ |e| := by
      rw [mul_comm]; exact m _ _ _ s01 le_rfl
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (e * s0), abs_mul (n * s0 ^ 2), add_mul, abs_neg]
    exact add_le_add (mul_le_mul h1 B (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul h2 A (abs_nonneg _) (abs_nonneg _))

/-- The series the evaluator uses on cells narrower than one degree are within `5/96 h^4` of sine and cosine. -/
theorem defm_small_angle (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |sin h - (h * (1 - 1 / 6 * (h * h)))| ≤ h ^ 4 * (5 / 96) ∧ |cos h - (1 - 0.5 * (h * h))| ≤ h ^ 4 * (5 / 96) := by
  have a : |h| ≤ 1 := by rwa [abs_of_nonneg h0]
  have s := sin_bound a
  have c := cos_bound a
  rw [abs_of_nonneg h0] at s c
  constructor
  · rw [show h * (1 - 1 / 6 * (h * h)) = h - h ^ 3 / 6 by ring]
    have : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one h0 h1 (by omega)
    have : (0 : ℝ) ≤ h ^ 4 := by positivity
    exact s.trans (by linarith)
  · rwa [show (1 : ℝ) - 0.5 * (h * h) = 1 - h ^ 2 / 2 by norm_num; ring]

private theorem loop_idle (x : ℝ) (P : ℝ → Prop) [DecidablePred P] (f : ℝ → ℝ) (h : ¬ P x) :
    forIn (m := Option) [0:Rs.loopFuel] x (fun _ s => if ¬ P s then pure (.done s) else pure (.yield (f s))) = some x := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have n : ∃ k, ([0:Rs.loopFuel] : Std.Legacy.Range).size = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by simp [Std.Legacy.Range.size, Rs.loopFuel])).symm⟩
  obtain ⟨k, hk⟩ := n
  rw [hk, List.range'_succ, List.forIn_cons, if_pos h]
  rfl

/-- **Geocentric bilinear at a grid node.** Geographic CRS, offsets in metres added (`addition`), one horizontal
component, the point at the lower left node `(i, j)` of a cell: the point moves by `east_north_to_lonlat` of offsets
`(de, dn)`, which are exactly the time factor times the node's offsets for `bilinear`, and for `geocentric_bilinear`
on cells at least one degree wide; on narrower cells they are within `(|E| + |N|) res_x^4 / 144` (times the factor). -/
theorem defm_node_forward (self : Evaluator ℝ) (c : Component ℝ) (bl : Bool) (set : GridSet ℝ) (g : Grid ℝ)
    (x y z t E N : ℝ) (i j : ℤ) (p : Pass)
    (hc : self.model.components = #[c]) (hs : self.slots = #[{ bilinear := bl, grid_set := some set }])
    (hg : self.geographic = true) (hh : self.horizontal_degree = false) (ha : self.addition = true)
    (hx : |x| ≤ 1e4)
    (hm : DefmInside (self.model.extent.normalized true) x y) (hk : DefmInside (c.extent.normalized true) x y)
    (t0 : self.model.time_extent.first.decimal_year ≤ t) (t1 : t ≤ self.model.time_extent.last.decimal_year)
    (hf : c.time_function.evaluate_at t ≠ 0) (hd : c.displacement = .Horizontal)
    (hgrid : set.grid_at x y = some g) (hcell : DefmInCell g x y i j 0 0)
    (rx : 0 < g.res_x) (ry : g.res_y ≠ 0)
    (n00 : g.easting_northing_offset i j = some (E, N))
    (n10 : (g.easting_northing_offset (i + 1) j).isSome) (n01 : (g.easting_northing_offset i (j + 1)).isSome)
    (n11 : (g.easting_northing_offset (i + 1) (j + 1)).isSome) :
    ∃ de dn : ℝ,
      self.forward x y z t p = some #[x + (east_north_to_lonlat (cos y) de dn self.a self.b self.es).1,
        y + (east_north_to_lonlat (cos y) de dn self.a self.b self.es).2, z] ∧
      (bl = true ∨ π / 180 ≤ g.res_x →
        de = c.time_function.evaluate_at t * E ∧ dn = c.time_function.evaluate_at t * N) ∧
      (g.res_x < π / 180 →
        |de - c.time_function.evaluate_at t * E| ≤
          |c.time_function.evaluate_at t| * ((|E| + |N|) * (g.res_x ^ 4 / 144)) ∧
        |dn - c.time_function.evaluate_at t * N| ≤
          |c.time_function.evaluate_at t| * ((|E| + |N|) * (g.res_x ^ 4 / 144))) := by
  obtain ⟨v10, h10⟩ := Option.isSome_iff_exists.mp n10
  obtain ⟨v01, h01⟩ := Option.isSome_iff_exists.mp n01
  obtain ⟨v11, h11⟩ := Option.isSome_iff_exists.mp n11
  have nt : ¬ (t < self.model.time_extent.first.decimal_year ∨ t > self.model.time_extent.last.decimal_year) := by
    push Not; exact ⟨t0, t1⟩
  have e10 : (0 : ℝ) ≤ 1.0e-10 := by norm_num
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have hx1 : min (max x (c.extent.normalized true).minx) (c.extent.normalized true).maxx = x := by
    rw [max_eq_left hk.1, min_eq_left hk.2.1]
  have hy1 : min (max y (c.extent.normalized true).miny) (c.extent.normalized true).maxy = y := by
    rw [max_eq_left hk.2.2.1, min_eq_left hk.2.2.2]
  have nw : ¬ (g.width < 2 ∨ g.height < 2) := by
    have := hcell.i0; have := hcell.i1; have := hcell.j0; have := hcell.j1; omega
  have ci := defm_cell_index i g.width 0 hcell.i0 hcell.i1 hcell.fx0 hcell.fx1 hcell.lastx hcell.wmax
  have cj := defm_cell_index j g.height 0 hcell.j0 hcell.j1 hcell.fy0 hcell.fy1 hcell.lasty hcell.hmax
  have nout : ¬ (((((i : ℝ) + 0 < -1.0e-10 ∨ (j : ℝ) + 0 < -1.0e-10) ∨
      (i : ℝ) + 0 + 1.0 ≥ (g.width : ℝ) + 1.0e-10) ∨ (j : ℝ) + 0 + 1.0 ≥ (g.height : ℝ) + 1.0e-10)) := by
    have a : (0 : ℝ) ≤ i := by exact_mod_cast hcell.i0
    have b : (0 : ℝ) ≤ j := by exact_mod_cast hcell.j0
    have c' : (i : ℝ) ≤ (g.width : ℝ) - 2 := by exact_mod_cast hcell.i1
    have d : (j : ℝ) ≤ (g.height : ℝ) - 2 := by exact_mod_cast hcell.j1
    rw [one_lit]
    have e : (0 : ℝ) < 1.0e-10 := by norm_num
    push Not; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have ynode : g.min_y + (j : ℝ) * g.res_y = y := by
    have := hcell.ey
    rw [add_zero, div_eq_iff ry] at this
    linarith
  have mx : |x| ≤ (MAX_WRAPPED_LONGITUDE : ℝ) := by
    refine hx.trans (le_of_eq ?_)
    unfold MAX_WRAPPED_LONGITUDE
    norm_num
  have b1 : ¬ (MAX_WRAPPED_LONGITUDE : ℝ) < (self.model.extent.normalized true).minx := by
    have := hm.1; have := le_abs_self x; linarith
  have b2 : ¬ (self.model.extent.normalized true).maxx < -(MAX_WRAPPED_LONGITUDE : ℝ) := by
    have := hm.2.1; have := neg_abs_le x; linarith
  have l1 : ¬ x < (self.model.extent.normalized true).minx - 1.0e-10 := by have := hm.1; linarith
  have l2 : ¬ (self.model.extent.normalized true).maxx + 1.0e-10 < x := by have := hm.2.1; linarith
  have L1 := loop_idle x (fun s => s < (self.model.extent.normalized true).minx - 1.0e-10) (fun s => s + 2.0 * π) l1
  have L2 := loop_idle x (fun s => (self.model.extent.normalized true).maxx + 1.0e-10 < s) (fun s => s - 2.0 * π) l2
  have deg : (DEG_TO_RAD : ℝ) = π / 180 := by
    unfold DEG_TO_RAD
    simp only [num_pi, num_div]
    norm_num
  unfold Evaluator.forward
  simp only [hg, if_true, num_abs, num_le, mx, not_true_eq_false, if_false, num_lt, num_gt, num_sub, num_add, num_mul,
    num_pi, num_neg, b1, b2, or_self]
  rw [L1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [L2]
  simp only [Option.bind_eq_bind, Option.bind_some, defm_bbox_inside _ _ _ _ _ _ e10 hm, not_true_eq_false, if_false, nt,
    hc, hs, ← Array.forIn_toList, Array.toList_zip, List.zip_cons_cons, List.zip_nil_left, List.forIn_cons,
    List.forIn_nil, defm_bbox_inside _ _ _ _ _ _ e10 hk, num_min, num_max, hx1, hy1, num_eq, z0, hf, hgrid, nw,
    num_sub, num_div, num_add, num_mul, num_neg, num_lt, num_ge, dim, num_ofInt, hcell.ex, hcell.ey, nout, ci, cj, hd,
    if_true, reduceCtorEq, hh, Bool.false_eq_true, Cell.read, n00, h10, h01, h11, Option.map_some]
  cases bl with
  | true =>
    refine ⟨c.time_function.evaluate_at t * E, c.time_function.evaluate_at t * N, ?_, fun _ => ⟨rfl, rfl⟩,
      fun _ => ?_⟩
    · simp [Cell.first, Cell.second, ha, hg, one_lit, z0]
    · have : (0 : ℝ) ≤ g.res_x ^ 4 / 144 := by positivity
      simp only [sub_self, abs_zero, and_self]
      positivity
  | false =>
    have w0 : ∀ k : ℤ, ((k : ℝ) + 0 - (k : ℝ)) = 0 := fun k => by ring
    have half : ((0 : ℝ) - 0.5) * g.res_x = -(g.res_x / 2) := by norm_num; ring
    simp only [w0, half, one_lit, sub_zero, mul_one, mul_zero, zero_mul, defm_geocentric_cell_node, ynode, num_sin,
      num_cos, deg, Bool.false_eq_true, if_false]
    by_cases small : g.res_x < π / 180
    · have h1 : g.res_x / 2 ≤ 1 := by
        have := pi_le_four; linarith
      obtain ⟨A, B⟩ := defm_small_angle (g.res_x / 2) (by linarith) h1
      have R := defm_rotate_back E N (sin y) (cos y) (sin (g.res_x / 2)) (cos (g.res_x / 2)) _ _ _
        (sin_sq_add_cos_sq y) (sin_sq_add_cos_sq _) A B
      have eq4 : 2 * ((g.res_x / 2) ^ 4 * (5 / 96)) ≤ g.res_x ^ 4 / 144 := by
        have : 0 ≤ g.res_x ^ 4 := by positivity
        nlinarith
      have half' : (6.0 : ℝ) = 6 := by norm_num
      have sm : (-(g.res_x / 2) * (1 - 1 / 6.0 * (-(g.res_x / 2) * -(g.res_x / 2)))) =
          -(g.res_x / 2 * (1 - 1 / 6 * (g.res_x / 2 * (g.res_x / 2)))) := by rw [half']; ring
      have cm : (1 - 0.5 * (-(g.res_x / 2) * -(g.res_x / 2))) = 1 - 0.5 * (g.res_x / 2 * (g.res_x / 2)) := by ring
      simp only [small, decide_true, if_true, sm, cm]
      set v := enu (-sin (g.res_x / 2)) (cos (g.res_x / 2)) (sin y) (cos y) E N with hv
      set s1 := g.res_x / 2 * (1 - 1 / 6 * (g.res_x / 2 * (g.res_x / 2))) with hs1
      set c1 := 1 - 0.5 * (g.res_x / 2 * (g.res_x / 2)) with hc1
      refine ⟨c.time_function.evaluate_at t * ((-v.1) * (-s1) + v.2.1 * c1),
        c.time_function.evaluate_at t * (((-v.1) * c1 - v.2.1 * (-s1)) * sin y + v.2.2 * cos y), ?_, fun h => ?_,
        fun _ => ?_⟩
      · simp [ha, hg, one_lit, z0]
      · rcases h with h | h
        · exact absurd h (by simp)
        · exact absurd small (not_lt.mpr h)
      · simp only [← mul_sub, abs_mul]
        have k := mul_le_mul_of_nonneg_left eq4 (add_nonneg (abs_nonneg E) (abs_nonneg N))
        exact ⟨mul_le_mul_of_nonneg_left (R.1.trans k) (abs_nonneg _),
          mul_le_mul_of_nonneg_left (R.2.trans k) (abs_nonneg _)⟩
    · simp only [small, decide_false, Bool.false_eq_true, if_false, sin_neg, cos_neg]
      have R := defm_rotate_back E N (sin y) (cos y) (sin (g.res_x / 2)) (cos (g.res_x / 2)) (sin (g.res_x / 2))
        (cos (g.res_x / 2)) 0 (sin_sq_add_cos_sq y) (sin_sq_add_cos_sq _) (by simp) (by simp)
      simp only [mul_zero, abs_nonpos_iff, sub_eq_zero] at R
      set v := enu (-sin (g.res_x / 2)) (cos (g.res_x / 2)) (sin y) (cos y) E N with hv
      set s1 := sin (g.res_x / 2) with hs1
      set c1 := cos (g.res_x / 2) with hc1
      refine ⟨c.time_function.evaluate_at t * ((-v.1) * (-s1) + v.2.1 * c1),
        c.time_function.evaluate_at t * (((-v.1) * c1 - v.2.1 * (-s1)) * sin y + v.2.2 * cos y), ?_, fun _ => ?_,
        fun h => h.elim⟩
      · simp [ha, hg, one_lit, z0]
      · exact ⟨congrArg _ R.1, congrArg _ R.2⟩

end ProjModel.Gen.projections.models.defmodel
