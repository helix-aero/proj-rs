import ProjProofs.Core.Geodesic

/-! # `geodesic`: units, crossings of the meridians, area reduction -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-- `degrees` and `radians` undo each other, both ways. -/
theorem degrees_radians (x : ℝ) : degrees (radians x) = x ∧ radians (degrees x) = x := by
  have h : (0.017453292519943296 : ℝ) ≠ 0 := by norm_num
  simp only [degrees, radians, DEG_TO_RAD, num_mul, num_div]
  constructor <;> field_simp

/-- The literal factor is `π / 180` to within `3e-19`. -/
theorem radians_near_pi (d : ℝ) : |radians d - d * (Real.pi / 180)| ≤ |d| * (3 / 10 ^ 19) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [radians, DEG_TO_RAD, num_mul]
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
  rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- A latitude within `[-90, 90]` is kept; any other is turned into NaN. -/
theorem lat_fix_spec (x : ℝ) : (|x| ≤ 90 → lat_fix x = x) ∧ (90 < |x| → lat_fix x = Num.nan) := by
  have q : (QD : ℝ) = 90 := by simp [QD]; norm_num
  simp only [lat_fix, q, num_abs, num_gt]
  exact ⟨fun h => if_neg (not_lt.mpr h), fun h => if_pos h⟩

private theorem turn_self (x : ℝ) (k : ℤ) (y : ℝ) (e : y = x - 360 * k) (hy : |y| ≤ 180) (hx : |x| < 180) : y = x := by
  rw [abs_le] at hy
  rw [abs_lt] at hx
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have : k = 0 := by
    have a : k < 1 := by exact_mod_cast h1
    have b : -1 < k := by exact_mod_cast h2
    omega
  simp [e, this]

/-- For longitudes inside `(-180, 180)` less than half a turn apart, `transit` counts the crossing of the
prime meridian: `1` eastward, `-1` westward, `0` otherwise. -/
theorem transit_spec (a b : ℝ) (ha : |a| < 180) (hb : |b| < 180) (hd : |b - a| < 180) :
    transit a b = if a < 0 ∧ 0 ≤ b then 1 else if 0 ≤ a ∧ b < 0 then -1 else 0 := by
  have na : ang_normalize a = a := by
    obtain ⟨h, k, e⟩ := ang_normalize_spec a
    exact turn_self a k _ e h ha
  have nb : ang_normalize b = b := by
    obtain ⟨h, k, e⟩ := ang_normalize_spec b
    exact turn_self b k _ e h hb
  have nd : (ang_diff a b).1 = b - a := by
    obtain ⟨h, ⟨k, e⟩, -⟩ := ang_diff_spec a b
    exact turn_self (b - a) k _ e h hd
  simp only [transit, na, nb, nd, zero_lit, num_gt, num_lt, num_ge, num_le, num_eq]
  rw [abs_lt] at ha hb hd
  by_cases h1 : a < 0 ∧ 0 ≤ b
  · rw [if_pos h1, if_pos ⟨by linarith [h1.1, h1.2], Or.inl h1⟩]
  rw [if_neg h1, if_neg]
  · by_cases h2 : 0 ≤ a ∧ b < 0
    · rw [if_pos h2, if_pos ⟨⟨by linarith [h2.1, h2.2], h2.1⟩, h2.2⟩]
    · rw [if_neg h2, if_neg]
      rintro ⟨⟨-, x⟩, y⟩; exact h2 ⟨x, y⟩
  · rintro ⟨x, y | ⟨y, z⟩⟩
    · exact h1 y
    · linarith

private theorem half_turn_parity (x : ℝ) :
    (if (!((decide (remainder_by x 720 ≥ 0)) && (decide (remainder_by x 720 < 360)))) then (1 : ℤ) else 0) = ⌊x / 360⌋ % 2 := by
  obtain ⟨h, k, e⟩ := remainder_by_spec x 720 (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = remainder_by x 720 := ⟨_, rfl⟩
  rw [← hr] at e h ⊢
  rw [abs_le] at h
  have hx : x / 360 = r / 360 + ((2 * k : ℤ) : ℝ) := by rw [e]; push_cast; ring
  rw [hx, Int.floor_add_intCast, Int.add_mul_emod_self_left]
  by_cases h0 : 0 ≤ r
  · by_cases h1 : r < 360
    · have : ⌊r / 360⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      simp [h0, h1, this]
    · have : ⌊r / 360⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      simp [h0, h1, this]
  · by_cases h2 : r = -360
    · have : ⌊r / 360⌋ = -1 := by rw [Int.floor_eq_iff, h2]; constructor <;> norm_num
      simp [h0, this]
    · have h3 : -360 < r := lt_of_le_of_ne (by linarith) (Ne.symm h2)
      have : ⌊r / 360⌋ = -1 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
      simp [h0, this]

/-- `transit_direct` is the change of parity of `⌊lon / 360⌋`, for any unrolled longitudes. -/
theorem transit_direct_spec (a b : ℝ) : transit_direct a b = ⌊b / 360⌋ % 2 - ⌊a / 360⌋ % 2 := by
  have m : (2.0 : ℝ) * 360 = 720 := by norm_num
  have t : (TD : ℝ) = 360 := by simp [TD]; norm_num
  rw [← half_turn_parity a, ← half_turn_parity b]
  simp only [transit_direct, num_mul, t, m, zero_lit, num_ge, num_le, num_lt]

/-- The reduced area is in the range asked, and is the area given (negated counter-clockwise), plus half the
ellipsoid for an odd number of crossings, up to a whole number of ellipsoid areas. -/
theorem area_reduce_spec (A area0 : ℝ) (c : ℤ) (o : Orientation) (r : AreaRange) (h : 0 < area0) :
    (match r with
      | .Signed => -(area0 / 2) < area_reduce A area0 c o r ∧ area_reduce A area0 c o r ≤ area0 / 2
      | .Unsigned => 0 ≤ area_reduce A area0 c o r ∧ area_reduce A area0 c o r < area0) ∧
    ∃ k : ℤ, area_reduce A area0 c o r =
      (if o = .CounterClockwise then -1 else 1) * (A + if Rs.bitAnd c 1 = 0 then 0 else area0 / 2) + k * area0 := by
  obtain ⟨b, k, e⟩ := remainder_by_spec A area0 h
  have m1 : (-1.0 : ℝ) = -1 := by norm_num
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  obtain ⟨d, hd⟩ : ∃ d, d = if Rs.bitAnd c 1 = 0 then 0 else area0 / 2 := ⟨_, rfl⟩
  rw [← hd]
  have step : ∃ a : ℝ, |a| ≤ area0 / 2 ∧ (∃ j : ℤ, a = (A + d) + j * area0) ∧
      a = (if Rs.bitAnd c 1 ≠ 0 then remainder_by A area0 + (if remainder_by A area0 < 0 then (1 : ℝ) else -1) * area0 / 2
        else remainder_by A area0) := by
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [abs_le] at b ⊢
      split_ifs <;> constructor <;> linarith [b.1, b.2]
    · by_cases hc : Rs.bitAnd c 1 = 0
      · rw [if_pos hc] at hd
        exact ⟨-k, by rw [if_neg (not_not.mpr hc), hd, e]; push_cast; ring⟩
      · rw [if_neg hc] at hd
        rw [if_pos hc]
        by_cases hr : remainder_by A area0 < 0
        · exact ⟨-k, by rw [if_pos hr, hd, e]; push_cast; ring⟩
        · exact ⟨-k - 1, by rw [if_neg hr, hd, e]; push_cast; ring⟩
  obtain ⟨a, ha, ⟨j, ej⟩, ea⟩ := step
  have fin : area_reduce A area0 c o r =
      (let a' := if o = .CounterClockwise then -a else a
       match r with
       | .Signed => if area0 / 2 < a' then a' - area0 else if a' ≤ -area0 / 2 then a' + area0 else a'
       | .Unsigned => if area0 ≤ a' then a' - area0 else if a' < 0 then a' + area0 else a') := by
    rw [ea]
    unfold area_reduce
    by_cases hc : Rs.bitAnd c 1 ≠ 0 <;> by_cases ho : o = Orientation.CounterClockwise <;> cases r <;>
      simp only [hc, ho, if_true, if_false, id_run, id_pure, num_add, num_sub, num_mul, num_div, num_neg, num_lt, num_le, num_gt,
        num_ge, m1, l1, l2, zero_lit, zero_add, mul_neg_one] <;> split_ifs <;> rfl
  have ha' : |if o = .CounterClockwise then -a else a| ≤ area0 / 2 := by split_ifs <;> simpa using ha
  obtain ⟨sg, hsg⟩ : ∃ sg : ℝ, sg = if o = .CounterClockwise then -1 else 1 := ⟨_, rfl⟩
  rw [← hsg]
  have ea' : (if o = .CounterClockwise then -a else a) =
      sg * (A + d) + ((if o = .CounterClockwise then -j else j : ℤ) : ℝ) * area0 := by
    by_cases ho : o = .CounterClockwise
    · rw [if_pos ho] at hsg ⊢; rw [if_pos ho, hsg, ej]; push_cast; ring
    · rw [if_neg ho] at hsg ⊢; rw [if_neg ho, hsg, ej]; ring
  obtain ⟨x, hx⟩ : ∃ x, x = if o = .CounterClockwise then -a else a := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = if o = .CounterClockwise then -j else j := ⟨_, rfl⟩
  rw [← hx, ← hn] at ea'
  rw [← hx] at ha'
  rw [fin, ← hx]
  rw [abs_le] at ha'
  cases r <;> dsimp only
  · split_ifs with c1 c2
    · linarith [ha'.2]
    · refine ⟨⟨by linarith [ha'.1], by linarith⟩, n + 1, by rw [ea']; push_cast; ring⟩
    · exact ⟨⟨by linarith, by linarith⟩, n, ea'⟩
  · split_ifs with c1 c2
    · linarith [ha'.2]
    · refine ⟨⟨by linarith [ha'.1], by linarith⟩, n + 1, by rw [ea']; push_cast; ring⟩
    · exact ⟨⟨by linarith, by linarith [ha'.2]⟩, n, ea'⟩

end ProjModel.Gen.geodesic
