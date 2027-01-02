import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.version
import ProjModel.Gen.api.metadata
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.crs.s00
import ProjModel.Gen.gie
import ProjModel.Gen.compat
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj_meta.s16

/-! # Small functions of numbers: versions, neighbours, flattening, integers -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Q4Numbers

open LotC

/-! ## Versions -/

/-- The number of a version orders versions as their three parts do, when minor and patch have two digits at most and the number fits 32 bits. -/
theorem q4_version_order (a b c a' b' c' : Int) (ha : 0 ≤ a ∧ a < 429496) (ha' : 0 ≤ a' ∧ a' < 429496) (hb : 0 ≤ b ∧ b < 100) (hc : 0 ≤ c ∧ c < 100) (hb' : 0 ≤ b' ∧ b' < 100)
    (hc' : 0 ≤ c' ∧ c' < 100) : Gen.version.compute (α := ℝ) a b c ≤ Gen.version.compute (α := ℝ) a' b' c' ↔
      a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c ≤ c'))) := by
  unfold Gen.version.compute Rs.imax Rs.imin; omega

/-- `at_least` says yes exactly for the versions that are not after 9.9.1. -/
theorem q4_at_least (a b c : Int) (hb : 0 ≤ b ∧ b < 100) (hc : 0 ≤ c ∧ c < 100) :
    Gen.version.at_least (α := ℝ) a b c = true ↔ a < 9 ∨ (a = 9 ∧ (b < 9 ∨ (b = 9 ∧ c ≤ 1))) := by
  have : (Gen.version.NUMBER (α := ℝ) : Int) = 90901 := by decide
  unfold Gen.version.at_least
  rw [decide_eq_true_iff, this]; unfold Gen.version.compute Rs.imax Rs.imin; omega

/-- The version the API writes is the text of `proj_info`. -/
theorem q4_version_text (path : String) : Gen.api.metadata.ProjVersion.fmt (α := ℝ) (Gen.api.metadata.proj_version (α := ℝ)) "" =
    .ok (Gen.proj.port_info (α := ℝ) path).version := by
  have : (Gen.proj.port_info (α := ℝ) path).version = "9.9.1" := rfl
  rw [this]; decide +kernel

/-! ## The neighbours of a number -/

/-- The number after `x` is above it and the one before is below; but for zero, the step is `2 ^ -53` of the size of `x`. -/
theorem q4_neighbours (x : ℝ) (h1 : x ≠ Num.infinity) (h2 : -x ≠ Num.infinity) :
    Gen.compat.next_down x < x ∧ x < Gen.compat.next_up x ∧ (x ≠ 0 → Gen.compat.next_up x - x = |x| * 1.1102230246251568e-16 ∧
      x - Gen.compat.next_down x = |x| * 1.1102230246251568e-16) := by
  have up : ∀ x : ℝ, x ≠ Num.infinity → Gen.compat.next_up x = if x = 0 then (Num.ofBits (1 : Int) : ℝ) else x + |x| * 1.1102230246251568e-16 := by
    intro x h1
    have l0 : (0.0 : ℝ) = 0 := by norm_num
    unfold Gen.compat.next_up
    simp only [num_isNan, num_eq, num_ofScientific, l0, h1, Bool.false_eq_true, or_self, ite_false, id_run, id_pure, num_add, num_mul, num_abs]
  have down : Gen.compat.next_down x = -(Gen.compat.next_up (-x)) := rfl
  have tiny : (0 : ℝ) < Num.ofBits (1 : Int) := by
    show (0 : ℝ) < Real'.ofBits 52 1023 1
    unfold Real'.ofBits; norm_num
  rw [down, up x h1, up (-x) h2]
  by_cases hx : x = 0
  · subst hx; simp only [neg_zero, ite_true, ne_eq, not_true_eq_false, false_implies, and_true]
    exact ⟨by linarith, tiny⟩
  · have hq : 0 < |x| * (1.1102230246251568e-16 : ℝ) := mul_pos (abs_pos.2 hx) (by norm_num)
    rw [ite_eq_right hx, ite_eq_right (by simpa using hx), abs_neg]
    exact ⟨by linarith, by linarith, fun _ => ⟨by ring, by ring⟩⟩

/-! ## The ellipsoid -/

/-- `n = (a - b) / (a + b)`, from the eccentricity of the ellipsoid of half axes `a` and `b`. -/
theorem q4_third_flattening (a b e : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ e) (h : e ^ 2 = 1 - (b / a) ^ 2) :
    Gen.ellipsoid.third_flattening e = (a - b) / (a + b) := by
  have q0 : 0 ≤ b / a := by positivity
  have e1 : e ≤ 1 := by nlinarith [sq_nonneg (b / a)]
  have hs : Real.sin (Real.arcsin e) = e := Real.sin_arcsin (by linarith) e1
  have hc : Real.cos (Real.arcsin e) = b / a := by
    rw [Real.cos_arcsin, h]; rw [show 1 - (1 - (b / a) ^ 2) = (b / a) ^ 2 by ring]; exact Real.sqrt_sq q0
  have ht : Real.tan (Real.arcsin e / 2) ^ 2 = (1 - b / a) / (1 + b / a) := by
    have c1 : Real.cos (Real.arcsin e / 2) ^ 2 = (1 + b / a) / 2 := by
      have := Real.cos_sq (Real.arcsin e / 2)
      rw [show 2 * (Real.arcsin e / 2) = Real.arcsin e by ring, hc] at this
      rw [this]; ring
    have s1 : Real.sin (Real.arcsin e / 2) ^ 2 = (1 - b / a) / 2 := by
      have := Real.sin_sq_add_cos_sq (Real.arcsin e / 2); linarith
    rw [Real.tan_eq_sin_div_cos, div_pow, c1, s1]
    field_simp
  have : Gen.ellipsoid.third_flattening e = Real.tan (Real.arcsin e / 2) ^ 2 := by
    unfold Gen.ellipsoid.third_flattening
    simp; norm_num; ring
  rw [this, ht]
  field_simp

/-! ## Integers -/

/-- A code read as a number comes back the same, and a number out of the range of `i64` is held at its ends. -/
theorem q4_code_round_trip (n : Int) (x : ℝ) (h1 : -(2 ^ 63) ≤ n) (h2 : n ≤ 2 ^ 63 - 1) :
    Gen.crs.real_to_i64 (Gen.crs.i64_to_f64 (α := ℝ) n) = n ∧
      -(2 ^ 63) ≤ Gen.crs.real_to_i64 x ∧ Gen.crs.real_to_i64 x ≤ 2 ^ 63 - 1 :=
  ⟨satInt_int _ _ n h1 h2, satInt_range _ _ (by norm_num) x⟩

/-- `fmath::hypot` is the length of the vector, by both of its ways: the squares written out, and the function of the system for huge and tiny numbers. The signs and the
order do not matter. -/
theorem q4_hypot (x y : ℝ) : Gen.fmath.hypot x y = √(x ^ 2 + y ^ 2) ∧ Gen.fmath.hypot x y = Gen.fmath.hypot y x ∧ Gen.fmath.hypot (-x) y = Gen.fmath.hypot x y := by
  refine ⟨LemmasB.fmath_hypot x y, ?_, ?_⟩
  · rw [LemmasB.fmath_hypot, LemmasB.fmath_hypot, add_comm]
  · rw [LemmasB.fmath_hypot, LemmasB.fmath_hypot, neg_sq]

/-! ## Angles of a test file -/

/-- `deg_to_rad` changes the two angles only, and `to_degrees` gives them back. -/
theorem q4_deg_to_rad (c : Gen.engine.Coord ℝ) : (Gen.gie.deg_to_rad c).x = c.x * Real.pi / 180 ∧ (Gen.gie.deg_to_rad c).y = c.y * Real.pi / 180 ∧
    Rs.toDegrees (Gen.gie.deg_to_rad c).x = c.x ∧ Rs.toDegrees (Gen.gie.deg_to_rad c).y = c.y ∧
      (Gen.gie.deg_to_rad c).z = c.z ∧ (Gen.gie.deg_to_rad c).t = c.t := by
  have r : ∀ x : ℝ, Rs.toRadians x = x * Real.pi / 180 := fun x => by
    unfold Rs.toRadians; simp; norm_num; ring
  exact ⟨r _, r _, LemmasB.toDegrees_toRadians _, LemmasB.toDegrees_toRadians _, rfl, rfl⟩

/-! ## Epochs -/

/-- An epoch changes when both sides have one, they differ, and one of the two systems moves; the direction does not matter. -/
theorem q4_changes_epoch (f t : String) (s d : Option ℝ) :
    (Gen.proj_meta.changes_epoch f t (s, d) = true ↔ ∃ a b, s = some a ∧ d = some b ∧ a ≠ b ∧
      (Gen.proj_meta.has_point_motion (α := ℝ) f = true ∨ Gen.proj_meta.has_point_motion (α := ℝ) t = true)) ∧
      Gen.proj_meta.changes_epoch f t (s, d) = Gen.proj_meta.changes_epoch t f (d, s) := by
  have key : ∀ (f t : String) (s d : Option ℝ), (Gen.proj_meta.changes_epoch f t (s, d) = true ↔ ∃ a b, s = some a ∧ d = some b ∧ a ≠ b ∧
      (Gen.proj_meta.has_point_motion (α := ℝ) f = true ∨ Gen.proj_meta.has_point_motion (α := ℝ) t = true)) := by
    intro f t s d
    unfold Gen.proj_meta.changes_epoch
    cases s <;> cases d <;> simp
  refine ⟨key f t s d, ?_⟩
  rw [Bool.eq_iff_iff, key, key]
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4⟩; exact ⟨b, a, h2, h1, h3.symm, h4.symm⟩
  · rintro ⟨a, b, h1, h2, h3, h4⟩; exact ⟨b, a, h2, h1, h3.symm, h4.symm⟩

end ProjModel.Q4Numbers
