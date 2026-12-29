import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s00

/-! # `models/tinshift`: triangulated shifts -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

/-- The barycentric coordinates the code finds: they add up to one and give the point back from the corners. -/
theorem barycentric_spec (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (x y l1 l2 l3 : ℝ) (inside : Bool)
    (h : barycentric tin T cx cy x y inside = some (l1, l2, l3)) :
    l1 + l2 + l3 = 1 ∧
    tin.vertex (Rs.idx T 0) cx * l1 + tin.vertex (Rs.idx T 1) cx * l2 + tin.vertex (Rs.idx T 2) cx * l3 = x ∧
    tin.vertex (Rs.idx T 0) cy * l1 + tin.vertex (Rs.idx T 1) cy * l2 + tin.vertex (Rs.idx T 2) cy * l3 = y ∧
    (inside = true → -1.0e-10 ≤ l1 ∧ l1 ≤ 1 + 1.0e-10 ∧ -1.0e-10 ≤ l2 ∧ l2 ≤ 1 + 1.0e-10 ∧ -1.0e-10 ≤ l3) := by
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit,
    one_lit, EPS] at h
  split_ifs at h with h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  generalize tin.vertex (Rs.idx T 0) cx = x1 at *
  generalize tin.vertex (Rs.idx T 1) cx = x2 at *
  generalize tin.vertex (Rs.idx T 2) cx = x3 at *
  generalize tin.vertex (Rs.idx T 0) cy = y1 at *
  generalize tin.vertex (Rs.idx T 1) cy = y2 at *
  generalize tin.vertex (Rs.idx T 2) cy = y3 at *
  have hd : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) ≠ 0 := by
    intro h0; rw [h0] at h1; norm_num at h1
  refine ⟨by ring, by field_simp; ring, by field_simp; ring, ?_⟩
  intro hi
  push Not at h2
  have h3 := h2 hi
  exact ⟨h3.1.1.1.1, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩

/-- A triangle is refused only when it is flat, or when the point is out of it. -/
theorem barycentric_some (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (l1 l2 l3 : ℝ) (hs : l1 + l2 + l3 = 1) (inside : Bool)
    (hd : 1.0e-10 ≤ |(tin.vertex (Rs.idx T 1) cy - tin.vertex (Rs.idx T 2) cy) * (tin.vertex (Rs.idx T 0) cx - tin.vertex (Rs.idx T 2) cx) +
      (tin.vertex (Rs.idx T 2) cx - tin.vertex (Rs.idx T 1) cx) * (tin.vertex (Rs.idx T 0) cy - tin.vertex (Rs.idx T 2) cy)|)
    (hin : inside = true → 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3) :
    barycentric tin T cx cy
      (tin.vertex (Rs.idx T 0) cx * l1 + tin.vertex (Rs.idx T 1) cx * l2 + tin.vertex (Rs.idx T 2) cx * l3)
      (tin.vertex (Rs.idx T 0) cy * l1 + tin.vertex (Rs.idx T 1) cy * l2 + tin.vertex (Rs.idx T 2) cy * l3) inside =
      some (l1, l2, l3) := by
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit,
    one_lit, EPS]
  generalize tin.vertex (Rs.idx T 0) cx = x1 at *
  generalize tin.vertex (Rs.idx T 1) cx = x2 at *
  generalize tin.vertex (Rs.idx T 2) cx = x3 at *
  generalize tin.vertex (Rs.idx T 0) cy = y1 at *
  generalize tin.vertex (Rs.idx T 1) cy = y2 at *
  generalize tin.vertex (Rs.idx T 2) cy = y3 at *
  obtain rfl : l3 = 1 - l1 - l2 := by linarith
  have hd0 : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) ≠ 0 := by
    intro h0; rw [h0] at hd; norm_num at hd
  have e1 : ((y2 - y3) * (x1 * l1 + x2 * l2 + x3 * (1 - l1 - l2) - x3) + (x3 - x2) * (y1 * l1 + y2 * l2 + y3 * (1 - l1 - l2) - y3)) /
      ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l1 := by rw [div_eq_iff hd0]; ring
  have e2 : ((y3 - y1) * (x1 * l1 + x2 * l2 + x3 * (1 - l1 - l2) - x3) + (x1 - x3) * (y1 * l1 + y2 * l2 + y3 * (1 - l1 - l2) - y3)) /
      ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l2 := by rw [div_eq_iff hd0]; ring
  rw [e1, e2, if_neg (not_lt.mpr hd), if_neg]
  rintro ⟨hi, h⟩
  obtain ⟨a, b, c⟩ := hin hi
  apply h
  norm_num
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith

/-- `dist_segment` is the squared distance to the nearest point of the segment. -/
theorem dist_segment_spec (x y x1 y1 x2 y2 : ℝ) (hd : 0 < squared x1 y1 x2 y2) :
    (∀ t, 0 ≤ t → t ≤ 1 → dist_segment x y x1 y1 x2 y2 (squared x1 y1 x2 y2) ≤ squared x y (x1 + t * (x2 - x1)) (y1 + t * (y2 - y1))) ∧
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ dist_segment x y x1 y1 x2 y2 (squared x1 y1 x2 y2) = squared x y (x1 + t * (x2 - x1)) (y1 + t * (y2 - y1)) := by
  simp only [dist_segment, squared, num_le, num_ge, num_add, num_sub, num_mul, num_div, zero_lit, one_lit] at hd ⊢
  generalize hD : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) = D at *
  generalize hs : ((x - x1) * (x2 - x1) + (y - y1) * (y2 - y1)) / D = s
  rw [div_eq_iff hd.ne'] at hs
  have key : ∀ t, (x - (x1 + t * (x2 - x1))) * (x - (x1 + t * (x2 - x1))) + (y - (y1 + t * (y2 - y1))) * (y - (y1 + t * (y2 - y1))) =
      (x - x1) * (x - x1) + (y - y1) * (y - y1) + D * ((t - s) ^ 2 - s ^ 2) := by
    intro t; rw [← hD] at *; linear_combination (-2 * t) * hs
  have k1 : (x - x2) * (x - x2) + (y - y2) * (y - y2) = (x - x1) * (x - x1) + (y - y1) * (y - y1) + D * ((1 - s) ^ 2 - s ^ 2) := by
    rw [← key 1]; ring
  constructor
  · intro t h0 h1
    rw [key t]
    split_ifs with a b
    · nlinarith [mul_nonneg hd.le (mul_nonneg h0 (by linarith : 0 ≤ t - 2 * s))]
    · rw [k1]; nlinarith [mul_nonneg hd.le (mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 2 * s - 1 - t))]
    · rw [key s]; nlinarith [mul_nonneg hd.le (sq_nonneg (t - s))]
  · split_ifs with a b
    · exact ⟨0, le_refl _, zero_le_one, by ring⟩
    · exact ⟨1, zero_le_one, le_refl _, by ring⟩
    · push Not at a b
      exact ⟨s, a.le, b.le, rfl⟩

/-- The coordinates are unique: whatever writes the point with the same corners is what the code finds. -/
theorem barycentric_unique (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (l1 l2 l3 m1 m2 m3 : ℝ) (inside : Bool) (hs : l1 + l2 + l3 = 1)
    (h : barycentric tin T cx cy
      (tin.vertex (Rs.idx T 0) cx * l1 + tin.vertex (Rs.idx T 1) cx * l2 + tin.vertex (Rs.idx T 2) cx * l3)
      (tin.vertex (Rs.idx T 0) cy * l1 + tin.vertex (Rs.idx T 1) cy * l2 + tin.vertex (Rs.idx T 2) cy * l3) inside = some (m1, m2, m3)) :
    m1 = l1 ∧ m2 = l2 ∧ m3 = l3 := by
  simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit,
    one_lit, EPS] at h
  split_ifs at h with h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  generalize tin.vertex (Rs.idx T 0) cx = x1 at *
  generalize tin.vertex (Rs.idx T 1) cx = x2 at *
  generalize tin.vertex (Rs.idx T 2) cx = x3 at *
  generalize tin.vertex (Rs.idx T 0) cy = y1 at *
  generalize tin.vertex (Rs.idx T 1) cy = y2 at *
  generalize tin.vertex (Rs.idx T 2) cy = y3 at *
  obtain rfl : l3 = 1 - l1 - l2 := by linarith
  have hd : (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3) ≠ 0 := by
    intro h0; rw [h0] at h1; norm_num at h1
  have e1 : ((y2 - y3) * (x1 * l1 + x2 * l2 + x3 * (1 - l1 - l2) - x3) + (x3 - x2) * (y1 * l1 + y2 * l2 + y3 * (1 - l1 - l2) - y3)) /
      ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l1 := by rw [div_eq_iff hd]; ring
  have e2 : ((y3 - y1) * (x1 * l1 + x2 * l2 + x3 * (1 - l1 - l2) - x3) + (x1 - x3) * (y1 * l1 + y2 * l2 + y3 * (1 - l1 - l2) - y3)) /
      ((y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)) = l2 := by rw [div_eq_iff hd]; ring
  rw [e1, e2]
  exact ⟨rfl, rfl, rfl⟩

def colX (tin : Tin ℝ) (forward : Bool) : ℤ := if tin.horizontal = true ∧ ¬ forward = true then 2 else 0
def colY (tin : Tin ℝ) (forward : Bool) : ℤ := if tin.horizontal = true ∧ ¬ forward = true then 3 else 1

/-- Without a fallback, the search gives the first triangle of the file that holds the point, and nothing when none
does. -/
theorem find_triangle_eq (tin : Tin ℝ) (x y : ℝ) (forward : Bool) (hf : tin.fallback = .None) :
    find_triangle tin x y forward = tin.triangles.toList.findSome? fun T =>
      (barycentric tin T (colX tin forward) (colY tin forward) x y true).map fun l => (l.1, l.2.1, l.2.2, T) := by
  unfold find_triangle
  simp only [hf, if_true, ← Array.forIn_toList]
  induction tin.triangles.toList with
  | nil => rfl
  | cons T l ih =>
    rw [List.forIn_cons, List.findSome?_cons]
    cases hb : barycentric tin T (colX tin forward) (colY tin forward) x y true with
    | none =>
      simp only [Option.map_none]
      rw [← ih]
      simp only [colX, colY] at hb
      simp only [hb]
      rfl
    | some l =>
      simp only [colX, colY] at hb
      simp only [hb]
      rfl

/-- The shift there and back: when both searches end in the same triangle, the point comes back exactly, height
included. -/
theorem apply_round_trip (tin : Tin ℝ) (x y z x' y' z' l1 l2 l3 m1 m2 m3 : ℝ) (T : Array ℤ) (hh : tin.horizontal = true)
    (hb : tin.fallback = .None)
    (h1 : find_triangle tin x y true = some (l1, l2, l3, T)) (h2 : tin.apply x y z true = some (x', y', z'))
    (h3 : find_triangle tin x' y' false = some (m1, m2, m3, T)) : tin.apply x' y' z' false = some (x, y, z) := by
  have k1 : barycentric tin T 0 1 x y true = some (l1, l2, l3) := by
    rw [find_triangle_eq _ _ _ _ hb, List.findSome?_eq_some_iff] at h1
    obtain ⟨-, S, -, -, h, -⟩ := h1
    simp only [colX, colY, not_true, and_false, if_false, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a, b, c, h, rfl, rfl, rfl, rfl⟩ := h
    exact h
  have k3 : barycentric tin T 2 3 x' y' true = some (m1, m2, m3) := by
    rw [find_triangle_eq _ _ _ _ hb, List.findSome?_eq_some_iff] at h3
    obtain ⟨-, S, -, -, h, -⟩ := h3
    simp only [colX, colY, hh, Bool.false_eq_true, not_false_eq_true, and_self, if_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a, b, c, h, rfl, rfl, rfl, rfl⟩ := h
    exact h
  obtain ⟨s1, s2, s3, -⟩ := barycentric_spec _ _ _ _ _ _ _ _ _ _ k1
  unfold Tin.apply at h2 ⊢
  rw [h1] at h2
  rw [h3]
  simp only [Option.bind_eq_bind, Option.bind_some, hh, if_true, num_add, num_mul, num_sub, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl, rfl⟩ := barycentric_unique _ _ _ _ _ _ _ _ _ _ _ s1 k3
  simp only [Option.bind_eq_bind, Option.bind_some, hh, if_true, Bool.false_eq_true, if_false, num_add, num_mul, num_sub, Option.some.injEq, Prod.mk.injEq]
  refine ⟨s2, s3, ?_⟩
  split_ifs <;> ring

/-- A corner of a triangle goes to its image. -/
theorem corner (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (l : ℝ × ℝ × ℝ) (inside : Bool)
    (h : barycentric tin T cx cy (tin.vertex (Rs.idx T 0) cx) (tin.vertex (Rs.idx T 0) cy) inside = some l) : l = (1, 0, 0) := by
  obtain ⟨m1, m2, m3⟩ := l
  have := barycentric_unique tin T cx cy 1 0 0 m1 m2 m3 inside (by norm_num) (by simpa using h)
  simp [this.1, this.2.1, this.2.2]

end ProjModel.Gen.projections.models.tinshift
