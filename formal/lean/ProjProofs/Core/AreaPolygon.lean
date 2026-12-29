import ProjProofs.Core.GeodPolygon
import ProjProofs.Core.GeodScalar
import ProjProofs.Core.GeodSeries

/-! # `geodesic`: range and sense of a polygon area -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-- Signed range: the clockwise area is the opposite of the counter-clockwise one, except at
half the ellipsoid, which both senses answer with `+area0/2`. -/
theorem areaK4_reduce_sense_signed (A area0 : ℝ) (c : ℤ) (h : 0 < area0) :
    area_reduce A area0 c .Clockwise .Signed + area_reduce A area0 c .CounterClockwise .Signed = 0 ∨
      (area_reduce A area0 c .Clockwise .Signed = area0 / 2 ∧
        area_reduce A area0 c .CounterClockwise .Signed = area0 / 2) := by
  obtain ⟨⟨a1, a2⟩, k, e⟩ := area_reduce_spec A area0 c .Clockwise .Signed h
  obtain ⟨⟨b1, b2⟩, m, f⟩ := area_reduce_spec A area0 c .CounterClockwise .Signed h
  have s : area_reduce A area0 c .Clockwise .Signed + area_reduce A area0 c .CounterClockwise .Signed
      = ((k + m : ℤ) : ℝ) * area0 := by
    rw [e, f, if_neg (by decide : Orientation.Clockwise ≠ .CounterClockwise), if_pos rfl]
    push_cast; ring
  have l : ((-1 : ℤ) : ℝ) < ((k + m : ℤ) : ℝ) := by
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) h.le
    push_cast at this s; linarith
  have u : ((k + m : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) h.le
    push_cast at this s; linarith
  rw [Int.cast_lt] at l u
  rcases (by omega : k + m = 0 ∨ k + m = 1) with z | z
  · left; rw [s, z]; simp
  · right; rw [z] at s; push_cast at s; constructor <;> linarith

/-- Unsigned range: the two senses share the ellipsoid between them (both zero for no area). -/
theorem areaK4_reduce_sense_unsigned (A area0 : ℝ) (c : ℤ) (h : 0 < area0) :
    (area_reduce A area0 c .Clockwise .Unsigned = 0 ∧ area_reduce A area0 c .CounterClockwise .Unsigned = 0) ∨
      area_reduce A area0 c .Clockwise .Unsigned + area_reduce A area0 c .CounterClockwise .Unsigned = area0 := by
  obtain ⟨⟨a1, a2⟩, k, e⟩ := area_reduce_spec A area0 c .Clockwise .Unsigned h
  obtain ⟨⟨b1, b2⟩, m, f⟩ := area_reduce_spec A area0 c .CounterClockwise .Unsigned h
  have s : area_reduce A area0 c .Clockwise .Unsigned + area_reduce A area0 c .CounterClockwise .Unsigned
      = ((k + m : ℤ) : ℝ) * area0 := by
    rw [e, f, if_neg (by decide : Orientation.Clockwise ≠ .CounterClockwise), if_pos rfl]
    push_cast; ring
  have l : ((-1 : ℤ) : ℝ) < ((k + m : ℤ) : ℝ) := by
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) h.le
    push_cast at this s; linarith
  have u : ((k + m : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
    by_contra n
    have := mul_le_mul_of_nonneg_right (not_lt.mp n) h.le
    push_cast at this s; linarith
  rw [Int.cast_lt] at l u
  rcases (by omega : k + m = 0 ∨ k + m = 1) with z | z
  · left; rw [z] at s; simp at s; constructor <;> linarith
  · right; rw [s, z]; simp

/-- What `compute` answers as the area of a closed polygon with clean accumulators. -/
theorem areaK4_compute_area (p : Polygon ℝ) (g : Geodesic ℝ) (A : ℝ) (hn : 2 ≤ p.num)
    (hp : p.polyline = false) (hA : p.area = #[A, 0]) :
    ∃ S c, ∀ o r, (p.compute g o r).area = some (area_reduce S g.ellipsoid_area c o r) := by
  refine ⟨A + (g.gen_inverse p.lat p.lon p.lat0 p.lon0
    (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_AREA (α := ℝ)))).big_s12,
    p.crossings + transit p.lon p.lon0, fun o r => ?_⟩
  have h' : ¬ p.num < 2 := by omega
  unfold Polygon.compute
  simp [h', hp, hA, acc_add_pair, area_reduce_acc_eq]

/-- The area `compute` answers for a closed polygon is in the range asked for. -/
theorem areaK4_compute_range (p : Polygon ℝ) (g : Geodesic ℝ) (A : ℝ) (hn : 2 ≤ p.num)
    (hp : p.polyline = false) (hA : p.area = #[A, 0]) (h0 : 0 < g.ellipsoid_area) (o : Orientation) :
    (∃ v, (p.compute g o .Signed).area = some v ∧ -(g.ellipsoid_area / 2) < v ∧ v ≤ g.ellipsoid_area / 2) ∧
      ∃ v, (p.compute g o .Unsigned).area = some v ∧ 0 ≤ v ∧ v < g.ellipsoid_area := by
  obtain ⟨S, c, e⟩ := areaK4_compute_area p g A hn hp hA
  exact ⟨⟨_, e o .Signed, (area_reduce_spec S _ c o .Signed h0).1⟩,
    ⟨_, e o .Unsigned, (area_reduce_spec S _ c o .Unsigned h0).1⟩⟩

/-- Asking `compute` for the other sense negates the signed area, except at half the ellipsoid. -/
theorem areaK4_compute_sense (p : Polygon ℝ) (g : Geodesic ℝ) (A : ℝ) (hn : 2 ≤ p.num)
    (hp : p.polyline = false) (hA : p.area = #[A, 0]) (h0 : 0 < g.ellipsoid_area) :
    ∃ v w, (p.compute g .Clockwise .Signed).area = some v ∧
      (p.compute g .CounterClockwise .Signed).area = some w ∧
      (v = -w ∨ (v = g.ellipsoid_area / 2 ∧ w = g.ellipsoid_area / 2)) := by
  obtain ⟨S, c, e⟩ := areaK4_compute_area p g A hn hp hA
  refine ⟨_, _, e _ _, e _ _, ?_⟩
  rcases areaK4_reduce_sense_signed S _ c h0 with z | z
  · exact Or.inl (eq_neg_of_add_eq_zero_left z)
  · exact Or.inr z

private theorem areaK4_fold (g : Geodesic ℝ) (l : List (ℝ × ℝ)) : ∀ p : Polygon ℝ, p.Clean →
    let q := l.foldl (fun p x => p.add_point g x.1 x.2) p
    q.Clean ∧ q.num = p.num + l.length ∧ q.polyline = p.polyline := by
  induction l with
  | nil => intro p h; exact ⟨h, by simp, rfl⟩
  | cons b t ih =>
    intro p h
    obtain ⟨s1, -, -, s4, -⟩ := add_point_step p g b.1 b.2
    obtain ⟨a, n, k⟩ := ih (p.add_point g b.1 b.2) (add_point_clean p g _ _ h)
    refine ⟨a, ?_, ?_⟩
    · rw [List.foldl_cons, n, s1, List.length_cons]; push_cast; ring
    · rw [List.foldl_cons, k, s4]

/-- The area `polygon_area` answers is in `(-S/2, S/2]`, `S` the area of the ellipsoid, for any
number of points. -/
theorem areaK4_polygon_area_range (g : Geodesic ℝ) (l : List (ℝ × ℝ)) (h0 : 0 < g.ellipsoid_area) :
    -(g.ellipsoid_area / 2) < (g.polygon_area l.toArray).1 ∧ (g.polygon_area l.toArray).1 ≤ g.ellipsoid_area / 2 := by
  have h : (g.polygon_area l.toArray).1 =
      ((l.foldl (fun p x => p.add_point g x.1 x.2) (Polygon.new PolygonKind.Polygon)).compute g
        Orientation.CounterClockwise AreaRange.Signed).area.getD 0.0 := by
    have hf : ∀ (l : List (ℝ × ℝ)) (s : Polygon ℝ),
        Id.run (forIn l s fun x s => (ForInStep.yield (s.add_point g x.1 x.2) : Id (ForInStep (Polygon ℝ)))) =
          l.foldl (fun p x => p.add_point g x.1 x.2) s := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons c l ih => intro s; rw [List.forIn_cons, List.foldl_cons]; exact ih _
    have e := hf l (Polygon.new PolygonKind.Polygon)
    simp only [id_run] at e
    simp [Geodesic.polygon_area, id_bind, e]
  obtain ⟨c, n, k⟩ := areaK4_fold g l _ (polygon_new_clean PolygonKind.Polygon)
  have pl : (Polygon.new PolygonKind.Polygon : Polygon ℝ).polyline = false := by simp [Polygon.new]
  rw [pl] at k
  rw [h]
  generalize l.foldl (fun p x => p.add_point g x.1 x.2) (Polygon.new PolygonKind.Polygon) = q at c k ⊢
  by_cases s : q.num < 2
  · rw [compute_short q g _ _ s, k]
    have z : (0.0 : ℝ) = 0 := by norm_num
    simp only [Bool.false_eq_true, if_false, Option.getD_some]
    constructor <;> linarith
  · obtain ⟨-, A, hA⟩ := c
    obtain ⟨⟨v, e, a, b⟩, -⟩ := areaK4_compute_range q g A (by omega) k hA h0 .CounterClockwise
    rw [e, Option.getD_some]; exact ⟨a, b⟩

/-- On a sphere made by `new`, the polygon area is in `(-2 pi a^2, 2 pi a^2]`. -/
theorem areaK4_polygon_area_sphere (a : ℝ) (ha : a ≠ 0) (l : List (ℝ × ℝ)) :
    -(2 * Real.pi * a ^ 2) < ((Geodesic.new a 0).polygon_area l.toArray).1 ∧
      ((Geodesic.new a 0).polygon_area l.toArray).1 ≤ 2 * Real.pi * a ^ 2 := by
  have e := (geodesic_new_sphere a).1
  have h0 : 0 < (Geodesic.new a 0).ellipsoid_area := by
    rw [e]; have := Real.pi_pos; positivity
  have := areaK4_polygon_area_range (Geodesic.new a 0) l h0
  rw [e, show 4 * Real.pi * a ^ 2 / 2 = 2 * Real.pi * a ^ 2 by ring] at this
  exact this

/-- `clear` leaves an empty polygon of the same kind, with clean accumulators. -/
theorem areaK4_clear (p : Polygon ℝ) :
    p.clear.num = 0 ∧ p.clear.crossings = 0 ∧ p.clear.polyline = p.polyline ∧ p.clear.Clean := by
  have e : p.clear = Polygon.new (if p.polyline = true then PolygonKind.Polyline else PolygonKind.Polygon) := rfl
  have k : p.clear.polyline = p.polyline := by
    rw [e]; cases h : p.polyline <;> simp [Polygon.new, h]
  obtain ⟨n, c, -⟩ := polygon_new_empty (if p.polyline = true then PolygonKind.Polyline else PolygonKind.Polygon)
  exact ⟨by rw [e]; exact n, by rw [e]; exact c, k, by rw [e]; exact polygon_new_clean _⟩

/-- A polyline built point by point: no area, and the perimeter is the sum of the geodesic legs,
without one back to the first point. -/
theorem areaK4_polyline_totals (g : Geodesic ℝ) (a : ℝ × ℝ) (t : List (ℝ × ℝ)) (o : Orientation) (r : AreaRange) :
    (((a :: t).foldl (fun p x => p.add_point g x.1 x.2) (Polygon.new PolygonKind.Polyline)).compute g o r) =
      ⟨t.length + 1, none, pathLength g (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) 0) a t⟩ := by
  obtain ⟨s1, s2, s3, s4, -⟩ := add_point_step (Polygon.new PolygonKind.Polyline) g a.1 a.2
  obtain ⟨n0, -, -⟩ := polygon_new_empty PolygonKind.Polyline
  have pl : (Polygon.new PolygonKind.Polyline : Polygon ℝ).polyline = true := by simp [Polygon.new]
  have P0 : ((Polygon.new PolygonKind.Polyline : Polygon ℝ).add_point g a.1 a.2).perimeter = #[0, 0] := by
    have : (Array.replicate 2 (0.0 : ℝ)) = #[0, 0] := by rw [zero_lit]; rfl
    simp [Polygon.add_point, Polygon.new, this]
  rw [pl] at s4
  rw [n0] at s1
  obtain ⟨a1, a2, -, -, -, a6⟩ := add_points_fold g t _ 0 (by rw [s1]; omega) P0
  have w : ((Polygon.new PolygonKind.Polyline : Polygon ℝ).add_point g a.1 a.2).want =
      Rs.bitOr (GEOD_DISTANCE (α := ℝ)) 0 := by simp [Polygon.want, s4]
  rw [s1] at a1
  rw [s4] at a2
  rw [s2, s3, w] at a6
  rw [List.foldl_cons]
  generalize t.foldl (fun p x => p.add_point g x.1 x.2)
    ((Polygon.new PolygonKind.Polyline).add_point g a.1 a.2) = q at a1 a2 a6 ⊢
  have n : q.num = t.length + 1 := by rw [a1]; ring
  rw [zero_add, Prod.mk.eta] at a6
  have z (v : ℝ) : Rs.idx #[v, 0] 0 = v := rfl
  by_cases s : q.num < 2
  · have e : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst e
    rw [compute_short q g _ _ s, a2, n]; simp [pathLength]
  · have s' : ¬ (t.length : ℤ) + 1 < 2 := n ▸ s
    unfold Polygon.compute
    simp [s', a2, a6, z, n]

end ProjModel.Gen.geodesic
