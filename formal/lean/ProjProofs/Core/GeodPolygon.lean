import ProjProofs.Core.Geodesic

/-! # `geodesic`: accumulators and polygons -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-- Over the reals the accumulator holds the whole sum in its first word. -/
theorem acc_add_pair (a b y : ℝ) : acc_add #[a, b] y = #[a + b + y, 0] := by
  simp only [acc_add, id_run, id_pure, sumx_eq, idx0, idx1, num_eq, zero_lit, num_add]
  have e1 : Rs.setIdx (Rs.setIdx #[a, b] 0 (y + b + a)) 1 0 = #[y + b + a, 0] := rfl
  rw [e1]
  simp only [idx0, idx1]
  have h : y + b + a = a + b + y := by ring
  by_cases c : y + b + a = 0
  · erw [if_pos c]
    show #[(0 : ℝ), 0] = _
    rw [← h, c]
  · erw [if_neg c]
    show #[y + b + a, (0 : ℝ) + 0] = _
    rw [← h, add_zero]

/-- `acc_sum` is the exact sum of the two words and the term. -/
theorem acc_sum_pair (a b y : ℝ) : acc_sum #[a, b] y = a + b + y := by
  simp only [acc_sum, id_run, id_pure, acc_add_pair]; rfl

/-- `acc_rem` leaves the IEEE remainder of the first word, plus the second. -/
theorem acc_rem_pair (a b y : ℝ) : acc_rem #[a, b] y = #[remainder_by a y + b, 0] := by
  have e : Rs.setIdx #[a, b] 0 (remainder_by (Rs.idx #[a, b] 0) y) = #[remainder_by a y, b] := rfl
  simp only [acc_rem, id_run, id_pure, e, acc_add_pair, zero_lit, add_zero]

/-- On a clean accumulator, `area_reduce_acc` answers what `area_reduce` answers on the plain sum. -/
theorem area_reduce_acc_eq (A area0 : ℝ) (k : ℤ) (o : Orientation) (r : AreaRange) :
    (area_reduce_acc #[A, 0] area0 k o r).1 = area_reduce A area0 k o r := by
  have z (v : ℝ) : Rs.idx #[v, 0] 0 = v := rfl
  have neg (v : ℝ) : Rs.setIdx (Rs.setIdx #[v, 0] 0 (-v)) 1 (-(Rs.idx (Rs.setIdx #[v, 0] 0 (-v)) 1)) = #[-v, -0] := rfl
  have m1 : (-1.0 : ℝ) = -1 := by norm_num
  unfold area_reduce_acc area_reduce
  simp only [id_run, id_pure, acc_rem_pair, add_zero, z, num_mul, num_div, num_neg, num_lt, num_add]
  by_cases hk : Rs.bitAnd k 1 ≠ 0 <;> by_cases ho : o = Orientation.CounterClockwise <;> cases r <;>
    simp only [hk, ho, if_true, if_false, acc_add_pair, add_zero, z, neg, neg_zero, m1, mul_neg_one, not_false_eq_true, not_true_eq_false,
      id_run, id_pure, num_gt, num_ge, num_le, num_lt, num_neg, num_add, num_sub] <;>
    split_ifs <;> simp only [acc_add_pair, add_zero, z, sub_eq_add_neg, id_run, id_pure, num_add, num_neg] <;> rfl

/-- The accumulators of a polygon have no low word: true of every polygon built from `new`. -/
def Polygon.Clean (p : Polygon ℝ) : Prop := (∃ P, p.perimeter = #[P, 0]) ∧ ∃ A, p.area = #[A, 0]

theorem polygon_new_clean (k : PolygonKind) : (Polygon.new k : Polygon ℝ).Clean := by
  have : (Array.replicate (Int.toNat 2) (0.0 : ℝ)) = #[0, 0] := by rw [zero_lit]; rfl
  exact ⟨⟨0, this⟩, ⟨0, this⟩⟩

/-- A new polygon is empty, and only the kind asked for makes it a polyline. -/
theorem polygon_new_empty (k : PolygonKind) : (Polygon.new k : Polygon ℝ).num = 0 ∧ (Polygon.new k : Polygon ℝ).crossings = 0 ∧
    ((Polygon.new k : Polygon ℝ).polyline = true ↔ k = PolygonKind.Polyline) := by
  simp [Polygon.new]

/-- One more point each call, the point becomes the last one, the kind is kept. -/
theorem add_point_step (p : Polygon ℝ) (g : Geodesic ℝ) (lat lon : ℝ) :
    (p.add_point g lat lon).num = p.num + 1 ∧ (p.add_point g lat lon).lat = lat ∧ (p.add_point g lat lon).lon = lon ∧
      (p.add_point g lat lon).polyline = p.polyline ∧
      (p.add_point g lat lon).lat0 = (if p.num = 0 then lat else p.lat0) ∧
      (p.add_point g lat lon).lon0 = (if p.num = 0 then lon else p.lon0) := by
  unfold Polygon.add_point
  by_cases h : p.num = 0 <;> by_cases hp : p.polyline = true <;>
    simp [h, hp]

theorem add_point_clean (p : Polygon ℝ) (g : Geodesic ℝ) (lat lon : ℝ) (hc : p.Clean) : (p.add_point g lat lon).Clean := by
  obtain ⟨⟨P, hP⟩, ⟨A, hA⟩⟩ := hc
  unfold Polygon.add_point Polygon.Clean
  by_cases h : p.num = 0 <;> by_cases hp : p.polyline = true <;>
    simp [h, hp, hP, hA, acc_add_pair]

/-- `add_edge` does nothing before the first point; after it, one point and exactly the given length more. -/
theorem add_edge_step (p : Polygon ℝ) (g : Geodesic ℝ) (azi s : ℝ) :
    (p.num = 0 → p.add_edge g azi s = p) ∧
    (p.num ≠ 0 → (p.add_edge g azi s).num = p.num + 1 ∧ (p.add_edge g azi s).polyline = p.polyline ∧
      ∀ P, p.perimeter = #[P, 0] → (p.add_edge g azi s).perimeter = #[P + s, 0]) := by
  unfold Polygon.add_edge
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  by_cases hp : p.polyline = true <;> simp +contextual [h, hp, acc_add_pair]

theorem add_edge_clean (p : Polygon ℝ) (g : Geodesic ℝ) (azi s : ℝ) (hc : p.Clean) : (p.add_edge g azi s).Clean := by
  obtain ⟨⟨P, hP⟩, ⟨A, hA⟩⟩ := hc
  unfold Polygon.add_edge Polygon.Clean
  by_cases h : p.num = 0 <;> by_cases hp : p.polyline = true <;>
    simp [h, hp, hP, hA, acc_add_pair]

/-- The bits a polygon asks of `gen_inverse`: distance alone for a polyline, distance and area otherwise. -/
noncomputable def Polygon.want (p : Polygon ℝ) : ℤ := Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (if p.polyline = true then 0 else GEOD_AREA (α := ℝ))

/-- After the first point, each new point adds the length of the geodesic from the last one to the perimeter. -/
theorem add_point_perimeter (p : Polygon ℝ) (g : Geodesic ℝ) (lat lon P : ℝ) (hn : p.num ≠ 0) (hP : p.perimeter = #[P, 0]) :
    (p.add_point g lat lon).perimeter = #[P + (g.gen_inverse p.lat p.lon lat lon p.want).s12, 0] := by
  unfold Polygon.add_point Polygon.want
  by_cases hp : p.polyline = true <;> simp [hn, hp, hP, acc_add_pair]

/-- `test_point` answers what `compute` answers after `add_point`: number of points, area and perimeter. -/
theorem test_point_eq_compute (p : Polygon ℝ) (g : Geodesic ℝ) (lat lon : ℝ) (o : Orientation) (r : AreaRange)
    (hc : p.Clean) (hn : 0 ≤ p.num) : p.test_point g lat lon o r = (p.add_point g lat lon).compute g o r := by
  obtain ⟨⟨P, hP⟩, ⟨A, hA⟩⟩ := hc
  have z (v : ℝ) : Rs.idx #[v, 0] 0 = v := rfl
  by_cases h0 : p.num = 0
  · have e : (p.add_point g lat lon).num = 1 := by rw [(add_point_step p g lat lon).1, h0]; rfl
    have e' : (p.add_point g lat lon).polyline = p.polyline := (add_point_step p g lat lon).2.2.2.1
    have t : p.num + 1 = 1 := by omega
    have l : (1 : ℤ) < 2 := by norm_num
    unfold Polygon.test_point Polygon.compute
    simp only [e, e', t, l, if_true, id_run, id_pure]
  have h2 : ¬ p.num + 1 < 2 := by omega
  have h1 : ¬ p.num + 1 = 1 := by omega
  have r2 : Rs.rangeI 0 2 = #[0, 1] := by apply Array.ext'; simp [Rs.rangeI, List.range_succ]
  have r1 : Rs.rangeI 0 1 = #[0] := by apply Array.ext'; simp [Rs.rangeI, List.range_succ]
  unfold Polygon.test_point Polygon.compute Polygon.add_point
  by_cases hp : p.polyline = true
  · simp [h0, h1, h2, hp, hP, r1, z, acc_add_pair, id_bind]
  · simp [h0, h1, h2, hp, hP, hA, r2, z, acc_add_pair, acc_sum_pair, area_reduce_acc_eq, add_assoc, id_bind]

/-- With at least one point, `test_edge` answers what `compute` answers after `add_edge`. -/
theorem test_edge_eq_compute (p : Polygon ℝ) (g : Geodesic ℝ) (azi s : ℝ) (o : Orientation) (r : AreaRange)
    (hc : p.Clean) (hn : 0 < p.num) : p.test_edge g azi s o r = (p.add_edge g azi s).compute g o r := by
  obtain ⟨⟨P, hP⟩, ⟨A, hA⟩⟩ := hc
  have z (v : ℝ) : Rs.idx #[v, 0] 0 = v := rfl
  have h0 : p.num ≠ 0 := by omega
  have h2 : ¬ p.num + 1 < 2 := by omega
  have h1 : ¬ p.num + 1 = 1 := by omega
  unfold Polygon.test_edge Polygon.compute Polygon.add_edge
  by_cases hp : p.polyline = true
  · simp [h0, h1, h2, hp, hP, z, acc_add_pair]
  · simp [h0, h1, h2, hp, hP, hA, z, acc_add_pair, acc_sum_pair, area_reduce_acc_eq, add_assoc]

/-- Under two points there is nothing to measure: perimeter zero, area zero (none for a polyline). -/
theorem compute_short (p : Polygon ℝ) (g : Geodesic ℝ) (o : Orientation) (r : AreaRange) (h : p.num < 2) :
    p.compute g o r = ⟨p.num, if p.polyline then none else some 0, 0⟩ := by
  unfold Polygon.compute
  cases hp : p.polyline <;> simp [h, hp, zero_lit]

/-- The perimeter of a closed polygon is the accumulated length plus the geodesic back to the first point;
of a polyline, the accumulated length alone. -/
theorem compute_perimeter (p : Polygon ℝ) (g : Geodesic ℝ) (o : Orientation) (r : AreaRange) (P : ℝ) (h : 2 ≤ p.num)
    (hP : p.perimeter = #[P, 0]) :
    (p.compute g o r).num = p.num ∧ (p.compute g o r).perimeter =
      if p.polyline then P else
        P + (g.gen_inverse p.lat p.lon p.lat0 p.lon0 (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_AREA (α := ℝ)))).s12 := by
  have h' : ¬ p.num < 2 := by omega
  have z (v : ℝ) : Rs.idx #[v, 0] 0 = v := rfl
  unfold Polygon.compute
  cases hp : p.polyline <;> simp [h', hp, hP, z, acc_sum_pair]

/-- The length of the path from `a` through `l`, each leg asked of `gen_inverse` with the outputs `w`. -/
noncomputable def pathLength (g : Geodesic ℝ) (w : ℤ) : ℝ × ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | a, b :: t => (g.gen_inverse a.1 a.2 b.1 b.2 w).s12 + pathLength g w b t

theorem pathLength_concat (g : Geodesic ℝ) (w : ℤ) (l : List (ℝ × ℝ)) (z : ℝ × ℝ) : ∀ a,
    pathLength g w a (l ++ [z]) = pathLength g w a l +
      (g.gen_inverse (l.getLastD a).1 (l.getLastD a).2 z.1 z.2 w).s12 := by
  induction l with
  | nil => intro a; simp [pathLength]
  | cons b t ih => intro a; simp only [List.cons_append, pathLength, ih b, List.getLastD_cons]; ring

/-- Adding points one by one: the perimeter grows by the length of the path, the last point is the
current one and the first point stays. -/
theorem add_points_fold (g : Geodesic ℝ) (l : List (ℝ × ℝ)) : ∀ (p : Polygon ℝ) (P : ℝ), 0 < p.num → p.perimeter = #[P, 0] →
    let q := l.foldl (fun p x => p.add_point g x.1 x.2) p
    q.num = p.num + l.length ∧ q.polyline = p.polyline ∧ q.lat0 = p.lat0 ∧ q.lon0 = p.lon0 ∧
      (q.lat, q.lon) = l.getLastD (p.lat, p.lon) ∧ q.perimeter = #[P + pathLength g p.want (p.lat, p.lon) l, 0] := by
  induction l with
  | nil => intro p P _ hP; simp [pathLength, hP]
  | cons b t ih =>
    intro p P hn hP
    have h0 : p.num ≠ 0 := by omega
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := add_point_step p g b.1 b.2
    have e := add_point_perimeter p g b.1 b.2 P h0 hP
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih (p.add_point g b.1 b.2) _ (by rw [s1]; omega) e
    have w : (p.add_point g b.1 b.2).want = p.want := by simp only [Polygon.want, s4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.foldl_cons, a1, s1, List.length_cons]; push_cast; ring
    · rw [List.foldl_cons, a2, s4]
    · rw [List.foldl_cons, a3, s5, if_neg h0]
    · rw [List.foldl_cons, a4, s6, if_neg h0]
    · rw [List.foldl_cons, a5, s2, s3, List.getLastD_cons]
    · rw [List.foldl_cons, a6, w, s2, s3]; simp only [pathLength, add_assoc]

/-- The perimeter `polygon_area` answers is the sum of the geodesic edges of the closed polygon, the last
one going back to the first point. -/
theorem polygon_area_perimeter (g : Geodesic ℝ) (a b : ℝ × ℝ) (t : List (ℝ × ℝ)) :
    (g.polygon_area (a :: b :: t).toArray).2 =
      pathLength g (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_AREA (α := ℝ))) a (b :: t ++ [a]) := by
  have h : (g.polygon_area (a :: b :: t).toArray).2 =
      (((b :: t).foldl (fun p x => p.add_point g x.1 x.2) ((Polygon.new PolygonKind.Polygon).add_point g a.1 a.2)).compute g
        Orientation.CounterClockwise AreaRange.Signed).perimeter := by
    have hf : ∀ (l : List (ℝ × ℝ)) (s : Polygon ℝ),
        Id.run (forIn l s fun x s => (ForInStep.yield (s.add_point g x.1 x.2) : Id (ForInStep (Polygon ℝ)))) =
          l.foldl (fun p x => p.add_point g x.1 x.2) s := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons c l ih => intro s; rw [List.forIn_cons, List.foldl_cons]; exact ih _
    have e := hf t (((Polygon.new PolygonKind.Polygon).add_point g a.1 a.2).add_point g b.1 b.2)
    simp only [id_run] at e
    simp [Geodesic.polygon_area, id_bind, e]
  rw [h]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := add_point_step (Polygon.new PolygonKind.Polygon) g a.1 a.2
  obtain ⟨n0, -, -⟩ := polygon_new_empty PolygonKind.Polygon
  have pl : (Polygon.new PolygonKind.Polygon : Polygon ℝ).polyline = false := by simp [Polygon.new]
  have P0 : ((Polygon.new PolygonKind.Polygon : Polygon ℝ).add_point g a.1 a.2).perimeter = #[0, 0] := by
    have : (Array.replicate 2 (0.0 : ℝ)) = #[0, 0] := by rw [zero_lit]; rfl
    simp [Polygon.add_point, Polygon.new, this]
  rw [pl] at s4
  rw [if_pos n0] at s5 s6
  rw [n0] at s1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := add_points_fold g (b :: t) _ 0 (by rw [s1]; omega) P0
  have w : ((Polygon.new PolygonKind.Polygon : Polygon ℝ).add_point g a.1 a.2).want =
      Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_AREA (α := ℝ)) := by simp [Polygon.want, s4]
  have n2 : 2 ≤ ((b :: t).foldl (fun p x => p.add_point g x.1 x.2) ((Polygon.new PolygonKind.Polygon).add_point g a.1 a.2)).num := by
    rw [a1, s1, List.length_cons]; push_cast; omega
  rw [(compute_perimeter _ g _ _ _ n2 a6).2, a2, s4, a3, a4, s5, s6]
  rw [s2, s3] at a5
  have l1 := congrArg Prod.fst a5
  have l2 := congrArg Prod.snd a5
  simp only [Prod.mk.eta] at l1 l2
  rw [l1, l2, w, s2, s3, pathLength_concat]
  simp

end ProjModel.Gen.geodesic
