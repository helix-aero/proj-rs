import ProjProofs.Projections.Tinshift

/-! # `tinshift`: which triangle answers for a point, on an edge or outside the network -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

/-- The exact acceptance test of one triangle: the first two weights get a tolerance of `EPS`, the third none. -/
theorem barycentric_accepts_iff (tin : Tin ℝ) (T : Array ℤ) (cx cy : ℤ) (x y : ℝ) :
    let x1 := tin.vertex (Rs.idx T 0) cx
    let y1 := tin.vertex (Rs.idx T 0) cy
    let x2 := tin.vertex (Rs.idx T 1) cx
    let y2 := tin.vertex (Rs.idx T 1) cy
    let x3 := tin.vertex (Rs.idx T 2) cx
    let y3 := tin.vertex (Rs.idx T 2) cy
    let det := (y2 - y3) * (x1 - x3) + (x3 - x2) * (y1 - y3)
    let l1 := ((y2 - y3) * (x - x3) + (x3 - x2) * (y - y3)) / det
    let l2 := ((y3 - y1) * (x - x3) + (x1 - x3) * (y - y3)) / det
    barycentric tin T cx cy x y true ≠ none ↔
      1.0e-10 ≤ |det| ∧ -1.0e-10 ≤ l1 ∧ l1 ≤ 1 + 1.0e-10 ∧ -1.0e-10 ≤ l2 ∧ l2 ≤ 1 + 1.0e-10 ∧ 0 ≤ 1 - l1 - l2 := by
  intro x1 y1 x2 y2 x3 y3 det l1 l2
  have key : barycentric tin T cx cy x y true =
      if |det| < 1.0e-10 then none else
      if ¬ (-1.0e-10 ≤ l1 ∧ l1 ≤ 1 + 1.0e-10 ∧ -1.0e-10 ≤ l2 ∧ l2 ≤ 1 + 1.0e-10 ∧ 0 ≤ 1 - l1 - l2) then none
      else some (l1, l2, 1 - l1 - l2) := by
    simp only [barycentric, id_run, id_pure, num_abs, num_lt, num_le, num_ge, num_add, num_sub, num_mul, num_div, num_neg, zero_lit,
      one_lit, EPS, true_and, and_assoc, x1, y1, x2, y2, x3, y3, det, l1, l2]
  rw [key]
  split_ifs with h1 h2
  · simp [not_le.mpr h1]
  · exact ⟨fun _ => ⟨not_lt.mp h1, h2⟩, fun _ => by simp⟩
  · exact ⟨fun h => absurd rfl h, fun h => absurd h.2 h2⟩

/-- A three-vertex network, two columns per vertex: (10,0), (0,10), (0,0). -/
def demo : Tin ℝ :=
  { header := default, horizontal := false, vertical := false, columns := 2, vertices := #[10, 0, 0, 10, 0, 0],
    triangles := #[#[0, 1, 2]], fallback := .None }

/-- The answer depends on the order in which the file lists the corners: a point `5e-11` past the long side is refused
when that side joins the first two corners, and accepted when the same triangle is listed starting at (0,0). -/
theorem barycentric_vertex_order :
    barycentric demo #[0, 1, 2] 0 1 (5 + 5.0e-11) (5 + 5.0e-11) true = none ∧
    barycentric demo #[2, 0, 1] 0 1 (5 + 5.0e-11) (5 + 5.0e-11) true ≠ none := by
  have v : demo.vertex 0 0 = 10 ∧ demo.vertex 0 1 = 0 ∧ demo.vertex 1 0 = 0 ∧ demo.vertex 1 1 = 10 ∧
      demo.vertex 2 0 = 0 ∧ demo.vertex 2 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Tin.vertex, demo, Rs.idx]
  obtain ⟨a, b, c, d, e, f⟩ := v
  have i : ∀ (p q r : ℤ), Rs.idx #[p, q, r] 0 = p ∧ Rs.idx #[p, q, r] 1 = q ∧ Rs.idx #[p, q, r] 2 = r := by
    intro p q r; refine ⟨?_, ?_, ?_⟩ <;> simp [Rs.idx]
  constructor
  · by_contra h
    have h := (barycentric_accepts_iff _ _ _ _ _ _).mp h
    simp only [(i 0 1 2).1, (i 0 1 2).2.1, (i 0 1 2).2.2, a, b, c, d, e, f] at h
    have := h.2.2.2.2.2
    norm_num at this
  · refine (barycentric_accepts_iff _ _ _ _ _ _).mpr ?_
    simp only [(i 2 0 1).1, (i 2 0 1).2.1, (i 2 0 1).2.2, a, b, c, d, e, f]
    norm_num

/-- What the fallback measures for a triangle; `none` for a triangle with two corners closer than `EPS` (squared). -/
noncomputable def score (tin : Tin ℝ) (x y : ℝ) (cx cy : ℤ) (T : Array ℤ) : Option ℝ :=
  let x1 := tin.vertex (Rs.idx T 0) cx
  let y1 := tin.vertex (Rs.idx T 0) cy
  let x2 := tin.vertex (Rs.idx T 1) cx
  let y2 := tin.vertex (Rs.idx T 1) cy
  let x3 := tin.vertex (Rs.idx T 2) cx
  let y3 := tin.vertex (Rs.idx T 2) cy
  if squared x1 y1 x2 y2 < 1.0e-10 ∨ squared x2 y2 x3 y3 < 1.0e-10 ∨ squared x1 y1 x3 y3 < 1.0e-10 then none else
  match tin.fallback with
  | .NearestSide => some (min (min (dist_segment x y x1 y1 x2 y2 (squared x1 y1 x2 y2))
      (dist_segment x y x2 y2 x3 y3 (squared x2 y2 x3 y3))) (dist_segment x y x1 y1 x3 y3 (squared x1 y1 x3 y3)))
  | .NearestCentroid => some (squared x y ((x1 + x2 + x3) / 3.0) ((y1 + y2 + y3) / 3.0))
  | .None => none

private noncomputable def step (sc : Array ℤ → Option ℝ) (s : ℝ × Option (Array ℤ)) (T : Array ℤ) :
    ℝ × Option (Array ℤ) :=
  match sc T with
  | some d => if d < s.1 then (d, some T) else s
  | none => s

private theorem forIn_step (sc : Array ℤ → Option ℝ)
    (f : Array ℤ → ℝ × Option (Array ℤ) → Option (ForInStep (ℝ × Option (Array ℤ))))
    (hf : ∀ T s, f T s = some (.yield (step sc s T))) (l : List (Array ℤ)) (s : ℝ × Option (Array ℤ)) :
    forIn l s f = some (l.foldl (step sc) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons T l ih => rw [List.forIn_cons, hf]; exact ih _

private theorem foldl_min (sc : Array ℤ → Option ℝ) (l : List (Array ℤ)) (s : ℝ × Option (Array ℤ)) :
    let r := l.foldl (step sc) s
    r.1 ≤ s.1 ∧ (∀ T' ∈ l, ∀ d', sc T' = some d' → r.1 ≤ d') ∧ (r = s ∨ ∃ T ∈ l, r.2 = some T ∧ sc T = some r.1) := by
  induction l generalizing s with
  | nil => simp
  | cons T l ih =>
    have h := ih (step sc s T)
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := h
    have hs : (step sc s T).1 ≤ s.1 ∧ (∀ d', sc T = some d' → (step sc s T).1 ≤ d') ∧
        (step sc s T = s ∨ (step sc s T).2 = some T ∧ sc T = some (step sc s T).1) := by
      unfold step
      cases hd : sc T with
      | none => simp
      | some d =>
        by_cases hlt : d < s.1
        · simp [hlt, hlt.le]
        · simp [hlt, not_lt.mp hlt]
    refine ⟨h1.trans hs.1, ?_, ?_⟩
    · intro T' hT' d' hd'
      rcases List.mem_cons.mp hT' with rfl | hm
      · exact h1.trans (hs.2.1 _ hd')
      · exact h2 _ hm _ hd'
    · rcases h3 with h3 | ⟨U, hU, a, b⟩
      · rcases hs.2.2 with e | ⟨a, b⟩
        · exact .inl (h3.trans e)
        · exact .inr ⟨T, List.mem_cons_self, by rw [h3]; exact a, by rw [h3]; exact b⟩
      · exact .inr ⟨U, List.mem_cons_of_mem _ hU, a, b⟩

private theorem forIn_idle {β σ : Type} (s : σ) (g : β → σ → Option (ForInStep σ)) (l : List β)
    (hg : ∀ T ∈ l, g T s = some (.yield s)) : forIn l s g = some s := by
  induction l with
  | nil => rfl
  | cons T l ih =>
    rw [List.forIn_cons, hg T List.mem_cons_self]
    exact ih fun U hU => hg U (List.mem_cons_of_mem _ hU)

/-- Outside every triangle, with a fallback, the triangle used is a nearest one of the whole file (side or centroid,
as the file asks), flat-cornered ones left out; the point is extrapolated from that triangle. -/
theorem find_triangle_fallback (tin : Tin ℝ) (x y l1 l2 l3 : ℝ) (forward : Bool) (T : Array ℤ)
    (hf : tin.fallback ≠ .None)
    (hout : ∀ U ∈ tin.triangles.toList, barycentric tin U (colX tin forward) (colY tin forward) x y true = none)
    (h : find_triangle tin x y forward = some (l1, l2, l3, T)) :
    T ∈ tin.triangles.toList ∧ barycentric tin T (colX tin forward) (colY tin forward) x y false = some (l1, l2, l3) ∧
    ∃ d, score tin x y (colX tin forward) (colY tin forward) T = some d ∧
      ∀ U ∈ tin.triangles.toList, ∀ d', score tin x y (colX tin forward) (colY tin forward) U = some d' → d ≤ d' := by
  unfold find_triangle at h
  simp only [hf, if_false, ← Array.forIn_toList] at h
  have ex : (if tin.horizontal = true ∧ ¬forward = true then (2 : ℤ) else 0) = colX tin forward := rfl
  have ey : (if tin.horizontal = true ∧ ¬forward = true then (3 : ℤ) else 1) = colY tin forward := rfl
  simp only [ex, ey] at h
  generalize colX tin forward = cx at *
  generalize colY tin forward = cy at *
  rw [forIn_idle] at h
  swap
  · intro U hU
    simp only [hout U hU]
    rfl
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  rw [forIn_step (score tin x y cx cy)] at h
  swap
  · intro U s
    unfold step score
    simp only [EPS, or_assoc]
    by_cases hdeg : squared (tin.vertex (Rs.idx U 0) cx) (tin.vertex (Rs.idx U 0) cy) (tin.vertex (Rs.idx U 1) cx)
          (tin.vertex (Rs.idx U 1) cy) < 1.0e-10 ∨
        squared (tin.vertex (Rs.idx U 1) cx) (tin.vertex (Rs.idx U 1) cy) (tin.vertex (Rs.idx U 2) cx)
          (tin.vertex (Rs.idx U 2) cy) < 1.0e-10 ∨
        squared (tin.vertex (Rs.idx U 0) cx) (tin.vertex (Rs.idx U 0) cy) (tin.vertex (Rs.idx U 2) cx)
          (tin.vertex (Rs.idx U 2) cy) < 1.0e-10
    · rw [if_pos hdeg, if_pos hdeg]
      rfl
    · rw [if_neg hdeg, if_neg hdeg]
      generalize tin.fallback = fb
      cases fb <;> dsimp only <;> (try simp only [num_min, num_add, num_div, num_lt]) <;> (try split_ifs) <;> rfl

  obtain ⟨-, h2, h3⟩ := foldl_min (score tin x y cx cy) tin.triangles.toList (Num.infinity, none)
  generalize tin.triangles.toList.foldl (step (score tin x y cx cy)) (Num.infinity, none) = r at *
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨U, hU, a, b, c, hb, rfl, rfl, rfl, rfl⟩ := h
  rcases h3 with h3 | ⟨V, hV, e1, e2⟩
  · rw [h3] at hU
    exact absurd hU (by simp)
  · obtain rfl : V = U := Option.some.inj (e1.symm.trans hU)
    exact ⟨hV, hb, r.1, e2, h2⟩

end ProjModel.Gen.projections.models.tinshift
