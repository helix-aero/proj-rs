import ProjProofs.Projections.Polyhedral
import ProjProofs.LemmasA
import ProjModel.Gen.projections.polyhedral.s01

/-! # `polyhedral`: the search for a triangle and the refusals of the kernel -/

namespace ProjModel.Gen.projections.polyhedral

open Real LemmasB LotA

set_option linter.all false

/-- The index `find_triangle` returns is inside the array, and the direction is on the visible side of that
triangle. -/
theorem find_triangle_inside (tris : Array (Tri ℝ)) (v : Array ℝ) (i : Int) (h : find_triangle tris v = some i) :
    0 ≤ i ∧ i.toNat < tris.size ∧ 0 < dot v (Rs.idx (Rs.idx tris i).sph 0) := by
  have inv : ∀ (l : List (Int × Tri ℝ)) (f : Int × Tri ℝ → Option (Option Int) × Unit → Id (ForInStep (Option (Option Int) × Unit)))
      (P : Int → Prop),
      (∀ a ∈ l, ∀ s, f a s = pure (ForInStep.yield (none, ())) ∨
        (f a s = pure (ForInStep.done (some (some a.1), ())) ∧ P a.1)) →
      ∀ j, (Id.run (forIn l ((none : Option (Option Int)), ()) f)).1 = some (some j) → P j := by
    intro l f P
    induction l with
    | nil => intro _ j hj; simp [Id.run] at hj
    | cons a l ih =>
      intro hf j hj
      rw [List.forIn_cons] at hj
      rcases hf a List.mem_cons_self (none, ()) with e | ⟨e, hp⟩
      · rw [e] at hj
        exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) j hj
      · rw [e] at hj
        change some (some a.1) = some (some j) at hj
        have : a.1 = j := by simpa using hj
        exact this ▸ hp
  let P : Int → Prop := fun j => 0 ≤ j ∧ j.toNat < tris.size ∧ 0 < dot v (Rs.idx (Rs.idx tris j).sph 0)
  show P i
  unfold find_triangle at h
  rw [← Array.forIn_toList] at h
  simp only [bind, pure, Id.run] at h
  generalize hm : (forIn (m := Id) (Array.mapIdx (fun k x => ((k : Int), x)) tris).toList ((none : Option (Option Int)), ()) _) = m at h
  have hj : (Id.run m).1 = some (some i) := by
    show m.1 = some (some i)
    cases e : m.1 with
    | none => rw [e] at h; cases h
    | some r => rw [e] at h; exact congrArg some h
  rw [← hm] at hj
  refine inv _ _ P ?_ i hj
  rintro ⟨k, tri⟩ hm s
  have hk : ∃ (n : ℕ) (hn : n < tris.size), k = n ∧ tri = tris[n] := by
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hm
    obtain ⟨n, hn, e⟩ := hm
    rw [Array.getElem_mapIdx] at e
    simp only [Prod.mk.injEq] at e
    exact ⟨n, by simpa using hn, e.1.symm, e.2.symm⟩
  obtain ⟨n, hn, rfl, rfl⟩ := hk
  by_cases hd : dot v (Rs.idx (tris[n]).sph 0) ≤ 0.0
  · left; simp only [if_pos hd]; rfl
  · simp only [if_neg hd]
    have hP : P n := by
      have e : Rs.idx tris (n : Int) = tris[n] := by
        unfold Rs.idx; simp [hn]
      refine ⟨Int.natCast_nonneg _, by simpa using hn, ?_⟩
      rw [e]
      have := not_le.1 hd
      rwa [LemmasB.lit0] at this
    split
    · right; exact ⟨rfl, hP⟩
    · left; rfl

/-- The inverse refuses a point that no net triangle contains. -/
theorem inverse_outside_net (self : Poly ℝ) (x y : ℝ)
    (h : ∀ tri ∈ self.tris, ∃ k ∈ [(0 : Int), 1, 2],
      Rs.idx (face_to_bary #[x / self.rq + self.x_off, y / self.rq + self.y_off] tri.face) k < -1.0e-10) :
    Poly.inverse self x y = .error engine.TransformError.OutsideDomain := by
  unfold Poly.inverse
  simp only [← Array.forIn_toList]
  have h' : ∀ tri ∈ self.tris.toList, _ := fun tri ht => h tri (Array.mem_toList_iff.1 ht)
  generalize self.tris.toList = l at h'
  induction l with
  | nil => rfl
  | cons a l ih =>
    have no : ¬ ((Rs.idx (face_to_bary #[x / self.rq + self.x_off, y / self.rq + self.y_off] a.face) 0 ≥ -BARY_EPS ∧
        Rs.idx (face_to_bary #[x / self.rq + self.x_off, y / self.rq + self.y_off] a.face) 1 ≥ -BARY_EPS) ∧
        Rs.idx (face_to_bary #[x / self.rq + self.x_off, y / self.rq + self.y_off] a.face) 2 ≥ -BARY_EPS) := by
      obtain ⟨k, hk, hlt⟩ := h' a List.mem_cons_self
      rintro ⟨⟨h0, h1⟩, h2⟩
      unfold BARY_EPS at h0 h1 h2
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by simpa using hk
      rcases hk' with rfl | rfl | rfl
      · exact absurd hlt (not_lt.2 h0)
      · exact absurd hlt (not_lt.2 h1)
      · exact absurd hlt (not_lt.2 h2)
    rw [List.forIn_cons]
    simp only [if_neg no]
    exact ih (fun tri ht => h' tri (List.mem_cons_of_mem _ ht))

end ProjModel.Gen.projections.polyhedral
