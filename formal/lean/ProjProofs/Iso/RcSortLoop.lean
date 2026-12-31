import ProjProofs.Iso.ChoiceSort
import ProjProofs.Core.Select

/-! # `iso19111::introsort`: the recursion of `introsort_loop`, and the whole sort

`less` only has to be asymmetric for the sort to lose nothing. It has to be a strict weak order for the result to be in order: `precedes`, for the candidate operations, is
one. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.introsort

open LotC

/-- Each place of `lo+k..hi` has one before it, in the range, that it is not less than. -/
def Guarded (t : Sorter) (lo hi k : ℤ) : Prop :=
  ∀ i, lo + k ≤ i → i < hi → ∃ g, lo ≤ g ∧ g < i ∧ t.less (Rs.idx t.order i) (Rs.idx t.order g) = false

/-- What was in the places `lo..hi` is still there. -/
theorem Kept.find_in {s t : Sorter} {lo hi g : ℤ} (h : Kept s t lo hi) (l0 : 0 ≤ lo) (g0 : lo ≤ g) (gk : g < hi) (k1 : hi ≤ s.order.size) :
    ∃ g', lo ≤ g' ∧ g' < hi ∧ Rs.idx t.order g' = Rs.idx s.order g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have tk : t.order.toList.take lo.toNat = s.order.toList.take lo.toNat := by
    apply List.ext_getElem (by simp [h2])
    intro i i1 i2
    simp only [List.length_take, Array.length_toList] at i1 i2
    have := h4 i (by omega) (by omega)
    rw [idx_eq _ _ (by omega), idx_eq _ _ (by omega)] at this
    simpa using this
  have dr : t.order.toList.drop hi.toNat = s.order.toList.drop hi.toNat := by
    apply List.ext_getElem (by simp [h2])
    intro i i1 i2
    simp only [List.length_drop, Array.length_toList] at i1 i2
    have := h4 (hi + i) (by omega) (by omega)
    rw [idx_eq _ _ (by omega), idx_eq _ _ (by omega)] at this
    simp only [List.getElem_drop, Array.getElem_toList]
    have e : (hi + i).toNat = hi.toNat + i := by omega
    simpa only [e] using this
  have cut (l : List ℤ) : l = l.take lo.toNat ++ ((l.take hi.toNat).drop lo.toNat ++ l.drop hi.toNat) := by
    have e : l.take lo.toNat = (l.take hi.toNat).take lo.toNat := by rw [List.take_take, min_eq_left (by omega)]
    rw [e, ← List.append_assoc, List.take_append_drop, List.take_append_drop]
  have p : ((t.order.toList.take hi.toNat).drop lo.toNat).Perm ((s.order.toList.take hi.toNat).drop lo.toNat) := by
    have := h3
    rw [cut t.order.toList, cut s.order.toList, tk, dr] at this
    exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp this)
  have m : Rs.idx s.order g ∈ (s.order.toList.take hi.toNat).drop lo.toNat := by
    rw [idx_eq _ _ (by omega), List.mem_iff_getElem]
    exact ⟨g.toNat - lo.toNat, by simp; omega, by simp; congr 1; omega⟩
  rw [← p.mem_iff, List.mem_iff_getElem] at m
  obtain ⟨i, i1, i2⟩ := m
  simp only [List.length_drop, List.length_take, Array.length_toList] at i1
  refine ⟨lo + i, by omega, by omega, ?_⟩
  rw [idx_eq _ _ (by omega), ← i2]
  simp only [List.getElem_drop, List.getElem_take, Array.getElem_toList]
  congr 1; omega

/-! ## The root of the heap -/

/-- One place of the heap that is neither the root nor the hole has an element that the root is not less than. -/
def Witness (t : Sorter) (first len x : ℤ) : Prop :=
  ∃ g, 0 < g ∧ g < len ∧ g ≠ x ∧ t.less (Rs.idx t.order first) (Rs.idx t.order (first + g)) = false

theorem Witness.move {t : Sorter} {first len x : ℤ} (h : Witness t first len x) (f0 : 0 ≤ first) (l : first + len ≤ t.order.size) (x0 : 0 < x) (x1 : x < len)
    (c : ℤ) (cx : c ≠ x) :
    Witness { order := Rs.setIdx t.order (first + x) (Rs.idx t.order (first + c)), less := t.less } first len c := by
  obtain ⟨g, g0, g1, gx, hg⟩ := h
  have i (k : ℤ) (k0 : 0 ≤ k) : Rs.idx (Rs.setIdx t.order (first + x) (Rs.idx t.order (first + c))) k =
      if first + x = k then Rs.idx t.order (first + c) else Rs.idx t.order k := idx_setIdx _ _ _ _ (by omega) k0 (by omega)
  by_cases e : g = c
  · refine ⟨x, x0, x1, fun q => cx q.symm, ?_⟩
    simp only
    rw [i first f0, i (first + x) (by omega), if_neg (by omega), if_pos rfl, ← e]; exact hg
  · refine ⟨g, g0, g1, e, ?_⟩
    simp only
    rw [i first f0, i (first + g) (by omega), if_neg (by omega), if_neg (by omega)]; exact hg

/-- What the climb of the value keeps about the root. -/
def Climb (t : Sorter) (first len value x : ℤ) : Prop :=
  (0 < x ∧ Witness t first len x) ∨ (x = 0 ∧ ∃ g, 0 < g ∧ g < len ∧ t.less value (Rs.idx t.order (first + g)) = false) ∨ (len = 2 ∧ x = 1)

theorem climb_up {s t : Sorter} {first len value hole : ℤ} (w : Asymm s.less) (h : Hole s t first 0 len value hole) (hc : Climb t first len value hole)
    (f0 : 0 ≤ first) (l : first + len ≤ s.order.size) (hs : s.order.size < 1000000) (r : Sorter × ℤ × ℤ)
    (hr : Id.run (forIn [0:Rs.loopFuel] ((t, hole, Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (hole - 1))) 2) : Sorter × ℤ × ℤ) fun _ s =>
      if ¬ (s.2.1 > 0 ∧ s.1.less (Rs.idx s.1.order (first + s.2.2)) value = true) then
        (pure (ForInStep.done (s.1, s.2.1, s.2.2)) : Id (ForInStep (Sorter × ℤ × ℤ)))
      else pure (ForInStep.yield ({ order := Rs.setIdx s.1.order (first + s.2.1) (Rs.idx s.1.order (first + s.2.2)), less := s.1.less }, s.2.2,
        Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (s.2.2 - 1))) 2))) = r) :
    ∃ g, 0 < g ∧ g < len ∧
      s.less (Rs.idx (Rs.setIdx r.1.order (first + r.2.1) value) first) (Rs.idx (Rs.setIdx r.1.order (first + r.2.1) value) (first + g)) = false := by
  rw [← hr]
  refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ × ℤ => Hole s r.1 first 0 len value r.2.1 ∧ Climb r.1 first len value r.2.1 ∧
      r.2.2 = Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (r.2.1 - 1))) 2) (fun r => ∃ g, 0 < g ∧ g < len ∧
      s.less (Rs.idx (Rs.setIdx r.1.order (first + r.2.1) value) first) (Rs.idx (Rs.setIdx r.1.order (first + r.2.1) value) (first + g)) = false)
    (fun r => r.2.1.toNat) ⟨h, hc, rfl⟩ (by have := h.hi; simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨t, x, p⟩ ⟨k, q, e⟩
  simp only at k q e
  have x1 := k.hi
  have x0 := k.lo
  have ts := k.size
  by_cases c : x > 0 ∧ t.less (Rs.idx t.order (first + p)) value = true
  · rw [half_sat _ (by omega) (by omega), if_neg (by omega)] at e
    refine Or.inr ⟨_, by simp only [c, and_self, not_true, if_false]; rfl, ⟨k.move f0 l p (by omega) (by omega) (by omega), ?_, rfl⟩, by simp only; omega⟩
    simp only
    by_cases p0 : p = 0
    · refine Or.inr (Or.inl ⟨p0, x, c.1, x1, ?_⟩)
      simp only
      rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_pos rfl, k.less]
      exact w _ _ (k.less ▸ c.2)
    · rcases q with ⟨-, q⟩ | ⟨q, -⟩ | ⟨q1, q2⟩
      · exact Or.inl ⟨by omega, q.move f0 (by omega) c.1 x1 p (by omega)⟩
      · omega
      · omega
  · refine Or.inl ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, ?_⟩
    simp only
    have i (j : ℤ) (j0 : 0 ≤ j) : Rs.idx (Rs.setIdx t.order (first + x) value) j = if first + x = j then value else Rs.idx t.order j :=
      idx_setIdx _ _ _ _ (by omega) j0 (by omega)
    rcases q with ⟨q0, g, g0, g1, gx, q⟩ | ⟨q0, g, g0, g1, q⟩ | ⟨q1, q2⟩
    · refine ⟨g, g0, g1, ?_⟩
      rw [i _ f0, i _ (by omega), if_neg (by omega), if_neg (by omega), ← k.less]; exact q
    · refine ⟨g, g0, g1, ?_⟩
      rw [i _ f0, i _ (by omega), if_pos (by omega), if_neg (by omega), ← k.less]; exact q
    · refine ⟨1, by omega, by omega, ?_⟩
      rw [half_sat _ (by omega) (by omega), if_neg (by omega)] at e
      have p0 : p = 0 := by omega
      rw [i _ f0, i _ (by omega), if_neg (by omega), if_pos (by omega), ← k.less]
      by_contra c'
      exact c ⟨by omega, by rw [p0, add_zero]; simpa using c'⟩

/-- After `adjust_heap` from the root, on two elements or more, the root is not less than some other element: asymmetry is enough. -/
theorem adjust_heap_root (s : Sorter) (w : Asymm s.less) (first len value : ℤ) (f0 : 0 ≤ first) (l2 : 2 ≤ len) (l : first + len ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    ∃ g, 0 < g ∧ g < len ∧ s.less (Rs.idx (s.adjust_heap (α := ℝ) first 0 len value).order first)
      (Rs.idx (s.adjust_heap (α := ℝ) first 0 len value).order (first + g)) = false := by
  unfold Sorter.adjust_heap
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] ((s, 0, 0) : Sorter × ℤ × ℤ) _) = r
  have key : Hole s r.1 first 0 len value r.2.1 ∧ r.2.2 = r.2.1 ∧ ((r.1 = s ∧ r.2.1 = 0 ∧ len = 2) ∨ (0 < r.2.1 ∧ Witness r.1 first len r.2.1)) := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ × ℤ => Hole s r.1 first 0 len value r.2.1 ∧ r.2.2 = r.2.1 ∧
        ((r.1 = s ∧ r.2.1 = 0) ∨ (0 < r.2.1 ∧ Witness r.1 first len r.2.1)))
      (fun r => Hole s r.1 first 0 len value r.2.1 ∧ r.2.2 = r.2.1 ∧ ((r.1 = s ∧ r.2.1 = 0 ∧ len = 2) ∨ (0 < r.2.1 ∧ Witness r.1 first len r.2.1)))
      (fun r => (len - r.2.1).toNat)
      ⟨⟨rfl, rfl, le_refl _, by simp only; omega, List.Perm.refl _, fun _ _ _ => rfl⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨t, x, y⟩ ⟨k, e, q⟩
    simp only at k e q
    subst y
    have x0 := k.lo
    have x1 := k.hi
    have ts := k.size
    simp only
    rw [half_sat _ (by omega) (by omega), if_neg (by omega : ¬ len - 1 < 0)]
    by_cases c : x < (len - 1) / 2
    · rw [if_neg (not_not.mpr c)]
      -- the child that goes up, and the other one
      have child (c1 : ℤ) (o : ℤ) (h1 : 0 < c1) (h2 : c1 < len) (h3 : c1 ≠ x) (o1 : 0 < o) (o2 : o < len) (o3 : o ≠ c1) (o4 : o ≠ x)
          (lo : t.less (Rs.idx t.order (first + c1)) (Rs.idx t.order (first + o)) = false) :
          Witness { order := Rs.setIdx t.order (first + x) (Rs.idx t.order (first + c1)), less := t.less } first len c1 := by
        rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · refine ⟨o, o1, o2, o3, ?_⟩
          simp only
          rw [idx_setIdx _ _ _ _ (by omega) f0 (by omega), idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_pos (by omega), if_neg (by omega)]
          exact lo
        · exact q2.move f0 (by omega) q1 x1 c1 h3
      split_ifs with d
      · refine Or.inr ⟨_, rfl, ⟨?_, rfl, Or.inr ⟨by simp only; omega, ?_⟩⟩, by simp only; omega⟩
        · have := k.move f0 l (2 * (x + 1) - 1) (by omega) (by omega) (by omega)
          simpa only using this
        · refine child (2 * (x + 1) - 1) (2 * (x + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
          unfold Sorter.lt at d
          rw [k.less] at d ⊢
          rw [← add_sub_assoc]; exact w _ _ d
      · refine Or.inr ⟨_, rfl, ⟨k.move f0 l (2 * (x + 1)) (by omega) (by omega) (by omega), rfl, Or.inr ⟨by simp only; omega, ?_⟩⟩, by simp only; omega⟩
        refine child (2 * (x + 1)) (2 * (x + 1) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
        unfold Sorter.lt at d
        rw [← add_sub_assoc]; simpa using d
    · rw [if_pos c]
      refine Or.inl ⟨_, rfl, k, rfl, ?_⟩
      rcases q with ⟨q1, q2⟩ | q
      · exact Or.inl ⟨q1, q2, by omega⟩
      · exact Or.inr q
  obtain ⟨k, e, q⟩ := key
  have x0 := k.lo
  have x1 := k.hi
  have ts := k.size
  by_cases c : decide (len.emod 2 = 0) = true ∧ r.2.2 = (len - 2).tdiv 2
  · simp only [if_pos c]
    have c1 : len % 2 = 0 := of_decide_eq_true c.1
    have c2 := c.2
    rw [e, Int.tdiv_eq_ediv_of_nonneg (by omega)] at c2
    have m := k.move f0 l (2 * (r.2.1 + 1) - 1) (by omega) (by omega) (by omega)
    have cl : Climb { order := Rs.setIdx r.1.order (first + r.2.1) (Rs.idx r.1.order (first + (2 * (r.2.1 + 1) - 1))), less := r.1.less } first len value
        (2 * (r.2.1 + 1) - 1) := by
      rcases q with ⟨q1, q2, q3⟩ | ⟨q1, q2⟩
      · exact Or.inr (Or.inr ⟨q3, by omega⟩)
      · exact Or.inl ⟨by omega, q2.move f0 (by omega) q1 x1 _ (by omega)⟩
    rw [← add_sub_assoc] at m cl
    rw [e]
    exact climb_up w m cl f0 l hs _ rfl
  · simp only [if_neg c]
    rcases q with ⟨q1, q2, q3⟩ | q
    · exfalso; apply c
      rw [e, q2, q3]; decide
    · exact climb_up w k (Or.inl q) f0 l hs _ rfl

theorem make_heap_root (s : Sorter) (w : Asymm s.less) (first last : ℤ) (f0 : 0 ≤ first) (fl : first + 2 ≤ last) (l : last ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    ∃ g, 0 < g ∧ g < last - first ∧ s.less (Rs.idx (s.make_heap (α := ℝ) first last).order first)
      (Rs.idx (s.make_heap (α := ℝ) first last).order (first + g)) = false := by
  unfold Sorter.make_heap
  simp only [id_bind]
  have c : ¬ last - first < 2 := by omega
  simp only [if_neg c]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : r.1 = some r.2.1 ∧ ∃ g, 0 < g ∧ g < last - first ∧ s.less (Rs.idx r.2.1.order first) (Rs.idx r.2.1.order (first + g)) = false := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Option Sorter × Sorter × ℤ => Kept s r.2.1 first last ∧ 0 ≤ r.2.2 ∧ r.2.2 < last - first)
      (fun r => r.1 = some r.2.1 ∧ ∃ g, 0 < g ∧ g < last - first ∧ s.less (Rs.idx r.2.1.order first) (Rs.idx r.2.1.order (first + g)) = false)
      (fun r => r.2.2.toNat)
      ⟨Kept.refl _ _ _, by simp only; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega, by simp only; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega⟩
      (by simp only [Rs.loopFuel]; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega) ?_
    rintro - ⟨q, t, x⟩ ⟨k, x0, x1⟩
    simp only at k x0 x1
    have ts := k.size
    have k' := adjust_heap_kept t first (last - first) x f0 x0 x1 (by omega) (by omega)
    rw [add_sub_cancel] at k'
    have k2 := k.trans k' (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    simp only
    by_cases d : x = 0
    · rw [if_pos d]
      refine Or.inl ⟨_, rfl, rfl, ?_⟩
      have := adjust_heap_root t (by rw [k.less]; exact w) first (last - first) (Rs.idx t.order (first + x)) f0 (by omega) (by omega) (by omega)
      rw [k.less] at this
      simp only [d] at this ⊢
      exact this
    · rw [if_neg d]; exact Or.inr ⟨_, rfl, ⟨k2, by simp only; omega, by simp only; omega⟩, by simp only; omega⟩
  obtain ⟨k, h⟩ := key
  rw [k]; exact h

/-- `partial_sort` leaves each place, the first one apart, with one before it that it is not less than. -/
theorem partial_sort_guarded (s : Sorter) (w : Asymm s.less) (first last : ℤ) (f0 : 0 ≤ first) (fl : first ≤ last) (l : last ≤ s.order.size)
    (hs : s.order.size < 1000000) : Guarded (s.partial_sort (α := ℝ) first last) first last 1 := by
  unfold Sorter.partial_sort
  simp only [id_bind]
  have m := make_heap_kept s first last f0 fl l hs
  have mr := make_heap_root s w first last f0
  generalize Sorter.make_heap (α := ℝ) s first last = h at m mr
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  show Guarded r.1 first last 1
  rw [← hr]
  refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ => Kept s r.1 first last ∧ r.2 ≤ last ∧
      (first + 2 ≤ r.2 → ∃ g, 0 < g ∧ g < r.2 - first ∧ s.less (Rs.idx r.1.order first) (Rs.idx r.1.order (first + g)) = false) ∧
      ∀ i, r.2 ≤ i → i < last → ∃ g, first ≤ g ∧ g < i ∧ s.less (Rs.idx r.1.order i) (Rs.idx r.1.order g) = false)
    (fun r => Guarded r.1 first last 1) (fun r => (r.2 - first).toNat)
    ⟨m, le_refl _, fun h => mr h l hs, fun i a b => absurd a (not_le.mpr b)⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨t, e⟩ ⟨k, e1, root, tail⟩
  simp only at k e1 root tail
  have ts := k.size
  simp only
  by_cases d : e - first > 1
  · rw [if_neg (not_not.mpr d)]
    obtain ⟨h1, h2, h3, h4⟩ := adjust_heap_spec { order := Rs.setIdx t.order (e - 1) (Rs.idx t.order first), less := t.less } first 0 (e - 1 - first)
      (Rs.idx t.order (e - 1)) f0 (le_refl _) (by omega) (by simp; omega) (by simp; omega)
    have hroot := adjust_heap_root { order := Rs.setIdx t.order (e - 1) (Rs.idx t.order first), less := t.less } (by simp only; rw [k.less]; exact w)
      first (e - 1 - first) (Rs.idx t.order (e - 1)) f0
    generalize Sorter.adjust_heap (α := ℝ) { order := Rs.setIdx t.order (e - 1) (Rs.idx t.order first), less := t.less } first 0 (e - 1 - first)
      (Rs.idx t.order (e - 1)) = u at h1 h2 h3 h4 hroot
    rw [add_zero] at h3
    simp only at h1 h2 h3 h4 hroot
    have sw (j : ℤ) (j0 : 0 ≤ j) := idx_swap t.order (e - 1) first j (by omega) (by omega) f0 (by omega) j0
    have one (j : ℤ) (j0 : 0 ≤ j) : Rs.idx (Rs.setIdx t.order (e - 1) (Rs.idx t.order first)) j = if e - 1 = j then Rs.idx t.order first else Rs.idx t.order j :=
      idx_setIdx _ _ _ _ (by omega) j0 (by omega)
    -- from the two exchanged to the heap put back in order
    have ku : Kept { order := Rs.setIdx (Rs.setIdx t.order (e - 1) (Rs.idx t.order first)) first (Rs.idx t.order (e - 1)), less := t.less } u first (e - 1) := by
      refine ⟨h1, by simpa using h2, h3, fun j j0 c => ?_⟩
      simp only
      rw [h4 j j0 (by omega), one j j0, sw j j0]
      split_ifs <;> first | rfl | omega
    have kt : Kept t u first e := (swap_kept t (e - 1) first first e f0 (by omega) (by omega) (le_refl _) (by omega) (by omega)).trans ku
      (le_refl _) (le_refl _) (le_refl _) (by omega)
    refine Or.inr ⟨_, rfl, ⟨k.trans kt (le_refl _) (le_refl _) (le_refl _) e1, by simp only; omega, fun a => ?_, fun i a b => ?_⟩, by simp only; omega⟩
    · simp only at a ⊢
      have := hroot (by omega) (by simp; omega) (by simp; omega)
      rwa [k.less] at this
    · simp only at a ⊢
      by_cases ie : i = e - 1
      · obtain ⟨g, g0, g1, hg⟩ := root (by omega)
        have ui : Rs.idx u.order i = Rs.idx t.order first := by
          rw [ku.out i (by omega) (by omega)]; simp only; rw [sw i (by omega), if_neg (by omega), if_pos (by omega)]
        have : ∃ g', first ≤ g' ∧ g' < e - 1 ∧ Rs.idx u.order g' = Rs.idx t.order (first + g) := by
          by_cases ge : first + g = e - 1
          · obtain ⟨g', a0, a1, a2⟩ := ku.find_in (g := first) f0 (le_refl _) (by omega) (by simp; omega)
            refine ⟨g', a0, a1, a2.trans ?_⟩
            simp only; rw [sw first f0, if_pos rfl, ge]
          · obtain ⟨g', a0, a1, a2⟩ := ku.find_in (g := first + g) f0 (by omega) (by omega) (by simp; omega)
            refine ⟨g', a0, a1, a2.trans ?_⟩
            simp only; rw [sw (first + g) (by omega), if_neg (by omega), if_neg (by omega)]
        obtain ⟨g', a0, a1, a2⟩ := this
        exact ⟨g', a0, by omega, by rw [ui, a2]; exact hg⟩
      · obtain ⟨g, g0, g1, hg⟩ := tail i (by omega) b
        have ui : Rs.idx u.order i = Rs.idx t.order i := kt.out i (by omega) (by omega)
        by_cases ge : g < e
        · obtain ⟨g', a0, a1, a2⟩ := kt.find_in f0 g0 ge (by omega)
          exact ⟨g', a0, by omega, by rw [ui, a2]; exact hg⟩
        · exact ⟨g, g0, g1, by rw [ui, kt.out g (by omega) (by omega)]; exact hg⟩
  · rw [if_pos d]
    refine Or.inl ⟨_, rfl, fun i a b => ?_⟩
    simp only
    rw [k.less]
    exact tail i (by omega) b

/-! ## The recursion -/

theorem Kept.symm {s t : Sorter} {lo hi : ℤ} (h : Kept s t lo hi) : Kept t s lo hi :=
  ⟨h.less.symm, h.size.symm, h.perm.symm, fun j j0 c => (h.out j j0 c).symm⟩

/-- The body of `introsort_loop`, when the calls that it makes on shorter ranges keep the elements. -/
theorem introsort_once (rec' : Sorter → ℤ → ℤ → ℤ → Sorter) (s : Sorter) (w : Asymm s.less) (first last depth : ℤ) (f0 : 0 ≤ first) (fl : first ≤ last)
    (l : last ≤ s.order.size) (hs : s.order.size < 1000000)
    (ih : ∀ t f' l' d, t.less = s.less → t.order.size = s.order.size → 0 ≤ f' → f' ≤ l' → l' ≤ t.order.size → l' - f' < last - first → Kept t (rec' t f' l' d) f' l') :
    Kept s (Sorter.introsort_loop.once (α := ℝ) rec' s first last depth) first last ∧
      Guarded (Sorter.introsort_loop.once (α := ℝ) rec' s first last depth) first last 16 := by
  unfold Sorter.introsort_loop.once
  simp only [id_bind, THRESHOLD]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : (r.1 = none ∨ r.1 = some r.2.1) ∧ Kept s r.2.1 first last ∧ Guarded r.2.1 first last 16 := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Option Sorter × Sorter × ℤ × ℤ => r.1 = none ∧ Kept s r.2.1 first last ∧ first ≤ r.2.2.1 ∧ r.2.2.1 ≤ last ∧
        ∀ i, r.2.2.1 ≤ i → i < last → ∃ g, first ≤ g ∧ g < i ∧ s.less (Rs.idx r.2.1.order i) (Rs.idx r.2.1.order g) = false)
      (fun r => (r.1 = none ∨ r.1 = some r.2.1) ∧ Kept s r.2.1 first last ∧ Guarded r.2.1 first last 16) (fun r => (r.2.2.1 - first).toNat)
      ⟨rfl, Kept.refl _ _ _, fl, le_refl _, fun i a b => absurd a (not_le.mpr b)⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨o, t, e, d⟩ ⟨o0, k, e0, e1, tail⟩
    simp only at o0 k e0 e1 tail
    have ts := k.size
    have wt : Asymm t.less := by rw [k.less]; exact w
    -- what a pass on `first..e` leaves of the guards from `e` on
    have below {u : Sorter} (ku : Kept t u first e) (i : ℤ) (a : e ≤ i) (b : i < last) :
        ∃ g, first ≤ g ∧ g < i ∧ s.less (Rs.idx u.order i) (Rs.idx u.order g) = false := by
      obtain ⟨g, g0, g1, hg⟩ := tail i a b
      have ui : Rs.idx u.order i = Rs.idx t.order i := ku.out i (by omega) (by omega)
      by_cases ge : g < e
      · obtain ⟨g', a0, a1, a2⟩ := ku.find_in f0 g0 ge (by omega)
        exact ⟨g', a0, by omega, by rw [ui, a2]; exact hg⟩
      · exact ⟨g, g0, g1, by rw [ui, ku.out g (by omega) (by omega)]; exact hg⟩
    simp only
    by_cases c : e - first > 16
    swap
    · rw [if_pos c]
      exact Or.inl ⟨_, rfl, Or.inl (by simp only [o0]), k, fun i a b => by simp only; rw [k.less]; exact tail i (by omega) b⟩
    rw [if_neg (not_not.mpr c)]
    by_cases d0 : d = 0
    · rw [if_pos d0]
      have pk := partial_sort_kept t first e f0 e0 (by omega) (by omega)
      have pg := partial_sort_guarded t wt first e f0 e0 (by omega) (by omega)
      refine Or.inl ⟨_, rfl, Or.inr rfl, k.trans pk (le_refl _) (le_refl _) (le_refl _) e1, fun i a b => ?_⟩
      simp only
      by_cases ie : i < e
      · exact pg i (by omega) ie
      · rw [pk.less, k.less]; exact below pk i (by omega) b
    · rw [if_neg d0]
      obtain ⟨q1, q2, q3, q4, q5⟩ := partition_pivot_spec t wt first e f0 (by omega) (by omega) (by omega)
      generalize Sorter.unguarded_partition_pivot (α := ℝ) t first e = v at q1 q2 q3 q4 q5
      have vs := q3.size
      have hv := ih v.2 v.1 e (d - 1) (by rw [q3.less, k.less]) (by omega) (by omega) (by omega) (by omega) (by omega)
      have kv : Kept t (rec' v.2 v.1 e (d - 1)) first e := q3.trans hv (le_refl _) (le_refl _) (by omega) (le_refl _)
      refine Or.inr ⟨_, rfl, ⟨rfl, k.trans kv (le_refl _) (le_refl _) (le_refl _) e1, by simp only; omega, by simp only; omega, fun i a b => ?_⟩, by simp only; omega⟩
      simp only at a ⊢
      by_cases ie : i < e
      · obtain ⟨j, j0, j1, j2⟩ := hv.symm.find_in (g := i) (by omega) a ie (by rw [hv.size]; omega)
        refine ⟨first, le_refl _, by omega, ?_⟩
        rw [← j2, hv.out first f0 (by omega), ← k.less]
        exact q5 j j0 j1
      · exact below kv i (by omega) b
  obtain ⟨h | h, k, g⟩ := key <;> rw [h] <;> exact ⟨k, g⟩

theorem introsort_deep (n : ℕ) : ∀ (s : Sorter) (first last depth : ℤ), Asymm s.less → 0 ≤ first → first ≤ last → last ≤ s.order.size →
    s.order.size < 1000000 → last - first < n → Kept s (Sorter.introsort_loop.deep (α := ℝ) n s first last depth) first last ∧
      Guarded (Sorter.introsort_loop.deep (α := ℝ) n s first last depth) first last 16 := by
  induction n with
  | zero => intro s first last depth _ _ fl _ _ h; simp at h; omega
  | succ n ih =>
    intro s first last depth w f0 fl l hs h
    exact introsort_once _ s w first last depth f0 fl l hs fun t f' l' d ht ts f1 f2 f3 f4 =>
      (ih t f' l' d (ht ▸ w) f1 f2 f3 (by omega) (by push_cast at h; omega)).1

/-- `introsort_loop`, its recursion included, on less than a million elements: with an asymmetric comparison it loses nothing, touches nothing out of its
range, and leaves each element from the seventeenth on with one before it that it is not less than. That is what the last pass needs to stay in
the array. The depth plays no part. -/
theorem introsort_loop_spec (s : Sorter) (w : Asymm s.less) (first last depth : ℤ) (f0 : 0 ≤ first) (fl : first ≤ last) (l : last ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    Kept s (s.introsort_loop (α := ℝ) first last depth) first last ∧ Guarded (s.introsort_loop (α := ℝ) first last depth) first last 16 :=
  introsort_once _ s w first last depth f0 fl l hs fun t f' l' d ht ts f1 f2 f3 _ =>
    (introsort_deep Rs.loopFuel t f' l' d (ht ▸ w) f1 f2 f3 (by omega) (by simp only [Rs.loopFuel]; push_cast; omega)).1

/-- `sorted_indices`, with an asymmetric comparison: every index of `0..len`, each once. -/
theorem sorted_indices_perm (len : ℤ) (less : ℤ → ℤ → Bool) (w : Asymm less) (l0 : 0 ≤ len) (l1 : len < 1000000) :
    (sorted_indices (α := ℝ) len less).toList.Perm (Rs.rangeI 0 len).toList ∧ (Weak less → Sorted less (sorted_indices (α := ℝ) len less) 0 len) := by
  refine sorted_indices_of_loop len less l0 l1 fun s hl sz depth => ?_
  obtain ⟨k, g⟩ := introsort_loop_spec s (hl ▸ w) 0 len depth (le_refl _) l0 (by omega) (by omega)
  refine ⟨k, fun i a b => ?_⟩
  have := g i (by omega) b
  rwa [k.less, hl] at this

/-- `sorted_indices`, with a strict weak order: every index once, and none is less than one before it. -/
theorem sorted_indices_sorts (len : ℤ) (less : ℤ → ℤ → Bool) (w : Weak less) (l0 : 0 ≤ len) (l1 : len < 1000000) :
    (sorted_indices (α := ℝ) len less).toList.Perm (Rs.rangeI 0 len).toList ∧ Sorted less (sorted_indices (α := ℝ) len less) 0 len :=
  ⟨(sorted_indices_perm len less w.asymm l0 l1).1, (sorted_indices_perm len less w.asymm l0 l1).2 w⟩

end ProjModel.Gen.iso19111.introsort

namespace ProjModel.Gen.iso19111.select

/-- The comparison that `sort` gives to `sorted_indices` is asymmetric. -/
theorem sort_less_asymm (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) :
    Gen.iso19111.introsort.Asymm (fun l r => precedes (α := ℝ) (Rs.idx c l).2 (Rs.idx c r).2) := by
  exact fun _ _ => precedes_asymm _ _

/-- `sort`, on less than a million candidates: the same candidates come back, each as many times. None is lost, repeated or made up. -/
theorem sort_keeps_all (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) (small : c.size < 1000000) :
    (sort c).toList.Perm c.toList ∧ (sort c).size = c.size := by
  have p := sort_perm c (Gen.iso19111.introsort.sorted_indices_perm _ _ (sort_less_asymm c) (by simp) (by simpa using by exact_mod_cast small)).1
  exact ⟨p, by simpa using p.length_eq⟩

/-- The comparison that `sort` gives to `sorted_indices` is a strict weak order. -/
theorem sort_less_weak (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) :
    Gen.iso19111.introsort.Weak (fun l r => precedes (α := ℝ) (Rs.idx c l).2 (Rs.idx c r).2) :=
  ⟨sort_less_asymm c, fun _ _ _ h k => Bool.eq_false_iff.2 (precedes_ranks.neg _ _ _ (Bool.eq_false_iff.1 h) (Bool.eq_false_iff.1 k))⟩

/-- `sort`, on less than a million candidates, puts them in order: none goes before one that stands ahead of it. -/
theorem sort_in_order (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) (small : c.size < 1000000) :
    (sort c).toList.Pairwise fun x y => precedes y.2 x.2 = false := by
  obtain ⟨p, o⟩ := Gen.iso19111.introsort.sorted_indices_sorts _ _ (sort_less_weak c) (by simp : 0 ≤ Int.ofNat c.size) (by simpa using by exact_mod_cast small)
  rw [sort_list, List.pairwise_map, List.pairwise_iff_getElem]
  generalize Gen.iso19111.introsort.sorted_indices (α := ℝ) _ _ = order at p o
  have size : order.toList.length = c.size := by rw [p.length_eq]; simp [Rs.rangeI]
  intro i j hi hj ij
  have := o i j (by omega) (by exact_mod_cast ij) (by simp only [Int.ofNat_eq_natCast]; omega)
  rw [LotC.idx_eq _ _ (by simpa using hj), LotC.idx_eq order _ (by simpa using hi)] at this
  simpa using this

/-- Two lists of the same elements, both in the order of a strict weak order: at each place neither element is before the other. -/
theorem ranks_perm {β : Type} {r : β → β → Prop} [DecidableRel r] (h : Ranks r) {l m : List β} (p : l.Perm m) (hl : l.Pairwise fun x y => ¬ r y x)
    (hm : m.Pairwise fun x y => ¬ r y x) (k : ℕ) (h1 : k < l.length) (h2 : k < m.length) : ¬ r l[k] m[k] := by
  intro c
  have irr : ∀ x, ¬ r x x := fun x q => h.asymm _ _ q q
  rw [List.pairwise_iff_getElem] at hl hm
  have up : k + 1 ≤ l.countP fun x => decide (r x m[k]) := by
    have a : (l.take (k + 1)).countP (fun x => decide (r x m[k])) = (l.take (k + 1)).length := by
      rw [List.countP_eq_length]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hi
      rw [List.getElem_take]
      refine decide_eq_true (by_contra fun n => ?_)
      refine h.neg _ _ _ ?_ n c
      rcases Nat.lt_or_ge i k with q | q
      · exact hl i k (by omega) h1 q
      · have : i = k := by omega
        subst this; exact irr _
    have b := (List.take_sublist (k + 1) l).countP_le (p := fun x => decide (r x m[k]))
    rw [a, List.length_take] at b
    omega
  have down : (m.countP fun x => decide (r x m[k])) ≤ k := by
    rw [(congrArg (List.countP _) (List.take_append_drop k m).symm).trans List.countP_append]
    have a : (m.drop k).countP (fun x => decide (r x m[k])) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop, decide_eq_true_eq]
      rcases Nat.eq_zero_or_pos i with q | q
      · subst q; simpa using irr _
      · rw [List.length_drop] at hi
        exact hm k (k + i) h2 (by omega) (by omega)
    have b := List.countP_le_length (p := fun x => decide (r x m[k])) (l := m.take k)
    rw [List.length_take] at b
    omega
  rw [p.countP_eq] at up
  omega

/-- The answer of `sort` does not depend on the order of the candidates it is given: at each place, the two answers have operations of the same name, the same numbers of steps, the same
accuracy and the same area, those that `precedes_tie` cannot tell apart. -/
theorem sort_any_order (c d : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) (small : c.size < 1000000) (p : c.toList.Perm d.toList)
    (k : ℕ) (h1 : k < (sort c).size) (h2 : k < (sort d).size) :
    precedes (sort c)[k].2 (sort d)[k].2 = false ∧ precedes (sort d)[k].2 (sort c)[k].2 = false ∧ (sort c)[k].2.name = (sort d)[k].2.name := by
  have small' : d.size < 1000000 := by have := p.length_eq; simp only [Array.length_toList] at this; omega
  have q : (sort c).toList.Perm (sort d).toList := (sort_keeps_all c small).1.trans (p.trans (sort_keeps_all d small').1.symm)
  let r := fun x y : Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ => precedes x.2 y.2 = true
  have ranks : Ranks r := ⟨fun x y => precedes_ranks.asymm x.2 y.2, fun x y z => precedes_ranks.neg x.2 y.2 z.2⟩
  have oc := (sort_in_order c small).imp fun {x y} h => (Bool.eq_false_iff.1 h : ¬ r y x)
  have od := (sort_in_order d small').imp fun {x y} h => (Bool.eq_false_iff.1 h : ¬ r y x)
  have a := Bool.eq_false_iff.2 (ranks_perm ranks q oc od k (by simpa using h1) (by simpa using h2))
  have b := Bool.eq_false_iff.2 (ranks_perm ranks q.symm od oc k (by simpa using h2) (by simpa using h1))
  simp only [Array.getElem_toList] at a b
  exact ⟨a, b, (precedes_tie _ _ a b).1⟩

end ProjModel.Gen.iso19111.select
