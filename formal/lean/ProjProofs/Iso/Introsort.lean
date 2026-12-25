import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.introsort

/-! # `iso19111::introsort`: the passes of the sort

`less` is any function here, order or not, unless a theorem says so. `introsort_loop` calls itself (`partial` in the model): its passes
have theorems, their recursion has none. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.introsort

open LotC

variable (less : ℤ → ℤ → Bool)

/-- `less` is never true both ways: what `std::sort` needs to stay in its range (`precedes_asymm` for the operations). -/
def Asymm : Prop := ∀ x y, less x y = true → less y x = false

/-- A strict weak order: `less` is asymmetric, and "not less" is transitive. -/
structure Weak : Prop where
  asymm : Asymm less
  neg : ∀ x y z, less x y = false → less y z = false → less x z = false

theorem Weak.trans {less : ℤ → ℤ → Bool} (h : Weak less) {x y z : ℤ} (h1 : less x y = true) (h2 : less y z = true) : less x z = true := by
  by_contra c
  have := h.neg x z y (by simpa using c) (h.asymm _ _ h2)
  rw [h1] at this; cases this

theorem swap_perm (a : Array ℤ) (i j : ℤ) (i0 : 0 ≤ i) (i1 : i < a.size) (j0 : 0 ≤ j) (j1 : j < a.size) :
    (Rs.setIdx (Rs.setIdx a i (Rs.idx a j)) j (Rs.idx a i)).toList.Perm a.toList := by
  rw [idx_eq _ _ (by omega), idx_eq _ _ (by omega)]
  unfold Rs.setIdx
  simp only [Array.toList_setIfInBounds]
  exact List.set_set_perm (as := a.toList) (by simp; omega) (by simp; omega)

theorem idx_swap (a : Array ℤ) (i j k : ℤ) (i0 : 0 ≤ i) (i1 : i < a.size) (j0 : 0 ≤ j) (j1 : j < a.size) (k0 : 0 ≤ k) :
    Rs.idx (Rs.setIdx (Rs.setIdx a i (Rs.idx a j)) j (Rs.idx a i)) k = if j = k then Rs.idx a i else if i = k then Rs.idx a j else Rs.idx a k := by
  rw [idx_setIdx _ _ _ _ j0 k0 (by simp; omega), idx_setIdx _ _ _ _ i0 k0 (by omega)]

/-- `unguarded_linear_insert`: the element goes down to the place just after the first one that it is not less than. An element at
`g` that stops it is all that it takes to stay in the array. -/
theorem linear_insert_spec (s : Sorter) (i g : ℤ) (g0 : 0 ≤ g) (gi : g < i) (i1 : i < s.order.size) (hs : s.order.size < 1000000)
    (stop : s.less (Rs.idx s.order i) (Rs.idx s.order g) = false) :
    let t := s.unguarded_linear_insert (α := ℝ) i
    t.less = s.less ∧ t.order.toList.Perm s.order.toList ∧ t.order.size = s.order.size ∧ ∃ k, g < k ∧ k ≤ i ∧
      s.less (Rs.idx s.order i) (Rs.idx s.order (k - 1)) = false ∧ (∀ j, k ≤ j → j < i → s.less (Rs.idx s.order i) (Rs.idx s.order j) = true) ∧
      ∀ j, 0 ≤ j → Rs.idx t.order j = if j < k then Rs.idx s.order j else if j = k then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1)
        else Rs.idx s.order j := by
  unfold Sorter.unguarded_linear_insert
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : r.1.less = s.less ∧ r.1.order.toList.Perm s.order.toList ∧ r.1.order.size = s.order.size ∧ g < r.2 ∧ r.2 ≤ i ∧
      s.less (Rs.idx s.order i) (Rs.idx s.order (r.2 - 1)) = false ∧ (∀ j, r.2 ≤ j → j < i → s.less (Rs.idx s.order i) (Rs.idx s.order j) = true) ∧
      ∀ j, 0 ≤ j → Rs.idx r.1.order j = if j < r.2 then Rs.idx s.order j else if j = r.2 then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1)
        else Rs.idx s.order j := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ => r.1.less = s.less ∧ r.1.order.toList.Perm s.order.toList ∧ r.1.order.size = s.order.size ∧
        g < r.2 ∧ r.2 ≤ i ∧ (∀ j, r.2 ≤ j → j < i → s.less (Rs.idx s.order i) (Rs.idx s.order j) = true) ∧
        ∀ j, 0 ≤ j → Rs.idx r.1.order j = if j < r.2 then Rs.idx s.order j else if j = r.2 then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1)
          else Rs.idx s.order j)
      (fun r : Sorter × ℤ => r.1.less = s.less ∧ r.1.order.toList.Perm s.order.toList ∧ r.1.order.size = s.order.size ∧ g < r.2 ∧ r.2 ≤ i ∧
      s.less (Rs.idx s.order i) (Rs.idx s.order (r.2 - 1)) = false ∧ (∀ j, r.2 ≤ j → j < i → s.less (Rs.idx s.order i) (Rs.idx s.order j) = true) ∧
      ∀ j, 0 ≤ j → Rs.idx r.1.order j = if j < r.2 then Rs.idx s.order j else if j = r.2 then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1)
        else Rs.idx s.order j)
      (fun r => r.2.toNat) ⟨rfl, List.Perm.refl _, rfl, gi, le_refl _, fun j h1 h2 => by omega, fun j j0 => ?_⟩ (by simp only [Rs.loopFuel]; omega) ?_
    · simp only
      split_ifs with c1 c2 c3
      · rfl
      · rw [c2]
      · omega
      · rfl
    · rintro - ⟨⟨o, l⟩, x⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp only at h1 h2 h3 h4 h5 h6 h7
      subst h1
      have e : Sorter.lt (α := ℝ) ⟨o, s.less⟩ x (x - 1) = s.less (Rs.idx s.order i) (Rs.idx s.order (x - 1)) := by
        unfold Sorter.lt
        simp only
        rw [h7 x (by omega), h7 (x - 1) (by omega), if_neg (lt_irrefl x), if_pos rfl, if_pos (by omega)]
      by_cases c : s.less (Rs.idx s.order i) (Rs.idx s.order (x - 1)) = true
      · right
        have xg : x - 1 ≠ g := by rintro rfl; rw [stop] at c; cases c
        refine ⟨_, by simp only [e, c, not_true, if_false]; rfl, ⟨rfl, ?_, by simp [h3], by omega, by omega, ?_, ?_⟩, by omega⟩
        · exact (swap_perm o x (x - 1) (by omega) (by omega) (by omega) (by omega)).trans h2
        · intro j j0 j1
          by_cases d : j = x - 1
          · rw [d]; exact c
          · exact h6 j (by omega) j1
        · intro j j0
          simp only
          rw [idx_swap o x (x - 1) j (by omega) (by omega) (by omega) (by omega) j0]
          by_cases d : x - 1 = j
          · rw [if_pos d, h7 x (by omega), if_neg (lt_irrefl x), if_pos rfl, if_neg (by omega), if_pos d.symm]
          · rw [if_neg d]
            by_cases d2 : x = j
            · rw [if_pos d2, h7 (x - 1) (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), d2]
            · rw [if_neg d2, h7 j j0]
              split_ifs <;> omega
      · left
        exact ⟨_, by simp only [e, c, not_false_eq_true, if_true]; rfl, rfl, h2, h3, h4, h5, by simpa using c, h6, h7⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := key
  exact ⟨k1, k2, k3, r.2, k4, k5, k6, k7, k8⟩

/-- The places `lo..hi` are in order: none is less than one before it. -/
def Sorted (a : Array ℤ) (lo hi : ℤ) : Prop := ∀ i j, lo ≤ i → i < j → j < hi → less (Rs.idx a j) (Rs.idx a i) = false

/-- One round of an insertion sort keeps the order, whatever the place that stops the element. -/
theorem linear_insert_sorted (s : Sorter) (w : Weak s.less) (lo i g : ℤ) (l0 : 0 ≤ lo) (lg : lo ≤ g) (gi : g < i) (i1 : i < s.order.size)
    (hs : s.order.size < 1000000) (stop : s.less (Rs.idx s.order i) (Rs.idx s.order g) = false) (so : Sorted s.less s.order lo i) :
    Sorted s.less (s.unguarded_linear_insert (α := ℝ) i).order lo (i + 1) := by
  obtain ⟨-, -, -, k, k1, k2, k3, k4, k5⟩ := linear_insert_spec s i g (by omega) gi i1 hs stop
  have low : ∀ x, lo ≤ x → x < k → s.less (Rs.idx s.order i) (Rs.idx s.order x) = false := by
    intro x x0 x1
    by_cases c : x = k - 1
    · rw [c]; exact k3
    · exact w.neg _ _ _ k3 (so x (k - 1) x0 (by omega) (by omega))
  intro x y x0 xy y1
  rw [k5 x (by omega), k5 y (by omega)]
  split_ifs <;> first
    | omega
    | exact so _ _ (by omega) (by omega) (by omega)
    | exact low _ (by omega) (by omega)
    | exact w.asymm _ _ (k4 _ (by omega) (by omega))

/-- What a pass keeps: the comparison, the size, the elements (each as many times), and the places out of `lo..hi`. -/
structure Kept (s t : Sorter) (lo hi : ℤ) : Prop where
  less : t.less = s.less
  size : t.order.size = s.order.size
  perm : t.order.toList.Perm s.order.toList
  out : ∀ j, 0 ≤ j → (j < lo ∨ hi ≤ j) → Rs.idx t.order j = Rs.idx s.order j

theorem Kept.refl (s : Sorter) (lo hi : ℤ) : Kept s s lo hi := ⟨rfl, rfl, List.Perm.refl _, fun _ _ _ => rfl⟩

theorem Kept.trans {s t u : Sorter} {lo hi lo1 hi1 lo2 hi2 : ℤ} (h1 : Kept s t lo1 hi1) (h2 : Kept t u lo2 hi2) (a1 : lo ≤ lo1) (b1 : hi1 ≤ hi)
    (a2 : lo ≤ lo2) (b2 : hi2 ≤ hi) : Kept s u lo hi :=
  ⟨h2.less.trans h1.less, h2.size.trans h1.size, h2.perm.trans h1.perm, fun j j0 c => by
    rw [h2.out j j0 (by omega), h1.out j j0 (by omega)]⟩

theorem linear_insert_kept (s : Sorter) (i g : ℤ) (g0 : 0 ≤ g) (gi : g < i) (i1 : i < s.order.size) (hs : s.order.size < 1000000)
    (stop : s.less (Rs.idx s.order i) (Rs.idx s.order g) = false) : Kept s (s.unguarded_linear_insert (α := ℝ) i) (g + 1) (i + 1) := by
  obtain ⟨h1, h2, h3, k, k1, k2, k3, k4, k5⟩ := linear_insert_spec s i g g0 gi i1 hs stop
  refine ⟨h1, h3, h2, fun j j0 c => ?_⟩
  rw [k5 j j0]
  split_ifs <;> first | rfl | omega

theorem ext_idx (a b : Array ℤ) (h : a.size = b.size) (e : ∀ j : ℤ, 0 ≤ j → j < a.size → Rs.idx a j = Rs.idx b j) : a = b := by
  apply Array.ext h
  intro i h1 h2
  have := e i (by omega) (by omega)
  rw [idx_eq _ _ (by simpa using h1), idx_eq _ _ (by simpa using h2)] at this
  simpa using this

/-- An element that is in hand while its place `x` is taken by the one below: putting it back anywhere on the way is a permutation. -/
theorem hole_step (o o' : Array ℤ) (x : ℤ) (e : ℤ) (x0 : 1 ≤ x) (x1 : x < o'.size) (h : (Rs.setIdx o' x e).toList.Perm o.toList) :
    (Rs.setIdx (Rs.setIdx o' x (Rs.idx o' (x - 1))) (x - 1) e).toList.Perm o.toList := by
  refine List.Perm.trans ?_ h
  have := swap_perm (Rs.setIdx o' x e) x (x - 1) (by omega) (by simpa using x1) (by omega) (by simp; omega)
  convert this using 2
  refine ext_idx _ _ (by simp) (fun j j0 j1 => ?_)
  have hx : x.toNat < o'.size := by omega
  have hx' : (x - 1).toNat < o'.size := by omega
  rw [idx_setIdx _ _ _ _ (by omega) j0 (by simpa using hx'), idx_setIdx _ _ _ _ (by omega) j0 hx,
    idx_setIdx _ _ _ _ (by omega) j0 (by simpa using hx'), idx_setIdx _ _ _ _ (by omega) j0 (by simpa using hx),
    idx_setIdx _ _ _ _ (by omega) j0 hx, idx_setIdx _ _ _ _ (by omega) (by omega) hx, idx_setIdx _ _ _ _ (by omega) (by omega) hx]
  split_ifs <;> first | rfl | omega

/-- The rotation of `insertion_sort`: the element at `i` goes to `first`, the others one place up. -/
theorem rotate_spec (s : Sorter) (first i : ℤ) (f0 : 0 ≤ first) (fi : first < i) (i1 : i < s.order.size) (hs : s.order.size < 1000000)
    (r : Sorter × ℤ) (hr : Id.run (forIn [0:Rs.loopFuel] ((s, i) : Sorter × ℤ) fun _ s =>
      if ¬ s.2 > first then (pure (ForInStep.done (s.1, s.2)) : Id (ForInStep (Sorter × ℤ)))
      else pure (ForInStep.yield ({ order := Rs.setIdx s.1.order s.2 (Rs.idx s.1.order (s.2 - 1)), less := s.1.less }, s.2 - 1))) = r) :
    r.1.less = s.less ∧ (Rs.setIdx r.1.order first (Rs.idx s.order i)).size = s.order.size ∧
      (Rs.setIdx r.1.order first (Rs.idx s.order i)).toList.Perm s.order.toList ∧
      ∀ j, 0 ≤ j → Rs.idx (Rs.setIdx r.1.order first (Rs.idx s.order i)) j =
        if j < first then Rs.idx s.order j else if j = first then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1) else Rs.idx s.order j := by
  rw [← hr]
  refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ => first ≤ r.2 ∧ r.2 ≤ i ∧ r.1.less = s.less ∧ r.1.order.size = s.order.size ∧
      (Rs.setIdx r.1.order r.2 (Rs.idx s.order i)).toList.Perm s.order.toList ∧
      ∀ j, 0 ≤ j → j ≠ r.2 → Rs.idx r.1.order j = if j < r.2 then Rs.idx s.order j else if j ≤ i then Rs.idx s.order (j - 1) else Rs.idx s.order j)
    (fun r : Sorter × ℤ => r.1.less = s.less ∧ (Rs.setIdx r.1.order first (Rs.idx s.order i)).size = s.order.size ∧
      (Rs.setIdx r.1.order first (Rs.idx s.order i)).toList.Perm s.order.toList ∧
      ∀ j, 0 ≤ j → Rs.idx (Rs.setIdx r.1.order first (Rs.idx s.order i)) j =
        if j < first then Rs.idx s.order j else if j = first then Rs.idx s.order i else if j ≤ i then Rs.idx s.order (j - 1) else Rs.idx s.order j)
    (fun r => r.2.toNat) ⟨fi.le, le_refl _, rfl, rfl, ?_, fun j j0 ji => ?_⟩ (by simp only [Rs.loopFuel]; omega) ?_
  · have : Rs.setIdx s.order i (Rs.idx s.order i) = s.order := by
      refine ext_idx _ _ (by simp) (fun j j0 j1 => ?_)
      rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega)]
      split_ifs with c <;> simp [c]
    simp only [this]; exact List.Perm.refl _
  · simp only at ji ⊢
    split_ifs <;> first | rfl | omega
  · rintro - ⟨⟨o, l⟩, x⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    by_cases c : x > first
    · right
      refine ⟨_, by simp only [c, not_true, if_false]; rfl, ⟨by simp only; omega, by simp only; omega, h3, by simpa using h4, ?_, fun j j0 jx => ?_⟩,
        by simp only; omega⟩
      · exact hole_step _ _ _ _ (by omega) (by omega) h5
      · simp only at jx ⊢
        rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega)]
        by_cases d : x = j
        · rw [if_pos d, h6 (x - 1) (by omega) (by omega)]
          split_ifs <;> first | omega | rw [d]
        · rw [if_neg d, h6 j j0 (Ne.symm d)]
          split_ifs <;> first | rfl | omega
    · left
      obtain rfl : x = first := by omega
      refine ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, h3, by simpa using h4, h5, fun j j0 => ?_⟩
      simp only
      rw [idx_setIdx _ _ _ _ f0 j0 (by omega)]
      by_cases d : x = j
      · rw [if_pos d]; split_ifs <;> first | rfl | omega
      · rw [if_neg d, h6 j j0 (Ne.symm d)]
        split_ifs <;> first | rfl | omega

/-- `insertion_sort` on `first..last`: with any comparison it stays in its range and loses nothing, and with a strict weak order
the range ends up sorted. -/
theorem insertion_sort_spec (s : Sorter) (first last : ℤ) (f0 : 0 ≤ first) (fl : first < last) (l1 : last ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    Kept s (s.insertion_sort (α := ℝ) first last) first last ∧
      (Weak s.less → Sorted s.less (s.insertion_sort (α := ℝ) first last).order first last) := by
  unfold Sorter.insertion_sort
  simp only [id_bind]
  generalize hr : Id.run (forIn (Rs.rangeI (first + 1) last) _ _) = r
  have key : Kept s r first last ∧ (Weak s.less → Sorted s.less r.order first last) := by
    rw [← hr]
    refine range_inv (first + 1) last (by omega) _ _ (fun k (t : Sorter) => Kept s t first k ∧ (Weak s.less → Sorted s.less t.order first k))
      (fun t => Kept s t first last ∧ (Weak s.less → Sorted s.less t.order first last)) ⟨Kept.refl _ _ _, fun _ i j a b c => by omega⟩ (fun _ h => h) ?_
    rintro k t k0 k1 ⟨h1, h2⟩
    have ts := h1.size
    have kt : k < t.order.size := by omega
    right
    by_cases c : Sorter.lt (α := ℝ) t k first = true
    · refine ⟨_, by rw [if_pos c]; rfl, ?_⟩
      obtain ⟨q1, q2, q3, q4⟩ := rotate_spec t first k f0 (by omega) kt (by omega) _ rfl
      unfold Sorter.lt at c
      rw [h1.less] at c
      refine ⟨h1.trans (lo2 := first) (hi2 := k + 1) ⟨q1, q2, q3, fun j j0 d => ?_⟩ (le_refl _) (by omega) (le_refl _) (le_refl _), fun w => ?_⟩
      · simp only
        rw [q4 j j0]
        split_ifs <;> first | rfl | omega
      · intro x y x0 xy y1
        simp only
        rw [q4 x (by omega), q4 y (by omega)]
        have so := h2 w
        have low : ∀ z, first ≤ z → z < k → s.less (Rs.idx t.order z) (Rs.idx t.order k) = false := by
          intro z z0 z1
          by_cases e : z = first
          · rw [e]; exact w.asymm _ _ c
          · by_contra d
            have := w.trans (by simpa using d) c
            rw [so first z (le_refl _) (by omega) z1] at this; cases this
        split_ifs <;> first
          | omega
          | exact so _ _ (by omega) (by omega) (by omega)
          | exact low _ (by omega) (by omega)
    · refine ⟨_, by rw [if_neg c]; rfl, ?_⟩
      unfold Sorter.lt at c
      have c' : t.less (Rs.idx t.order k) (Rs.idx t.order first) = false := by simpa using c
      have kk := linear_insert_kept t k first f0 (by omega) kt (by omega) c'
      refine ⟨h1.trans kk (le_refl _) (by omega) (by omega) (le_refl _), fun w => ?_⟩
      have := linear_insert_sorted t (h1.less ▸ w) first k first f0 (le_refl _) (by omega) kt (by omega) c' (h1.less ▸ h2 w)
      rwa [h1.less] at this
  exact key

/-- What was in the places `0..k` is still there. -/
theorem Kept.find {s t : Sorter} {k g : ℤ} (h : Kept s t 0 k) (g0 : 0 ≤ g) (gk : g < k) (k1 : k ≤ s.order.size) :
    ∃ g', 0 ≤ g' ∧ g' < k ∧ Rs.idx t.order g' = Rs.idx s.order g := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have d : t.order.toList.drop k.toNat = s.order.toList.drop k.toNat := by
    apply List.ext_getElem (by simp [h2])
    intro i i1 i2
    simp only [List.length_drop, Array.length_toList] at i1 i2
    have := h4 (k + i) (by omega) (by omega)
    rw [idx_eq _ _ (by omega), idx_eq _ _ (by omega)] at this
    simp only [List.getElem_drop, Array.getElem_toList]
    have e : (k + i).toNat = k.toNat + i := by omega
    simpa only [e] using this
  have p : (t.order.toList.take k.toNat).Perm (s.order.toList.take k.toNat) := by
    have := h3
    rw [← List.take_append_drop k.toNat t.order.toList, ← List.take_append_drop k.toNat s.order.toList, d] at this
    exact (List.perm_append_right_iff _).mp this
  have m : Rs.idx s.order g ∈ s.order.toList.take k.toNat := by
    rw [idx_eq _ _ (by omega), List.mem_take_iff_getElem]
    exact ⟨g.toNat, by simp; omega, by simp⟩
  rw [← p.mem_iff, List.mem_take_iff_getElem] at m
  obtain ⟨i, i1, i2⟩ := m
  simp only [Array.length_toList] at i1
  refine ⟨i, by omega, by omega, ?_⟩
  rw [idx_eq _ _ (by simp; omega), ← i2]
  simp

/-- `final_insertion_sort`: it stays in the array and loses nothing as soon as each element from the seventeenth on has one before it that it is
not less than, which the partitions leave; with a strict weak order the array ends up sorted. Sixteen elements or less need nothing. -/
theorem final_insertion_sort_spec (s : Sorter) (last : ℤ) (l0 : 0 < last) (l1 : last ≤ s.order.size) (hs : s.order.size < 1000000)
    (guard : ∀ i, 16 ≤ i → i < last → ∃ g, 0 ≤ g ∧ g < i ∧ s.less (Rs.idx s.order i) (Rs.idx s.order g) = false) :
    Kept s (s.final_insertion_sort (α := ℝ) last) 0 last ∧
      (Weak s.less → Sorted s.less (s.final_insertion_sort (α := ℝ) last).order 0 last) := by
  unfold Sorter.final_insertion_sort
  simp only [id_bind]
  have T : THRESHOLD (α := ℝ) = 16 := rfl
  by_cases c : last > THRESHOLD (α := ℝ)
  swap
  · rw [if_neg c]; exact insertion_sort_spec s 0 last (le_refl _) l0 l1 hs
  rw [if_pos c]
  rw [T] at c ⊢
  obtain ⟨a1, a2⟩ := insertion_sort_spec s 0 16 (le_refl _) (by norm_num) (by omega) hs
  generalize hr : Id.run (forIn (Rs.rangeI 16 last) _ _) = r
  have key : Kept s r 0 last ∧ (Weak s.less → Sorted s.less r.order 0 last) := by
    rw [← hr]
    refine range_inv 16 last (by omega) _ _ (fun k (t : Sorter) => Kept s t 0 k ∧ (Weak s.less → Sorted s.less t.order 0 k))
      (fun t => Kept s t 0 last ∧ (Weak s.less → Sorted s.less t.order 0 last)) ⟨a1, a2⟩ (fun _ h => h) ?_
    rintro k t k0 k1 ⟨h1, h2⟩
    have ts := h1.size
    obtain ⟨g, g0, g1, g2⟩ := guard k k0 k1
    obtain ⟨g', g0', g1', g2'⟩ := h1.find g0 g1 (by omega)
    have c' : t.less (Rs.idx t.order k) (Rs.idx t.order g') = false := by
      rw [h1.less, g2', h1.out k (by omega) (Or.inr (le_refl _))]; exact g2
    refine Or.inr ⟨_, rfl, h1.trans (linear_insert_kept t k g' g0' g1' (by omega) (by omega) c') (le_refl _) (by omega) (by omega) (le_refl _),
      fun w => ?_⟩
    have := linear_insert_sorted t (h1.less ▸ w) 0 k g' (le_refl _) g0' g1' (by omega) (by omega) c' (h1.less ▸ h2 w)
    rwa [h1.less] at this
  exact key

/-- Two places change hands. -/
theorem swap_kept (s : Sorter) (i j lo hi : ℤ) (l0 : 0 ≤ lo) (i0 : lo ≤ i) (i1 : i < hi) (j0 : lo ≤ j) (j1 : j < hi) (h : hi ≤ s.order.size) :
    Kept s { order := Rs.setIdx (Rs.setIdx s.order i (Rs.idx s.order j)) j (Rs.idx s.order i), less := s.less } lo hi :=
  ⟨rfl, by simp, swap_perm _ _ _ (by omega) (by omega) (by omega) (by omega), fun k k0 c => by
    simp only
    rw [idx_swap _ _ _ _ (by omega) (by omega) (by omega) (by omega) k0, if_neg (by omega), if_neg (by omega)]⟩

/-- `move_median_to_first`: with an asymmetric comparison, transitive or not, one element that is not less than the pivot and one that the pivot is not
less than are left in the range. They are what stops the two scans of the partition. -/
theorem median_spec (s : Sorter) (w : Asymm s.less) (p a b c : ℤ) (p0 : 0 ≤ p) (pa : p < a) (ab : a < b) (bc : b < c) (c1 : c < s.order.size) :
    let t := s.move_median_to_first (α := ℝ) p a b c
    Kept s t p (c + 1) ∧
      (∃ x, a ≤ x ∧ x ≤ c ∧ s.less (Rs.idx t.order x) (Rs.idx t.order p) = false) ∧
      (∃ y, a ≤ y ∧ y ≤ c ∧ s.less (Rs.idx t.order p) (Rs.idx t.order y) = false) := by
  have sw (q x y : ℤ) (hq : a ≤ q ∧ q ≤ c) (hx : a ≤ x ∧ x ≤ c) (hy : a ≤ y ∧ y ≤ c) (qx : q ≠ x) (qy : q ≠ y)
      (l1 : s.less (Rs.idx s.order x) (Rs.idx s.order q) = false) (l2 : s.less (Rs.idx s.order q) (Rs.idx s.order y) = false) :
      let t : Sorter := { order := Rs.setIdx (Rs.setIdx s.order p (Rs.idx s.order q)) q (Rs.idx s.order p), less := s.less }
      Kept s t p (c + 1) ∧ (∃ x, a ≤ x ∧ x ≤ c ∧ s.less (Rs.idx t.order x) (Rs.idx t.order p) = false) ∧
        (∃ y, a ≤ y ∧ y ≤ c ∧ s.less (Rs.idx t.order p) (Rs.idx t.order y) = false) := by
    intro t
    have i (k : ℤ) (k0 : 0 ≤ k) := idx_swap s.order p q k p0 (by omega) (by omega) (by omega) k0
    have ip : Rs.idx t.order p = Rs.idx s.order q := by simp only [t]; rw [i p p0, if_neg (by omega), if_pos rfl]
    refine ⟨swap_kept s p q p (c + 1) p0 (le_refl _) (by omega) (by omega) (by omega) (by omega), ⟨x, hx.1, hx.2, ?_⟩, ⟨y, hy.1, hy.2, ?_⟩⟩
    · rw [ip]; simp only [t]; rw [i x (by omega), if_neg qx, if_neg (by omega)]; exact l1
    · rw [ip]; simp only [t]; rw [i y (by omega), if_neg qy, if_neg (by omega)]; exact l2
  unfold Sorter.move_median_to_first
  simp only [Sorter.lt]
  by_cases h1 : s.less (Rs.idx s.order a) (Rs.idx s.order b) = true
  · by_cases h2 : s.less (Rs.idx s.order b) (Rs.idx s.order c) = true
    · simp only [h1, h2, if_true]
      exact sw b c a (by omega) (by omega) (by omega) (by omega) (by omega) (w _ _ h2) (w _ _ h1)
    · by_cases h3 : s.less (Rs.idx s.order a) (Rs.idx s.order c) = true
      · simp only [h1, h2, h3, if_true, if_false]
        exact sw c b a (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using h2) (w _ _ h3)
      · simp only [h1, h2, h3, if_true, if_false]
        exact sw a b c (by omega) (by omega) (by omega) (by omega) (by omega) (w _ _ h1) (by simpa using h3)
  · by_cases h3 : s.less (Rs.idx s.order a) (Rs.idx s.order c) = true
    · simp only [h1, h3, if_true, if_false]
      exact sw a c b (by omega) (by omega) (by omega) (by omega) (by omega) (w _ _ h3) (by simpa using h1)
    · by_cases h2 : s.less (Rs.idx s.order b) (Rs.idx s.order c) = true
      · simp only [h1, h2, h3, if_true, if_false]
        exact sw c a b (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using h3) (w _ _ h2)
      · simp only [h1, h2, h3, if_false]
        exact sw b a c (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa using h1) (by simpa using h2)

/-- A scan upwards stops at the first place that does not hold, when there is one. -/
theorem scan_up (g : ℤ → Bool) (f x : ℤ) (fx : f ≤ x) (hx : g x = false) (b : x - f < 999999) (r : ℤ)
    (hr : Id.run (forIn [0:Rs.loopFuel] f fun _ s => if ¬ g s = true then (pure (ForInStep.done s) : Id (ForInStep ℤ)) else pure (ForInStep.yield (s + 1))) = r) :
    f ≤ r ∧ r ≤ x ∧ g r = false ∧ ∀ j, f ≤ j → j < r → g j = true := by
  rw [← hr]
  refine while_inv Rs.loopFuel f _ (fun r => f ≤ r ∧ r ≤ x ∧ ∀ j, f ≤ j → j < r → g j = true)
    (fun r => f ≤ r ∧ r ≤ x ∧ g r = false ∧ ∀ j, f ≤ j → j < r → g j = true) (fun r => (x - r).toNat)
    ⟨le_refl _, fx, fun j a b => by omega⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - r ⟨h1, h2, h3⟩
  by_cases c : g r = true
  · have : r ≠ x := by rintro rfl; rw [hx] at c; cases c
    refine Or.inr ⟨_, by simp only [c, not_true, if_false]; rfl, ⟨by omega, by omega, fun j a b => ?_⟩, by omega⟩
    by_cases d : j = r
    · rw [d]; exact c
    · exact h3 j a (by omega)
  · exact Or.inl ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, h1, h2, by simpa using c, h3⟩

theorem scan_down (g : ℤ → Bool) (f y : ℤ) (fy : y ≤ f) (hy : g y = false) (b : f - y < 999999) (r : ℤ)
    (hr : Id.run (forIn [0:Rs.loopFuel] f fun _ s => if ¬ g s = true then (pure (ForInStep.done s) : Id (ForInStep ℤ)) else pure (ForInStep.yield (s - 1))) = r) :
    y ≤ r ∧ r ≤ f ∧ g r = false ∧ ∀ j, r < j → j ≤ f → g j = true := by
  rw [← hr]
  refine while_inv Rs.loopFuel f _ (fun r => y ≤ r ∧ r ≤ f ∧ ∀ j, r < j → j ≤ f → g j = true)
    (fun r => y ≤ r ∧ r ≤ f ∧ g r = false ∧ ∀ j, r < j → j ≤ f → g j = true) (fun r => (r - y).toNat)
    ⟨fy, le_refl _, fun j a b => by omega⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - r ⟨h1, h2, h3⟩
  by_cases c : g r = true
  · have : r ≠ y := by rintro rfl; rw [hy] at c; cases c
    refine Or.inr ⟨_, by simp only [c, not_true, if_false]; rfl, ⟨by omega, by omega, fun j a b => ?_⟩, by omega⟩
    by_cases d : j = r
    · rw [d]; exact c
    · exact h3 j (by omega) b
  · exact Or.inl ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, h1, h2, by simpa using c, h3⟩

/-- `unguarded_partition`: with an asymmetric comparison, transitive or not, and the two elements that `move_median_to_first` leaves, the scans
never leave the range. The cut is in the range, nothing before it is greater than the pivot, nothing from it on is less. -/
theorem partition_spec (s : Sorter) (w : Asymm s.less) (first last p : ℤ) (p0 : 0 ≤ p) (pf : p < first) (l1 : last ≤ s.order.size)
    (hs : s.order.size < 1000000) (hx : ∃ x, first ≤ x ∧ x < last ∧ s.less (Rs.idx s.order x) (Rs.idx s.order p) = false)
    (hy : ∃ y, first ≤ y ∧ y < last ∧ s.less (Rs.idx s.order p) (Rs.idx s.order y) = false) :
    let r := s.unguarded_partition (α := ℝ) first last p
    first ≤ r.1 ∧ r.1 < last ∧ Kept s r.2 first last ∧ Rs.idx r.2.order p = Rs.idx s.order p ∧
      (∀ j, first ≤ j → j < r.1 → s.less (Rs.idx s.order p) (Rs.idx r.2.order j) = false) ∧
      ∀ j, r.1 ≤ j → j < last → s.less (Rs.idx r.2.order j) (Rs.idx s.order p) = false := by
  unfold Sorter.unguarded_partition
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  let Q (c : ℤ) (t : Sorter) : Prop := first ≤ c ∧ c < last ∧ Kept s t first last ∧ Rs.idx t.order p = Rs.idx s.order p ∧
      (∀ j, first ≤ j → j < c → s.less (Rs.idx s.order p) (Rs.idx t.order j) = false) ∧
      ∀ j, c ≤ j → j < last → s.less (Rs.idx t.order j) (Rs.idx s.order p) = false
  have key : ∃ c t, r.1 = some (c, t) ∧ Q c t := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Option (ℤ × Sorter) × Sorter × ℤ × ℤ => r.1 = none ∧ Kept s r.2.1 first last ∧ first ≤ r.2.2.1 ∧
        r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 ≤ last ∧ (∀ j, first ≤ j → j < r.2.2.1 → s.less (Rs.idx s.order p) (Rs.idx r.2.1.order j) = false) ∧
        (∀ j, r.2.2.2 ≤ j → j < last → s.less (Rs.idx r.2.1.order j) (Rs.idx s.order p) = false) ∧
        (∃ x, r.2.2.1 ≤ x ∧ x < last ∧ s.less (Rs.idx r.2.1.order x) (Rs.idx s.order p) = false) ∧
        (∃ y, first ≤ y ∧ y < r.2.2.2 ∧ s.less (Rs.idx s.order p) (Rs.idx r.2.1.order y) = false))
      (fun r => ∃ c t, r.1 = some (c, t) ∧ Q c t) (fun r => (r.2.2.2 - r.2.2.1).toNat)
      ⟨rfl, Kept.refl _ _ _, le_refl _, by obtain ⟨x, a, b, -⟩ := hx; simp only; omega, le_refl _, fun j a b => by simp only at b; omega,
        fun j a b => by simp only at a; omega, hx, hy⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨-, t, f, l⟩ ⟨rfl, k, h1, h2, h3, h4, h5, ⟨x, x1, x2, x3⟩, ⟨y, y1, y2, y3⟩⟩
    simp only at k h1 h2 h3 h4 h5 x1 x2 x3 y1 y2 y3
    have tp : Rs.idx t.order p = Rs.idx s.order p := k.out p p0 (Or.inl pf)
    have ts := k.size
    have up (a b : ℤ) : Sorter.lt (α := ℝ) t a b = s.less (Rs.idx t.order a) (Rs.idx t.order b) := by unfold Sorter.lt; rw [k.less]
    generalize hu : Id.run (forIn [0:Rs.loopFuel] f _) = u
    generalize hd : Id.run (forIn [0:Rs.loopFuel] (l - 1) _) = d
    obtain ⟨u1, u2, u3, u4⟩ := scan_up (fun a => Sorter.lt (α := ℝ) t a p) f x x1 (by simp only [up, tp]; exact x3) (by omega) u hu
    obtain ⟨d1, d2, d3, d4⟩ := scan_down (fun a => Sorter.lt (α := ℝ) t p a) (l - 1) y (by omega) (by simp only [up, tp]; exact y3) (by omega) d hd
    simp only [up, tp] at u3 u4 d3 d4
    by_cases c : u ≥ d
    · refine Or.inl ⟨_, by rw [if_pos c]; rfl, u, t, rfl, by omega, by omega, k, tp, fun j a b => ?_, fun j a b => ?_⟩
      · by_cases e : j < f
        · exact h4 j a e
        · exact w _ _ (u4 j (by omega) b)
      · by_cases e : l ≤ j
        · exact h5 j e b
        · by_cases e' : j = u
          · rw [e']; exact u3
          · exact w _ _ (d4 j (by omega) (by omega))
    · have i (j : ℤ) (j0 : 0 ≤ j) := idx_swap t.order u d j (by omega) (by omega) (by omega) (by omega) j0
      refine Or.inr ⟨_, by rw [if_neg c]; rfl, ⟨rfl, ?_, by simp only; omega, by simp only; omega, by simp only; omega, fun j a b => ?_, fun j a b => ?_,
        ⟨d, by simp only; omega, by omega, ?_⟩, ⟨u, by omega, by simp only; omega, ?_⟩⟩, by simp only; omega⟩
      · exact k.trans (swap_kept t u d first last (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      · simp only at a b ⊢
        rw [i j (by omega), if_neg (by omega)]
        by_cases e : u = j
        · rw [if_pos e]; exact d3
        · rw [if_neg e]
          by_cases e' : j < f
          · exact h4 j a e'
          · exact w _ _ (u4 j (by omega) (by omega))
      · simp only at a b ⊢
        rw [i j (by omega)]
        by_cases e : d = j
        · rw [if_pos e]; exact u3
        · rw [if_neg e, if_neg (by omega)]
          by_cases e' : l ≤ j
          · exact h5 j e' b
          · exact w _ _ (d4 j (by omega) (by omega))
      · simp only; rw [i d (by omega), if_pos rfl]; exact u3
      · simp only; rw [i u (by omega), if_neg (by omega), if_pos rfl]; exact d3
  obtain ⟨c, t, h1, h2⟩ := key
  rw [h1]
  exact h2

/-- One cut of the sort, on more than sixteen elements: the two parts are both shorter than the range, so the sort ends, and no place out of
the range is read or written. Asymmetry is enough: `precedes_asymm` gives it for the operations, for which `precedes` is no order. -/
theorem partition_pivot_spec (s : Sorter) (w : Asymm s.less) (first last : ℤ) (f0 : 0 ≤ first) (fl : first + 16 < last) (l1 : last ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    let r := s.unguarded_partition_pivot (α := ℝ) first last
    first < r.1 ∧ r.1 < last ∧ Kept s r.2 first last ∧
      (∀ j, first ≤ j → j < r.1 → s.less (Rs.idx r.2.order first) (Rs.idx r.2.order j) = false) ∧
      ∀ j, r.1 ≤ j → j < last → s.less (Rs.idx r.2.order j) (Rs.idx r.2.order first) = false := by
  have irr : ∀ x, s.less x x = false := by
    intro x; by_contra c; have := w x x (by simpa using c); rw [this] at c; exact c rfl
  unfold Sorter.unguarded_partition_pivot
  simp only [id_run, id_pure]
  have md : Int.tdiv (last - first) 2 = (last - first) / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [md]
  obtain ⟨m1, ⟨x, x1, x2, x3⟩, ⟨y, y1, y2, y3⟩⟩ := median_spec s w first (first + 1) (first + (last - first) / 2) (last - 1) f0 (by omega) (by omega) (by omega) (by omega)
  generalize Sorter.move_median_to_first (α := ℝ) s first (first + 1) (first + (last - first) / 2) (last - 1) = t at m1 x3 y3 ⊢
  have w' : Asymm t.less := by rw [m1.less]; exact w
  have := partition_spec t w' (first + 1) last first f0 (by omega) (by rw [m1.size]; exact l1) (by rw [m1.size]; exact hs)
    ⟨x, x1, by omega, by rw [m1.less]; exact x3⟩ ⟨y, y1, by omega, by rw [m1.less]; exact y3⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := this
  rw [m1.less] at p5 p6
  refine ⟨by omega, p2, m1.trans p3 (le_refl _) (by omega) (by omega) (le_refl _), fun j a b => ?_, fun j a b => ?_⟩
  · by_cases e : j = first
    · rw [e]; exact irr _
    · rw [p4]; exact p5 j (by omega) b
  · rw [p4]; exact p6 j a b

/-- The hole of a heap goes from `i` to `j`: the element of `j` fills it, and the one in hand will go to `j`. -/
theorem hole_move (o o' : Array ℤ) (i j e : ℤ) (i0 : 0 ≤ i) (i1 : i < o'.size) (j0 : 0 ≤ j) (j1 : j < o'.size) (ij : i ≠ j)
    (h : (Rs.setIdx o' i e).toList.Perm o.toList) : (Rs.setIdx (Rs.setIdx o' i (Rs.idx o' j)) j e).toList.Perm o.toList := by
  refine List.Perm.trans ?_ h
  have := swap_perm (Rs.setIdx o' i e) i j i0 (by simpa using i1) j0 (by simpa using j1)
  convert this using 2
  refine ext_idx _ _ (by simp) (fun k k0 k1 => ?_)
  have hx : i.toNat < o'.size := by omega
  have hx' : j.toNat < o'.size := by omega
  rw [idx_setIdx _ _ _ _ j0 k0 (by simpa using hx'), idx_setIdx _ _ _ _ i0 k0 hx,
    idx_setIdx _ _ _ _ j0 k0 (by simpa using hx'), idx_setIdx _ _ _ _ i0 k0 (by simpa using hx),
    idx_setIdx _ _ _ _ i0 k0 hx, idx_setIdx _ _ _ _ i0 j0 hx, idx_setIdx _ _ _ _ i0 i0 hx]
  split_ifs <;> first | rfl | omega

/-- What the two loops of `adjust_heap` keep: with the value put back in the hole, the elements are the same, in and out of the heap. -/
structure Hole (s t : Sorter) (first top len value hole : ℤ) : Prop where
  less : t.less = s.less
  size : t.order.size = s.order.size
  lo : 0 ≤ hole
  hi : hole < len
  perm : (Rs.setIdx t.order (first + hole) value).toList.Perm (Rs.setIdx s.order (first + top) value).toList
  out : ∀ j, 0 ≤ j → (j < first ∨ first + len ≤ j) → Rs.idx t.order j = Rs.idx s.order j

theorem Hole.move {s t : Sorter} {first top len value hole : ℤ} (h : Hole s t first top len value hole) (f0 : 0 ≤ first) (l : first + len ≤ s.order.size)
    (c : ℤ) (c0 : 0 ≤ c) (c1 : c < len) (hc : hole ≠ c) :
    Hole s { order := Rs.setIdx t.order (first + hole) (Rs.idx t.order (first + c)), less := t.less } first top len value c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, by simp [h2], c0, c1, hole_move _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) h5, fun j j0 d => ?_⟩
  simp only
  rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega), if_neg (by omega)]
  exact h6 j j0 d

theorem half_sat (x : ℤ) (x0 : -1 ≤ x) (x1 : x < 1000000) : Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) x)) 2 = (if x < 0 then 0 else x) / 2 := by
  have : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) x) = if x < 0 then 0 else x := by unfold Rs.imax Rs.imin; split_ifs <;> omega
  rw [this, Int.tdiv_eq_ediv_of_nonneg (by split_ifs <;> omega)]

/-- The hole goes up while the parent is less. -/
theorem Hole.up {s t : Sorter} {first top len value hole : ℤ} (h : Hole s t first top len value hole) (f0 : 0 ≤ first) (t0 : 0 ≤ top)
    (l : first + len ≤ s.order.size) (hs : s.order.size < 1000000) (r : Sorter × ℤ × ℤ)
    (hr : Id.run (forIn [0:Rs.loopFuel] ((t, hole, Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (hole - 1))) 2) : Sorter × ℤ × ℤ) fun _ s =>
      if ¬ (s.2.1 > top ∧ s.1.less (Rs.idx s.1.order (first + s.2.2)) value = true) then
        (pure (ForInStep.done (s.1, s.2.1, s.2.2)) : Id (ForInStep (Sorter × ℤ × ℤ)))
      else pure (ForInStep.yield ({ order := Rs.setIdx s.1.order (first + s.2.1) (Rs.idx s.1.order (first + s.2.2)), less := s.1.less }, s.2.2,
        Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (s.2.2 - 1))) 2))) = r) :
    Hole s r.1 first top len value r.2.1 := by
  rw [← hr]
  refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ × ℤ => Hole s r.1 first top len value r.2.1 ∧
      r.2.2 = Int.tdiv (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (r.2.1 - 1))) 2) (fun r => Hole s r.1 first top len value r.2.1) (fun r => r.2.1.toNat)
    ⟨h, rfl⟩ (by have := h.hi; simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨t, x, p⟩ ⟨k, e⟩
  simp only at k e
  have x1 := k.hi
  have x0 := k.lo
  by_cases c : x > top ∧ t.less (Rs.idx t.order (first + p)) value = true
  · rw [half_sat _ (by omega) (by omega), if_neg (by omega)] at e
    refine Or.inr ⟨_, by simp only [c, and_self, not_true, if_false]; rfl, ⟨k.move f0 l p (by omega) (by omega) (by omega), rfl⟩, by simp only; omega⟩
  · exact Or.inl ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, k⟩

/-- `adjust_heap` never leaves the heap and loses nothing, whatever the comparison. -/
theorem adjust_heap_spec (s : Sorter) (first top len value : ℤ) (f0 : 0 ≤ first) (t0 : 0 ≤ top) (t1 : top < len) (l : first + len ≤ s.order.size)
    (hs : s.order.size < 1000000) :
    let t := s.adjust_heap (α := ℝ) first top len value
    t.less = s.less ∧ t.order.size = s.order.size ∧ t.order.toList.Perm (Rs.setIdx s.order (first + top) value).toList ∧
      ∀ j, 0 ≤ j → (j < first ∨ first + len ≤ j) → Rs.idx t.order j = Rs.idx s.order j := by
  have fin {t : Sorter} {x : ℤ} (h : Hole s t first top len value x) :
      t.less = s.less ∧ (Rs.setIdx t.order (first + x) value).size = s.order.size ∧
        (Rs.setIdx t.order (first + x) value).toList.Perm (Rs.setIdx s.order (first + top) value).toList ∧
        ∀ j, 0 ≤ j → (j < first ∨ first + len ≤ j) → Rs.idx (Rs.setIdx t.order (first + x) value) j = Rs.idx s.order j := by
    have x0 := h.lo
    have x1 := h.hi
    have ts := h.size
    refine ⟨h.less, by simp [ts], h.perm, fun j j0 d => ?_⟩
    rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega), if_neg (by omega)]
    exact h.out j j0 d
  unfold Sorter.adjust_heap
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] ((s, top, top) : Sorter × ℤ × ℤ) _) = r
  have key : Hole s r.1 first top len value r.2.1 ∧ r.2.2 = r.2.1 := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ × ℤ => Hole s r.1 first top len value r.2.1 ∧ r.2.2 = r.2.1)
      (fun r => Hole s r.1 first top len value r.2.1 ∧ r.2.2 = r.2.1) (fun r => (len - r.2.1).toNat)
      ⟨⟨rfl, rfl, t0, t1, List.Perm.refl _, fun _ _ _ => rfl⟩, rfl⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨t, x, y⟩ ⟨k, e⟩
    simp only at k e
    subst y
    have x0 := k.lo
    have x1 := k.hi
    simp only
    rw [half_sat _ (by omega) (by omega), if_neg (by omega : ¬ len - 1 < 0)]
    by_cases c : x < (len - 1) / 2
    · rw [if_neg (not_not.mpr c)]
      split_ifs
      · refine Or.inr ⟨_, rfl, ⟨?_, rfl⟩, by simp only; omega⟩
        have := k.move f0 l (2 * (x + 1) - 1) (by omega) (by omega) (by omega)
        simpa only using this
      · exact Or.inr ⟨_, rfl, ⟨k.move f0 l (2 * (x + 1)) (by omega) (by omega) (by omega), rfl⟩, by simp only; omega⟩
    · rw [if_pos c]; exact Or.inl ⟨_, rfl, k, rfl⟩
  obtain ⟨k, e⟩ := key
  have x0 := k.lo
  have x1 := k.hi
  by_cases c : decide (len.emod 2 = 0) = true ∧ r.2.2 = (len - 2).tdiv 2
  · simp only [if_pos c]
    have c1 : len % 2 = 0 := of_decide_eq_true c.1
    have c2 := c.2
    rw [e, Int.tdiv_eq_ediv_of_nonneg (by omega)] at c2
    have m := k.move f0 l (2 * (r.2.1 + 1) - 1) (by omega) (by omega) (by omega)
    rw [← add_sub_assoc] at m
    rw [e]
    exact fin (m.up f0 t0 l hs _ rfl)
  · simp only [if_neg c]
    exact fin (k.up f0 t0 l hs _ rfl)

theorem adjust_heap_kept (s : Sorter) (first len x : ℤ) (f0 : 0 ≤ first) (x0 : 0 ≤ x) (x1 : x < len) (l : first + len ≤ s.order.size)
    (hs : s.order.size < 1000000) : Kept s (s.adjust_heap (α := ℝ) first x len (Rs.idx s.order (first + x))) first (first + len) := by
  obtain ⟨h1, h2, h3, h4⟩ := adjust_heap_spec s first x len (Rs.idx s.order (first + x)) f0 x0 x1 l hs
  have : Rs.setIdx s.order (first + x) (Rs.idx s.order (first + x)) = s.order := by
    refine ext_idx _ _ (by simp) (fun j j0 j1 => ?_)
    rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega)]
    split_ifs with c <;> simp [c]
  rw [this] at h3
  exact ⟨h1, h2, h3, h4⟩

theorem make_heap_kept (s : Sorter) (first last : ℤ) (f0 : 0 ≤ first) (fl : first ≤ last) (l : last ≤ s.order.size) (hs : s.order.size < 1000000) :
    Kept s (s.make_heap (α := ℝ) first last) first last := by
  unfold Sorter.make_heap
  simp only [id_bind]
  by_cases c : last - first < 2
  · simp only [if_pos c]; exact Kept.refl _ _ _
  simp only [if_neg c]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : Kept s r.2.1 first last ∧ (r.1 = none ∨ r.1 = some r.2.1) := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Option Sorter × Sorter × ℤ => Kept s r.2.1 first last ∧ 0 ≤ r.2.2 ∧ r.2.2 < last - first)
      (fun r => Kept s r.2.1 first last ∧ (r.1 = none ∨ r.1 = some r.2.1)) (fun r => r.2.2.toNat)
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
    · rw [if_pos d]; exact Or.inl ⟨_, rfl, k2, Or.inr rfl⟩
    · rw [if_neg d]; exact Or.inr ⟨_, rfl, ⟨k2, by simp only; omega, by simp only; omega⟩, by simp only; omega⟩
  rcases key with ⟨k, h | h⟩ <;> rw [h] <;> exact k

/-- `partial_sort`, where the sort goes when it has cut too many times: in its range and without a loss, whatever the comparison. -/
theorem partial_sort_kept (s : Sorter) (first last : ℤ) (f0 : 0 ≤ first) (fl : first ≤ last) (l : last ≤ s.order.size) (hs : s.order.size < 1000000) :
    Kept s (s.partial_sort (α := ℝ) first last) first last := by
  unfold Sorter.partial_sort
  simp only [id_bind]
  have m := make_heap_kept s first last f0 fl l hs
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : Kept s r.1 first last := by
    rw [← hr]
    refine while_inv Rs.loopFuel _ _ (fun r : Sorter × ℤ => Kept s r.1 first last ∧ r.2 ≤ last) (fun r => Kept s r.1 first last)
      (fun r => (r.2 - first).toNat) ⟨m, le_refl _⟩ (by simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨t, e⟩ ⟨k, e1⟩
    simp only at k e1
    have ts := k.size
    simp only
    by_cases d : e - first > 1
    · rw [if_neg (not_not.mpr d)]
      refine Or.inr ⟨_, rfl, ⟨k.trans (lo2 := first) (hi2 := last) ?_ (le_refl _) (le_refl _) (le_refl _) (le_refl _), by simp only; omega⟩, by simp only; omega⟩
      obtain ⟨h1, h2, h3, h4⟩ := adjust_heap_spec { order := Rs.setIdx t.order (e - 1) (Rs.idx t.order first), less := t.less } first 0 (e - 1 - first)
        (Rs.idx t.order (e - 1)) f0 (le_refl _) (by omega) (by simp; omega) (by simp; omega)
      refine ⟨h1, by simpa using h2, ?_, fun j j0 c => ?_⟩
      · refine h3.trans ?_
        rw [add_zero]
        exact swap_perm t.order (e - 1) first (by omega) (by omega) f0 (by omega)
      · rw [h4 j j0 (by omega)]
        simp only
        rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega), if_neg (by omega)]
    · rw [if_pos d]; exact Or.inl ⟨_, rfl, k⟩
  exact key

/-- The whole sort, from what its recursive part leaves. `introsort_loop` calls itself: the model cannot open it, so what the theorems above give for
each of its steps is a hypothesis here. Then `sorted_indices` gives every index once, whatever the comparison, and in order when `less` is one. -/
theorem sorted_indices_of_loop (len : ℤ) (less : ℤ → ℤ → Bool) (l0 : 0 ≤ len) (l1 : len < 1000000)
    (loop : ∀ s : Sorter, s.less = less → s.order.size = len → ∀ depth, Kept s (s.introsort_loop (α := ℝ) 0 len depth) 0 len ∧
      ∀ i, 16 ≤ i → i < len → ∃ g, 0 ≤ g ∧ g < i ∧
        less (Rs.idx (s.introsort_loop (α := ℝ) 0 len depth).order i) (Rs.idx (s.introsort_loop (α := ℝ) 0 len depth).order g) = false) :
    (sorted_indices (α := ℝ) len less).toList.Perm (Rs.rangeI 0 len).toList ∧ (Weak less → Sorted less (sorted_indices (α := ℝ) len less) 0 len) := by
  unfold sorted_indices
  simp only [id_bind]
  by_cases c : len > 1
  swap
  · simp only [if_neg c]
    exact ⟨List.Perm.refl _, fun _ i j a b d => by omega⟩
  simp only [if_pos c]
  generalize (2 * _ : ℤ) = depth
  obtain ⟨k, g⟩ := loop { order := Rs.rangeI 0 len, less := less } rfl (by simp; omega) depth
  have sz := k.size
  simp only [rangeI_size] at sz
  obtain ⟨f1, f2⟩ := final_insertion_sort_spec (Sorter.introsort_loop (α := ℝ) { order := Rs.rangeI 0 len, less := less } 0 len depth) len (by omega)
    (by omega) (by omega) (by rw [k.less]; exact g)
  rw [k.less] at f2
  exact ⟨f1.perm.trans k.perm, f2⟩

end ProjModel.Gen.iso19111.introsort
