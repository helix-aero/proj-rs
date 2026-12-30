import ProjProofs.LemmasC
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_pages`: the cell pointers of a page, and the groups kept ready -/

namespace ProjModel.T4PageCells

open Gen.projdb_pages

variable {α : Type} [Num α]

theorem t4_idx_setIdx (a : Array Int) (i j v : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i < a.size) :
    Rs.idx (Rs.setIdx a i v) j = if j = i then v else Rs.idx a j := by
  have hi' : i.toNat < a.size := by omega
  unfold Rs.idx Rs.setIdx
  by_cases e : j = i
  · subst e; simp [Array.getD, hi']
  · have e' : ¬ i.toNat = j.toNat := by omega
    simp only [if_neg e, Array.getD, Array.size_setIfInBounds]
    split_ifs with q
    · exact Array.getElem_setIfInBounds_ne q e'
    · rfl

theorem t4_idx_slice (a : Array Int) (lo hi i : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (h : lo + i < hi) (hs : hi ≤ a.size) :
    Rs.idx (Rs.slice a lo hi) i = Rs.idx a (lo + i) := by
  have e : (lo + i).toNat = lo.toNat + i.toNat := by omega
  have h1 : lo.toNat + i.toNat < a.size := by omega
  have h2 : i.toNat < min hi.toNat a.size - lo.toNat := by omega
  simp [Rs.idx, Rs.slice, Array.getD, e, h1, h2]

theorem t4_be2 (a b : Int) : Rs.leInt #[a, b].reverse = 256 * a + b := by
  simp [Rs.leInt]; ring

/-- Sum of the first `k` sizes of a page: the high bytes come first, then the low ones. -/
def t4_sizes (page : Array Int) (array cells : Int) : Nat → Int
  | 0 => 0
  | k + 1 => t4_sizes page array cells k + (256 * Rs.idx page (array + k) + Rs.idx page (array + cells + k))

/-- Pointer of cell `k`: the page size less the sizes up to that cell, on 16 bits. -/
def t4_pointer (page : Array Int) (array cells : Int) (k : Nat) : Int :=
  (4096 - t4_sizes page array cells (k + 1)) % 65536

/-- A page that is not a page of a b-tree stays as it is; a page whose table of cells goes past its end is refused. -/
theorem t4_unfilter_other (index : Int) (page out : Array Int) (start array cells : Int)
    (hs : start = if index = 0 then 100 else 0) (hc : cells = 256 * Rs.idx page (start + 3) + Rs.idx page (start + 4)) :
    ((Rs.idx page start ≠ 2 ∧ Rs.idx page start ≠ 5 ∧ Rs.idx page start ≠ 10 ∧ Rs.idx page start ≠ 13) →
      unfilter (α := α) index page out = (some (), out))
    ∧ (((Rs.idx page start = 2 ∨ Rs.idx page start = 5) ∧ array = start + 12
        ∨ (Rs.idx page start = 10 ∨ Rs.idx page start = 13) ∧ array = start + 8) →
      (cells < 0 ∨ array + 2 * cells > page.size) → unfilter (α := α) index page out = (none, out)) := by
  unfold unfilter
  simp only [← hs, t4_be2, ← hc]
  constructor
  · rintro ⟨n1, n2, n3, n4⟩
    split
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rfl
  · intro hk hb
    rcases hk with ⟨k | k, rfl⟩ | ⟨k | k, rfl⟩ <;>
    · simp only [k]
      rw [if_neg]
      · rfl
      · simp only [Int.ofNat_eq_natCast]; omega

/-- The cell pointers of a b-tree page: pointer `k` is written on two bytes, the high one first, at `array + 2 k`, and every
other byte of the page stays. -/
theorem t4_unfilter_cells (index : Int) (page out : Array Int) (start array cells : Int)
    (hs : start = if index = 0 then 100 else 0) (hc : cells = 256 * Rs.idx page (start + 3) + Rs.idx page (start + 4))
    (hk : (Rs.idx page start = 2 ∨ Rs.idx page start = 5) ∧ array = start + 12
        ∨ (Rs.idx page start = 10 ∨ Rs.idx page start = 13) ∧ array = start + 8)
    (h0 : 0 ≤ cells) (hb : array + 2 * cells ≤ page.size) (ho : out.size = page.size) :
    ∃ r, unfilter (α := α) index page out = (some (), r) ∧ r.size = out.size
      ∧ (∀ k : Nat, k < cells → Rs.idx r (array + 2 * k) = t4_pointer page array cells k / 256
        ∧ Rs.idx r (array + 2 * k + 1) = t4_pointer page array cells k % 256)
      ∧ ∀ i, 0 ≤ i → (i < array ∨ array + 2 * cells ≤ i) → Rs.idx r i = Rs.idx out i := by
  have ha : 0 ≤ array := by
    have : 0 ≤ start := by rw [hs]; split_ifs <;> norm_num
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have key : ∀ (f : Int → Array Int × Int → Id (ForInStep (Array Int × Int))),
      (∀ i s, 0 ≤ i → i < cells → f i s = .yield
        ⟨Rs.setIdx (Rs.setIdx s.1 (array + 2 * i) (Rs.wrapU 8 (Rs.shr (Rs.wrapU 16 (s.2 - (256 * Rs.idx page (array + i) + Rs.idx page (array + cells + i)))) 8)))
          (array + 2 * i + 1) (Rs.wrapU 8 (Rs.bitAnd (Rs.wrapU 16 (s.2 - (256 * Rs.idx page (array + i) + Rs.idx page (array + cells + i)))) 255)),
          Rs.wrapU 16 (s.2 - (256 * Rs.idx page (array + i) + Rs.idx page (array + cells + i)))⟩) →
      ∀ r, Id.run (forIn (Rs.rangeI 0 cells) ((out, 4096) : Array Int × Int) f) = r →
        r.1.size = out.size ∧ (∀ k : Nat, k < cells → Rs.idx r.1 (array + 2 * k) = t4_pointer page array cells k / 256
        ∧ Rs.idx r.1 (array + 2 * k + 1) = t4_pointer page array cells k % 256)
        ∧ ∀ i, 0 ≤ i → (i < array ∨ array + 2 * cells ≤ i) → Rs.idx r.1 i = Rs.idx out i := by
    rintro f hf r rfl
    refine LotC.range_inv 0 cells h0 _ f
      (fun n s => s.2 = (4096 - t4_sizes page array cells n.toNat) % 65536 ∧ s.1.size = out.size
        ∧ (∀ k : Nat, k < n → Rs.idx s.1 (array + 2 * k) = t4_pointer page array cells k / 256
          ∧ Rs.idx s.1 (array + 2 * k + 1) = t4_pointer page array cells k % 256)
        ∧ ∀ i, 0 ≤ i → (i < array ∨ array + 2 * n ≤ i) → Rs.idx s.1 i = Rs.idx out i)
      (fun r => r.1.size = out.size ∧ (∀ k : Nat, k < cells → Rs.idx r.1 (array + 2 * k) = t4_pointer page array cells k / 256
        ∧ Rs.idx r.1 (array + 2 * k + 1) = t4_pointer page array cells k % 256)
        ∧ ∀ i, 0 ≤ i → (i < array ∨ array + 2 * cells ≤ i) → Rs.idx r.1 i = Rs.idx out i) ?_ ?_ ?_
    · exact ⟨by simp [t4_sizes], rfl, fun k hk => by omega, fun i _ _ => rfl⟩
    · rintro s ⟨-, h⟩; exact h
    · rintro n ⟨o, ptr⟩ hn0 hn ⟨h1, h2, h3, h4⟩
      refine .inr ⟨_, hf n _ hn0 hn, ?_⟩
      simp only at h1 h2 h3 h4 ⊢
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      have hp : Rs.wrapU 16 (ptr - (256 * Rs.idx page (array + m) + Rs.idx page (array + cells + m)))
          = t4_pointer page array cells m := by
        rw [h1]
        simp only [Rs.wrapU, t4_pointer, t4_sizes, Int.toNat_natCast]
        norm_num
        congr 1; ring
      rw [hp]
      have hr : 0 ≤ t4_pointer page array cells m ∧ t4_pointer page array cells m < 65536 :=
        ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      generalize hq : t4_pointer page array cells m = q at hr
      have b1 : Rs.wrapU 8 (Rs.shr q 8) = q / 256 := by
        show (q / 2 ^ 8) % 2 ^ 8 = _; norm_num; omega
      have b2 : Rs.wrapU 8 (Rs.bitAnd q 255) = q % 256 := by
        unfold Rs.wrapU Rs.bitAnd
        rw [show (255 : Int).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        simp only [Int.ofNat_eq_natCast]; norm_num; omega
      rw [b1, b2]
      have z1 : (Rs.setIdx o (array + 2 * m) (q / 256)).size = o.size := by simp [Rs.setIdx]
      have look : ∀ i, 0 ≤ i → Rs.idx (Rs.setIdx (Rs.setIdx o (array + 2 * m) (q / 256)) (array + 2 * m + 1) (q % 256)) i
          = if i = array + 2 * m + 1 then q % 256 else if i = array + 2 * m then q / 256 else Rs.idx o i := by
        intro i hi
        rw [t4_idx_setIdx _ _ _ _ (by omega) hi (by omega), t4_idx_setIdx _ _ _ _ (by omega) hi (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hq, show ((m : Int) + 1).toNat = m + 1 by omega]; rfl
      · simp [Rs.setIdx, h2]
      · intro k hk
        rw [look _ (by omega), look _ (by omega)]
        by_cases e : k = m
        · subst e; rw [hq]
          rw [if_neg (by omega), if_pos rfl, if_pos rfl]; exact ⟨rfl, rfl⟩
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact h3 k (by omega)
      · intro i hi hh
        rw [look _ hi, if_neg (by omega), if_neg (by omega)]
        exact h4 i hi (by omega)
  have hsz : ((Rs.slice page array (array + 2 * cells)).size : Int) = 2 * cells := by
    simp only [Rs.slice, Array.size_extract]; omega
  have hm : Rs.imin cells (Int.tdiv (Int.ofNat out.size - array) 2) = cells := by
    simp only [Rs.imin, Int.ofNat_eq_natCast]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  have hb' : array ≤ array + 2 * cells ∧ array + 2 * cells ≤ Int.ofNat page.size :=
    ⟨by omega, by simp only [Int.ofNat_eq_natCast]; omega⟩
  have hp : (if (0 : Int) ≤ PAGE (α := α) ∧ PAGE (α := α) ≤ (2 ^ 16 - 1) then Except.ok (PAGE (α := α)) else Except.error ()).toOption
      = some (4096 : Int) := rfl
  have lohi : ∀ i, 0 ≤ i → i < cells →
      Rs.idx (Rs.slice (Rs.slice page array (array + 2 * cells)) 0 cells) i = Rs.idx page (array + i)
      ∧ Rs.idx (Rs.slice (Rs.slice page array (array + 2 * cells)) cells
          (Int.ofNat (Rs.slice page array (array + 2 * cells)).size)) i = Rs.idx page (array + cells + i) := by
    intro i hi hl
    simp only [Int.ofNat_eq_natCast, hsz]
    rw [t4_idx_slice _ _ _ _ le_rfl hi (by omega) (by omega), t4_idx_slice _ _ _ _ ha (by omega) (by omega) (by omega),
      t4_idx_slice _ _ _ _ h0 hi (by omega) (by omega), t4_idx_slice _ _ _ _ ha (by omega) (by omega) (by omega)]
    constructor <;> congr 1 <;> ring
  unfold unfilter
  simp only [← hs, t4_be2, ← hc]
  rcases hk with ⟨k | k, rfl⟩ | ⟨k | k, rfl⟩ <;>
  · simp only [k, if_pos hb', hp, hm]
    refine ⟨_, rfl, key _ ?_ _ rfl⟩
    intro i s hi hl
    rw [(lohi i hi hl).1, (lohi i hi hl).2]; rfl

/-- `unfilter` undoes the filter of the packer: take a page `orig` of bytes, put in the place of its cell pointers the sizes
they imply (the pointer before, or 4096, less this one, on 16 bits), the high bytes first and then the low ones, and
`unfilter` gives `orig` back, every byte of it. -/
theorem t4_unfilter_undoes (index : Int) (page orig : Array Int) (start array cells : Int)
    (hs : start = if index = 0 then 100 else 0) (hc : cells = 256 * Rs.idx page (start + 3) + Rs.idx page (start + 4))
    (hk : (Rs.idx page start = 2 ∨ Rs.idx page start = 5) ∧ array = start + 12
        ∨ (Rs.idx page start = 10 ∨ Rs.idx page start = 13) ∧ array = start + 8)
    (h0 : 0 ≤ cells) (hb : array + 2 * cells ≤ page.size) (ho : page.size = orig.size)
    (bytes : ∀ i : Int, 0 ≤ i → i < orig.size → 0 ≤ Rs.idx orig i ∧ Rs.idx orig i < 256)
    (outside : ∀ i : Int, 0 ≤ i → (i < array ∨ array + 2 * cells ≤ i) → Rs.idx page i = Rs.idx orig i)
    (sizes : ∀ k : Nat, k < cells → 256 * Rs.idx page (array + k) + Rs.idx page (array + cells + k)
      = ((if k = 0 then 4096 else 256 * Rs.idx orig (array + 2 * (k - 1)) + Rs.idx orig (array + 2 * (k - 1) + 1))
        - (256 * Rs.idx orig (array + 2 * k) + Rs.idx orig (array + 2 * k + 1))) % 65536) :
    unfilter (α := α) index page page = (some (), orig) := by
  have ha : 0 ≤ array := by
    have : 0 ≤ start := by rw [hs]; split_ifs <;> norm_num
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  obtain ⟨r, h1, h2, h3, h4⟩ := t4_unfilter_cells (α := α) index page page start array cells hs hc hk h0 hb rfl
  have ptr : ∀ k : Nat, k < cells → t4_pointer page array cells k = 256 * Rs.idx orig (array + 2 * k) + Rs.idx orig (array + 2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk'
      have q := sizes 0 hk'
      have b1 := bytes (array + 2 * (0 : Nat)) (by omega) (by omega)
      have b2 := bytes (array + 2 * (0 : Nat) + 1) (by omega) (by omega)
      unfold t4_pointer t4_sizes t4_sizes
      rw [q]
      simp only [if_true]
      omega
    | succ k ih =>
      intro hk'
      have i := ih (by push_cast at hk'; omega)
      have q := sizes (k + 1) hk'
      have b1 := bytes (array + 2 * ((k + 1 : Nat) : Int)) (by omega) (by omega)
      have b2 := bytes (array + 2 * ((k + 1 : Nat) : Int) + 1) (by omega) (by omega)
      rw [if_neg (by omega), show ((k + 1 : Nat) : Int) - 1 = (k : Int) by push_cast; ring, ← i] at q
      unfold t4_pointer at i q ⊢
      rw [t4_sizes, q]
      omega
  rw [h1]
  refine Prod.ext rfl ?_
  apply Array.ext (by rw [h2, ho])
  intro i i1 i2
  have g : Rs.idx r i = Rs.idx orig i := by
    by_cases c : (i : Int) < array ∨ array + 2 * cells ≤ i
    · rw [h4 i (by omega) c, outside i (by omega) c]
    · obtain ⟨k, hk1⟩ : ∃ k : Nat, (i : Int) = array + 2 * k ∨ (i : Int) = array + 2 * k + 1 :=
        ⟨((i - array) / 2).toNat, by omega⟩
      have kl : (k : Int) < cells := by omega
      have b1 := bytes (array + 2 * k) (by omega) (by omega)
      have b2 := bytes (array + 2 * k + 1) (by omega) (by omega)
      have p := ptr k kl
      have w := h3 k kl
      rcases hk1 with e | e
      · rw [e, w.1, p]; omega
      · rw [e, w.2, p]; omega
  simpa [Rs.idx, Array.getD, i1, i2] using g

/-- What `give_back` keeps. The groups are never more than `READY` (8) and no two have one id, if it was so before. The group
of that id is there after the call, the others come from the list, and only the oldest one leaves, when the list is full. -/
theorem t4_give_back (p : Pages) (g : Group) (h8 : p.ready.size ≤ 8)
    (hd : (p.ready.toList.map Group.id').Nodup) :
    (p.give_back (α := α) g).size ≤ 8
    ∧ ((p.give_back (α := α) g).toList.map Group.id').Nodup
    ∧ (∃ x ∈ p.give_back (α := α) g, x.id' = g.id')
    ∧ p.give_back (α := α) g = if ∃ x ∈ p.ready, x.id' = g.id' then p.ready
        else if p.ready.size = 8 then (p.ready.eraseIdxIfInBounds 0).push g else p.ready.push g := by
  have e : p.give_back (α := α) g = if ∃ x ∈ p.ready, x.id' = g.id' then p.ready
        else if p.ready.size = 8 then (p.ready.eraseIdxIfInBounds 0).push g else p.ready.push g := by
    unfold Pages.give_back
    have r : (Except.ok p.ready : Except Unit (Array Group)).toOption.getD default = p.ready := rfl
    simp only [r, show (READY (α := α) : Int) = 8 from rfl]
    have c : ((p.ready.any fun (o : Group) => decide (o.id' = g.id')) = true) ↔ ∃ x ∈ p.ready, x.id' = g.id' := by
      rw [Array.any_eq_true']; simp
    by_cases q : ∃ x ∈ p.ready, x.id' = g.id'
    · rw [if_pos (c.2 q), if_pos q]; rfl
    · rw [if_neg (fun h => q (c.1 h)), if_neg q]
      by_cases s : p.ready.size = 8
      · rw [if_pos s, if_pos (by simp only [Int.ofNat_eq_natCast]; omega)]; rfl
      · rw [if_neg s, if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]; rfl
  refine ⟨?_, ?_, ?_, e⟩
  all_goals rw [e]
  all_goals by_cases q : ∃ x ∈ p.ready, x.id' = g.id'
  · rw [if_pos q]; exact h8
  · rw [if_neg q]
    by_cases s : p.ready.size = 8
    · rw [if_pos s]; simp [Array.eraseIdxIfInBounds, s]
    · rw [if_neg s]; simp; omega
  · rw [if_pos q]; exact hd
  · rw [if_neg q]
    have q' : g.id' ∉ p.ready.toList.map Group.id' := by
      intro h
      obtain ⟨x, hx, hi⟩ := List.mem_map.1 h
      exact q ⟨x, by simpa using hx, hi⟩
    by_cases s : p.ready.size = 8
    · rw [if_pos s]
      have t : (p.ready.eraseIdxIfInBounds 0).toList = p.ready.toList.tail := by
        rw [Array.eraseIdxIfInBounds, dif_pos (by omega)]; simp
      rw [Array.toList_push, t, List.map_append, List.nodup_append, List.map_tail]
      refine ⟨hd.sublist (List.tail_sublist _), by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; subst hab
      exact q' (List.mem_of_mem_tail ha)
    · rw [if_neg s, Array.toList_push, List.map_append, List.nodup_append]
      refine ⟨hd, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; subst hab
      exact q' ha
  · rw [if_pos q]; exact q
  · rw [if_neg q]
    by_cases s : p.ready.size = 8
    · rw [if_pos s]; exact ⟨g, by simp, rfl⟩
    · rw [if_neg s]; exact ⟨g, by simp, rfl⟩

/-- `take` gives the last group kept under this id, and `none` exactly when there is none: a group with the id asked for, that
comes from the list, with no other group of that id after it. -/
theorem t4_take (p : Pages) (id' : Int) :
    (p.take (α := α) id' = none ↔ ∀ x ∈ p.ready, x.id' ≠ id')
    ∧ ∀ g, p.take (α := α) id' = some g ↔ ∃ (k : Nat) (h : k < p.ready.size), p.ready[k] = g ∧ g.id' = id'
      ∧ ∀ (j : Nat) (hj : j < p.ready.size), k < j → p.ready[j].id' ≠ id' := by
  have r : (Except.ok p.ready : Except Unit (Array Group)).toOption.getD default = p.ready := rfl
  have key : (p.take (α := α) id' = none ∧ ∀ x ∈ p.ready, x.id' ≠ id')
      ∨ ∃ (k : Nat) (h : k < p.ready.size), p.take (α := α) id' = some p.ready[k] ∧ p.ready[k].id' = id'
        ∧ ∀ (j : Nat) (hj : j < p.ready.size), k < j → p.ready[j].id' ≠ id' := by
    unfold Pages.take
    simp only [r]
    cases f : p.ready.reverse.findIdx? fun (g : Group) => decide (g.id' = id') with
    | none =>
      left
      refine ⟨rfl, fun x hx h => ?_⟩
      rw [Array.findIdx?_eq_none_iff] at f
      have := f x (by simpa using hx)
      simp [h] at this
    | some k =>
      right
      rw [Array.findIdx?_eq_some_iff_getElem] at f
      obtain ⟨hk, h1, h2⟩ := f
      rw [Array.size_reverse] at hk
      refine ⟨p.ready.size - 1 - k, by omega, ?_, ?_, ?_⟩
      · have e : (Int.ofNat p.ready.size - 1 - (k : Int)).toNat = p.ready.size - 1 - k := by
          simp only [Int.ofNat_eq_natCast]; omega
        have b : p.ready.size - 1 - k < p.ready.size := by omega
        show some (Rs.idx p.ready (Int.ofNat p.ready.size - 1 - (k : Int))) = _
        unfold Rs.idx
        rw [e]; simp [Array.getD, b]
      · simpa [Array.getElem_reverse] using h1
      · intro j hj hl
        have := h2 (p.ready.size - 1 - j) (by omega)
        simp only [Array.getElem_reverse, decide_eq_true_eq] at this
        have ej : p.ready.size - 1 - (p.ready.size - 1 - j) = j := by omega
        simpa only [ej] using this
  rcases key with ⟨h1, h2⟩ | ⟨k, hk, h1, h2, h3⟩
  · refine ⟨⟨fun _ => h2, fun _ => h1⟩, fun g => ?_⟩
    rw [h1]
    constructor
    · intro h; cases h
    · rintro ⟨k, hk, rfl, h, -⟩; exact absurd h (h2 _ (Array.getElem_mem hk))
  · refine ⟨?_, fun g => ?_⟩
    · rw [h1]
      constructor
      · intro h; cases h
      · intro h; exact absurd h2 (h _ (Array.getElem_mem hk))
    · rw [h1]
      constructor
      · intro h; cases h; exact ⟨k, hk, rfl, h2, h3⟩
      · rintro ⟨j, hj, rfl, q1, q2⟩
        rcases lt_trichotomy j k with c | rfl | c
        · exact absurd h2 (q2 k hk c)
        · rfl
        · exact absurd q1 (h3 j hj c)

end ProjModel.T4PageCells
