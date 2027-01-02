import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.alternatives_index.s01

/-! # `iso19111::alternatives_index`: the grid never hides a candidate -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives_index

open LotC

/-- A scale is never negative, whatever the bounds: the order of the cells is the order of the coordinates. -/
theorem scale_nonneg (lo hi count : ℝ) (h : 0 ≤ count) : 0 ≤ scale lo hi count := by
  unfold scale
  simp only [num_gt, num_isFinite, and_true, num_div, num_sub, zero_lit]
  split_ifs with c
  · exact div_nonneg h (by linarith)
  · exact le_refl _

theorem cell_eq (value origin scale : ℝ) (m : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ 64) :
    cell value origin scale (m : ℝ) = max 0 (min ⌊(value - origin) * scale⌋ (m - 1)) := by
  have e : Rs.clampF (Num.floor ((value - origin) * scale)) (0.0 : ℝ) ((m : ℝ) - (1.0 : ℝ)) =
      ((max 0 (min ⌊(value - origin) * scale⌋ (m - 1)) : ℤ) : ℝ) := by
    have f : Num.floor ((value - origin) * scale) = ((⌊(value - origin) * scale⌋ : ℤ) : ℝ) := rfl
    rw [f]
    generalize ⌊(value - origin) * scale⌋ = k
    unfold Rs.clampF
    simp only [num_lt, num_gt, zero_lit, one_lit]
    have c1 : (k : ℝ) < 0 ↔ k < 0 := by exact_mod_cast Iff.rfl
    have c2 : (m : ℝ) - 1 < (k : ℝ) ↔ m - 1 < k := by
      rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring]; exact Int.cast_lt
    split_ifs with h h'
    · rw [show max 0 (min k (m - 1)) = 0 by have := c1.mp h; omega]; simp
    · rw [show max 0 (min k (m - 1)) = m - 1 by have := c2.mp h'; have := mt c1.mpr h; omega]; push_cast; ring
    · rw [show max 0 (min k (m - 1)) = k by have := mt c2.mpr h'; have := mt c1.mpr h; omega]
  unfold cell
  simp only [num_sub, num_mul]
  rw [e, satInt_int _ _ _ (by omega) (by omega)]

/-- Every coordinate has a cell of the grid, however far it is. -/
theorem cell_range (value origin scale : ℝ) (m : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ 64) :
    0 ≤ cell value origin scale (m : ℝ) ∧ cell value origin scale (m : ℝ) < m := by
  rw [cell_eq _ _ _ _ h1 h2]; omega

/-- A point of a box is in a cell between those of the two ends of the box: the grid never hides a box that holds the point. -/
theorem cell_between (lo value hi origin scale : ℝ) (m : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ 64) (hs : 0 ≤ scale) (a : lo ≤ value) (b : value ≤ hi) :
    cell lo origin scale (m : ℝ) ≤ cell value origin scale (m : ℝ) ∧ cell value origin scale (m : ℝ) ≤ cell hi origin scale (m : ℝ) := by
  simp only [cell_eq _ _ _ _ h1 h2]
  have k1 : ⌊(lo - origin) * scale⌋ ≤ ⌊(value - origin) * scale⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hs)
  have k2 : ⌊(value - origin) * scale⌋ ≤ ⌊(hi - origin) * scale⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hs)
  omega

/-- What `candidates` reads: nothing, or the entries of one of the `48 × 24` cells, that of the point. `build` makes `48 × 24 + 1` offsets, so the
two reads are in the array. -/
theorem candidates_slot (self : BoxIndex ℝ) (x y : ℝ) (r : Array ℤ) (h : self.candidates x y = some r) :
    ∃ row column : ℤ, 0 ≤ row ∧ row < 24 ∧ 0 ≤ column ∧ column < 48 ∧ column = cell x self.min_x self.x_scale 48 ∧
      row = cell y self.min_y self.y_scale 24 ∧ row * 48 + column + 1 < 48 * 24 + 1 ∧
      r = Rs.slice self.entries (Rs.idx self.offsets (row * 48 + column)) (Rs.idx self.offsets (row * 48 + column + 1)) := by
  have ec : COLUMNS_F (α := ℝ) = 48 := by simp only [COLUMNS_F]; norm_num
  have er : ROWS_F (α := ℝ) = 24 := by simp only [ROWS_F]; norm_num
  have c := cell_range x self.min_x self.x_scale 48 (by norm_num) (by norm_num)
  have d := cell_range y self.min_y self.y_scale 24 (by norm_num) (by norm_num)
  push_cast at c d
  unfold BoxIndex.candidates at h
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, id_run, id_pure, ec, er, COLUMNS] at h
  split_ifs at h
  cases h
  exact ⟨_, _, d.1, d.2, c.1, c.2, rfl, rfl, by omega, rfl⟩


/-! ## The lists of the cells

`build` is a counting sort: how many entries each cell has, then where each cell starts, then the entries. An event is a cell and the
box that asks for it, in the order of the loops. -/

/-- How many events are in a cell before `n`: where the entries of the cell `n` start. -/
def start (S : List ℤ) (n : ℤ) : ℕ := S.countP (fun t => decide (t < n))

theorem start_succ (S : List ℤ) (n : ℤ) : start S (n + 1) = start S n + S.count n := by
  unfold start
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.countP_cons, List.count_cons, ih, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> omega

theorem start_mono (S : List ℤ) (a b : ℤ) (h : a ≤ b) : start S a ≤ start S b := by
  unfold start
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem start_all (S : List ℤ) (n : ℤ) (h : ∀ t ∈ S, t < n) : start S n = S.length := by
  unfold start
  rw [List.countP_eq_length]
  intro t ht
  simpa using h t ht

theorem start_zero (S : List ℤ) (h : ∀ t ∈ S, 0 ≤ t) : start S 0 = 0 := by
  unfold start
  rw [List.countP_eq_zero]
  intro t ht
  have := h t ht
  simp only [decide_eq_true_eq]; omega

/-- One event counted, one place further on. -/
def count1 (o : Array ℤ) (t : ℤ) : Array ℤ := Rs.setIdx o (t + 1) (Rs.idx o (t + 1) + 1)

theorem count1_foldl (S : List ℤ) (n : ℤ) (o : Array ℤ) (so : (o.size : ℤ) = n + 1) (h : ∀ t ∈ S, 0 ≤ t ∧ t < n) :
    ((S.foldl count1 o).size : ℤ) = n + 1 ∧ ∀ j, 0 ≤ j → Rs.idx (S.foldl count1 o) j = Rs.idx o j + S.count (j - 1) := by
  induction S generalizing o with
  | nil => exact ⟨so, fun j _ => by simp⟩
  | cons a S ih =>
    have ha := h a (by simp)
    obtain ⟨h1, h2⟩ := ih (count1 o a) (by unfold count1; simpa using so) (fun t ht => h t (by simp [ht]))
    refine ⟨h1, fun j j0 => ?_⟩
    rw [List.foldl_cons, h2 j j0]
    unfold count1
    rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega), List.count_cons]
    by_cases c : a + 1 = j
    · subst c; simp; omega
    · rw [if_neg c, if_neg (by simp; omega)]; simp

/-- One event put in the next free place of its cell. -/
def put (s : Array ℤ × Array ℤ) (e : ℤ × ℤ) : Array ℤ × Array ℤ := (Rs.setIdx s.1 (Rs.idx s.2 e.1) e.2, Rs.setIdx s.2 e.1 (Rs.idx s.2 e.1 + 1))

/-- The boxes that ask for the cell `t`, in the order of the events. -/
def asked (E : List (ℤ × ℤ)) (t : ℤ) : List ℤ := (E.filter (fun e => decide (e.1 = t))).map Prod.snd

theorem asked_append (P : List (ℤ × ℤ)) (e : ℤ × ℤ) (t : ℤ) : asked (P ++ [e]) t = asked P t ++ (if e.1 = t then [e.2] else []) := by
  unfold asked
  rw [List.filter_append, List.map_append]
  by_cases c : e.1 = t <;> simp [c]

theorem asked_length (P : List (ℤ × ℤ)) (t : ℤ) : (asked P t).length = (P.map Prod.fst).count t := by
  unfold asked
  rw [List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem put_foldl (E : List (ℤ × ℤ)) (n : ℤ) (en fi : Array ℤ) (hE : ∀ e ∈ E, 0 ≤ e.1 ∧ e.1 < n) (sf : n ≤ fi.size) (se : en.size = E.length)
    (hf : ∀ t, 0 ≤ t → t < n → Rs.idx fi t = start (E.map Prod.fst) t) :
    ((E.foldl put (en, fi)).1.size = E.length) ∧ ∀ t, 0 ≤ t → t < n → ∀ j : ℕ, (hj : j < (asked E t).length) →
      Rs.idx (E.foldl put (en, fi)).1 (start (E.map Prod.fst) t + j) = (asked E t)[j] := by
  have key : ∀ P Q, E = P ++ Q → (P.foldl put (en, fi)).1.size = E.length ∧ (P.foldl put (en, fi)).2.size = fi.size ∧
      (∀ t, 0 ≤ t → t < n → Rs.idx (P.foldl put (en, fi)).2 t = start (E.map Prod.fst) t + (asked P t).length) ∧
      ∀ t, 0 ≤ t → t < n → ∀ j : ℕ, (hj : j < (asked P t).length) → Rs.idx (P.foldl put (en, fi)).1 (start (E.map Prod.fst) t + j) = (asked P t)[j] := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro Q _; exact ⟨se, rfl, fun t a b => by simp [hf t a b, asked], fun t _ _ j hj => by simp [asked] at hj⟩
    | append_singleton P e ih =>
      intro Q hQ
      obtain ⟨h1, h2, h3, h4⟩ := ih ([e] ++ Q) (by rw [hQ]; simp)
      obtain ⟨e0, e1⟩ := hE e (by rw [hQ]; simp)
      have len (t : ℤ) : (asked P t).length + (if e.1 = t then 1 else 0) ≤ (E.map Prod.fst).count t := by
        rw [hQ, List.map_append, List.count_append, ← asked_length, asked_append, List.length_append]
        split_ifs <;> simp
      have tot : (E.map Prod.fst).length = E.length := by simp
      have top (t : ℤ) (h : t < n) : start (E.map Prod.fst) (t + 1) ≤ E.length := by
        rw [← tot, ← start_all (E.map Prod.fst) n (fun x hx => by
          obtain ⟨y, y1, rfl⟩ := List.mem_map.mp hx; exact (hE y y1).2)]
        exact start_mono _ _ _ (by omega)
      have le := len e.1
      rw [if_pos rfl] at le
      have s1 := start_succ (E.map Prod.fst) e.1
      have t1 := top e.1 e1
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize List.foldl put (en, fi) P = s at h1 h2 h3 h4 ⊢
      unfold put
      simp only
      refine ⟨by simpa using h1, by simpa using h2, fun t a b => ?_, fun t a b j hj => ?_⟩
      · rw [idx_setIdx _ _ _ _ e0 a (by omega), asked_append, List.length_append, h3 e.1 e0 e1, h3 t a b]
        by_cases c : e.1 = t
        · rw [if_pos c, if_pos c, ← c]; simp; omega
        · rw [if_neg c, if_neg c]; simp
      · rw [h3 e.1 e0 e1, idx_setIdx _ _ _ _ (by omega) (by omega) (by omega)]
        simp only [asked_append] at hj ⊢
        by_cases c : e.1 = t
        · subst c
          simp only [if_true, List.length_append, List.length_singleton] at hj
          by_cases d : j = (asked P e.1).length
          · subst d; simp
          · rw [if_neg (by omega), h4 e.1 a b j (by omega), List.getElem_append_left]
        · simp only [c, if_false, List.append_nil] at hj ⊢
          have lt := len t
          rw [if_neg c] at lt
          have s2 := start_succ (E.map Prod.fst) t
          rw [if_neg, h4 t a b j hj]
          rcases lt_or_gt_of_ne c with d | d
          · have := start_mono (E.map Prod.fst) (e.1 + 1) t (by omega); omega
          · have := start_mono (E.map Prod.fst) (t + 1) e.1 (by omega); omega
  obtain ⟨h1, -, -, h4⟩ := key E [] (by simp)
  exact ⟨h1, h4⟩

theorem prefix_sums (S : List ℤ) (n : ℤ) (n0 : 0 ≤ n) (o : Array ℤ) (so : (o.size : ℤ) = n + 1) (h : ∀ t ∈ S, 0 ≤ t)
    (ho : ∀ j : ℤ, 0 ≤ j → Rs.idx o j = S.count (j - 1)) :
    let r := (Rs.rangeI 1 (Int.ofNat o.size)).toList.foldl (fun o t => Rs.setIdx o t (Rs.idx o t + Rs.idx o (t - 1))) o
    (r.size : ℤ) = n + 1 ∧ ∀ j : ℤ, 0 ≤ j → j ≤ n → Rs.idx r j = start S j := by
  have key : ∀ k : ℕ, (k : ℤ) ≤ n → let r := (Rs.rangeI 1 (1 + k)).toList.foldl (fun o t => Rs.setIdx o t (Rs.idx o t + Rs.idx o (t - 1))) o
      (r.size : ℤ) = n + 1 ∧ (∀ j : ℤ, 0 ≤ j → j ≤ k → Rs.idx r j = start S j) ∧ ∀ j : ℤ, (k : ℤ) < j → Rs.idx r j = S.count (j - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : (Rs.rangeI 1 (1 + ((0 : ℕ) : ℤ))).toList = [] := by rw [rangeI_nil _ _ (by simp)]
      rw [e]
      refine ⟨so, fun j a b => ?_, fun j a => ho j (by simp at a; omega)⟩
      obtain rfl : j = 0 := by simp at b; omega
      rw [List.foldl_nil, ho _ (le_refl _), start_zero S h]
      have c0 : S.count ((0 : ℤ) - 1) = 0 := by
        rw [List.count_eq_zero]
        intro c
        have := h _ c
        omega
      simp only [Nat.cast_zero] at *
      rw [c0]; rfl
    | succ k ih =>
      intro hk
      push_cast at hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e : (Rs.rangeI 1 (1 + ((k + 1 : ℕ) : ℤ))).toList = (Rs.rangeI 1 (1 + (k : ℤ))).toList ++ [1 + (k : ℤ)] := by
        apply List.ext_getElem
        · simp
        · intro i a b
          simp only [Array.getElem_toList, rangeI_get, List.getElem_append]
          split_ifs with c
          · simp
          · simp at a c ⊢; omega
      rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize List.foldl _ o (Rs.rangeI 1 (1 + (k : ℤ))).toList = r at h1 h2 h3 ⊢
      refine ⟨by simpa using h1, fun j a b => ?_, fun j a => ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) a (by omega)]
        by_cases c : 1 + (k : ℤ) = j
        · rw [if_pos c, h3 _ (by omega), h2 _ (by omega) (by omega), ← c, add_sub_cancel_left, add_comm 1 (k : ℤ), start_succ]
          push_cast; ring
        · rw [if_neg c, h2 j a (by push_cast at b; omega)]
      · push_cast at a
        rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega), h3 j (by omega)]
  obtain ⟨h1, h2, -⟩ := key n.toNat (by omega)
  rw [show (1 : ℤ) + (n.toNat : ℤ) = Int.ofNat o.size by simp; omega] at h1 h2
  exact ⟨h1, fun j a b => h2 j a (by omega)⟩

/-- The entries of one cell are the boxes that asked for it. -/
theorem counting_sort (E : List (ℤ × ℤ)) (n : ℤ) (n0 : 0 ≤ n) (hE : ∀ e ∈ E, 0 ≤ e.1 ∧ e.1 < n) (o en : Array ℤ) (so : (o.size : ℤ) = n + 1)
    (ho : ∀ j : ℤ, 0 ≤ j → j ≤ n → Rs.idx o j = start (E.map Prod.fst) j) (se : en.size = E.length) (t : ℤ) (t0 : 0 ≤ t) (t1 : t < n) :
    (Rs.slice (E.foldl put (en, o)).1 (Rs.idx o t) (Rs.idx o (t + 1))).toList = asked E t := by
  obtain ⟨h1, h2⟩ := put_foldl E n en o hE (by omega) se (fun t a b => ho t a (by omega))
  have s := start_succ (E.map Prod.fst) t
  rw [← asked_length] at s
  have all : start (E.map Prod.fst) (t + 1) ≤ E.length := by
    have : (E.map Prod.fst).length = E.length := by simp
    rw [← this, ← start_all (E.map Prod.fst) n (fun x hx => by obtain ⟨y, y1, rfl⟩ := List.mem_map.mp hx; exact (hE y y1).2)]
    exact start_mono _ _ _ (by omega)
  rw [ho t t0 (by omega), ho (t + 1) (by omega) (by omega)]
  unfold Rs.slice
  apply List.ext_getElem
  · simp; omega
  · intro i a b
    have := h2 t t0 t1 i b
    rw [idx_eq _ _ (by omega)] at this
    rw [← this]
    simp only [Array.getElem_toList, Array.getElem_extract, Int.toNat_natCast]
    congr 1

/-- The cells of a block of rows and columns, row by row, 48 columns a row. -/
def block (cols rows : Array ℤ) : List ℤ := rows.toList.flatMap fun r => cols.toList.map fun c => r * 48 + c

theorem mem_rangeI (lo hi t : ℤ) : t ∈ (Rs.rangeI lo hi).toList ↔ lo ≤ t ∧ t < hi := by
  simp only [Rs.rangeI, Array.toList_map, Array.toList_range, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, a, rfl⟩; omega
  · intro h; exact ⟨(t - lo).toNat, by omega, by omega⟩

theorem rangeI_pairwise (lo hi : ℤ) : (Rs.rangeI lo hi).toList.Pairwise (· < ·) := by
  simp only [Rs.rangeI, Array.toList_map, Array.toList_range, List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro a b h; omega)

theorem mem_block (a b c d t : ℤ) : t ∈ block (Rs.rangeI a b) (Rs.rangeI c d) ↔ ∃ r k, c ≤ r ∧ r < d ∧ a ≤ k ∧ k < b ∧ r * 48 + k = t := by
  simp only [block, List.mem_flatMap, List.mem_map, mem_rangeI]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, k, ⟨h3, h4⟩, h5⟩; exact ⟨r, k, h1, h2, h3, h4, h5⟩
  · rintro ⟨r, k, h1, h2, h3, h4, h5⟩; exact ⟨r, ⟨h1, h2⟩, k, ⟨h3, h4⟩, h5⟩

theorem block_pairwise (a b c d : ℤ) (h0 : 0 ≤ a) (h1 : b ≤ 48) : (block (Rs.rangeI a b) (Rs.rangeI c d)).Pairwise (· < ·) := by
  unfold block
  rw [List.pairwise_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (rangeI_pairwise a b).imp (by intro x y h; omega)
  · refine (rangeI_pairwise c d).imp ?_
    intro r r' h x hx y hy
    obtain ⟨k, k1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k', k2, rfl⟩ := List.mem_map.mp hy
    rw [mem_rangeI] at k1 k2
    omega

/-- The events of boxes whose blocks are `f k`, box after box: a cell gets each box once, in the order of the boxes. -/
theorem asked_pairwise (n : ℕ) (f : ℕ → List ℤ) (hf : ∀ k, (f k).Pairwise (· < ·)) (t : ℤ) :
    (asked ((List.range n).flatMap fun k => (f k).map fun s => (s, (k : ℤ))) t).Pairwise (· < ·) := by
  unfold asked
  rw [List.pairwise_map, List.pairwise_filter, List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (hf k).imp ?_
    intro x y h a b
    simp only [decide_eq_true_eq] at a b
    omega
  · refine List.pairwise_lt_range.imp ?_
    intro k k' h x hx y hy _ _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp only; omega

theorem mem_asked (n : ℕ) (f : ℕ → List ℤ) (t k : ℤ) :
    k ∈ asked ((List.range n).flatMap fun k => (f k).map fun s => (s, (k : ℤ))) t ↔ ∃ i : ℕ, i < n ∧ t ∈ f i ∧ (i : ℤ) = k := by
  unfold asked
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨i, h1, s, h2, rfl⟩, h3⟩, h4⟩; exact ⟨i, h1, h3 ▸ h2, h4⟩
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨(t, i), ⟨⟨i, h1, t, h2, rfl⟩, rfl⟩, h3⟩

/-- The cells of one box. -/
noncomputable def cells (mx my sx sy : ℝ) (b : Gen.iso19111.alternatives.Bounds ℝ) : List ℤ :=
  if is_empty b = true then [] else block (Rs.rangeI (cell b.min_x mx sx 48) (cell b.max_x mx sx 48 + 1)) (Rs.rangeI (cell b.min_y my sy 24) (cell b.max_y my sy 24 + 1))

theorem count_loop (boxes : Array (Gen.iso19111.alternatives.Bounds ℝ × Gen.iso19111.alternatives.DegreeOrder)) (mx my sx sy : ℝ) (o : Array ℤ) :
    Id.run (forIn (boxes.filter fun x => !is_empty x.1) o fun x s => (pure (ForInStep.yield (Id.run
      (forIn (Rs.rangeI (cell x.1.min_y my sy 24) (cell x.1.max_y my sy 24 + 1)) s fun row s => (pure (ForInStep.yield (Id.run
        (forIn (Rs.rangeI (cell x.1.min_x mx sx 48) (cell x.1.max_x mx sx 48 + 1)) s fun column s =>
          (pure (ForInStep.yield (Rs.setIdx s (row * 48 + column + 1) (Rs.idx s (row * 48 + column + 1) + 1))) : Id _)))) : Id _)))) : Id _)) =
    (boxes.toList.flatMap fun b => cells mx my sx sy b.1).foldl count1 o := by
  simp only [Array.forIn_pure_yield_eq_foldl]
  simp only [id_run, id_pure, ← Array.foldl_toList, Array.toList_filter]
  generalize boxes.toList = l
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.foldl_append, ← ih, List.filter_cons]
    unfold cells
    by_cases c : is_empty b.1 = true
    · simp [c]
    · simp only [c, Bool.not_false, if_true, if_false, List.foldl_cons, block, List.foldl_flatMap, List.foldl_map, count1, Bool.false_eq_true]

/-- `put` with its two arrays in the order of the loop. -/
def putS (s : Array ℤ × Array ℤ) (e : ℤ × ℤ) : Array ℤ × Array ℤ := (Rs.setIdx s.1 e.1 (Rs.idx s.1 e.1 + 1), Rs.setIdx s.2 (Rs.idx s.1 e.1) e.2)

theorem putS_foldl (E : List (ℤ × ℤ)) (fi en : Array ℤ) : E.foldl putS (fi, en) = (E.foldl put (en, fi)).swap := by
  induction E generalizing fi en with
  | nil => rfl
  | cons e E ih => rw [List.foldl_cons, List.foldl_cons]; exact ih _ _

theorem put_loop (l : Array (ℤ × Gen.iso19111.alternatives.Bounds ℝ × Gen.iso19111.alternatives.DegreeOrder)) (mx my sx sy : ℝ) (o : Array ℤ × Array ℤ) :
    Id.run (forIn l o fun x s => if is_empty x.2.1 = true then (pure (ForInStep.yield (s.1, s.2)) : Id _) else
      (pure (ForInStep.yield (
        (Id.run (forIn (Rs.rangeI (cell x.2.1.min_y my sy 24) (cell x.2.1.max_y my sy 24 + 1)) (s.1, s.2) fun row s => (pure (ForInStep.yield (
          (Id.run (forIn (Rs.rangeI (cell x.2.1.min_x mx sx 48) (cell x.2.1.max_x mx sx 48 + 1)) (s.1, s.2) fun column s => (pure (ForInStep.yield
            (Rs.setIdx s.1 (row * 48 + column) (Rs.idx s.1 (row * 48 + column) + 1), Rs.setIdx s.2 (Rs.idx s.1 (row * 48 + column)) x.1)) : Id _))).1,
          (Id.run (forIn (Rs.rangeI (cell x.2.1.min_x mx sx 48) (cell x.2.1.max_x mx sx 48 + 1)) (s.1, s.2) fun column s => (pure (ForInStep.yield
            (Rs.setIdx s.1 (row * 48 + column) (Rs.idx s.1 (row * 48 + column) + 1), Rs.setIdx s.2 (Rs.idx s.1 (row * 48 + column)) x.1)) : Id _))).2)) : Id _))).1,
        (Id.run (forIn (Rs.rangeI (cell x.2.1.min_y my sy 24) (cell x.2.1.max_y my sy 24 + 1)) (s.1, s.2) fun row s => (pure (ForInStep.yield (
          (Id.run (forIn (Rs.rangeI (cell x.2.1.min_x mx sx 48) (cell x.2.1.max_x mx sx 48 + 1)) (s.1, s.2) fun column s => (pure (ForInStep.yield
            (Rs.setIdx s.1 (row * 48 + column) (Rs.idx s.1 (row * 48 + column) + 1), Rs.setIdx s.2 (Rs.idx s.1 (row * 48 + column)) x.1)) : Id _))).1,
          (Id.run (forIn (Rs.rangeI (cell x.2.1.min_x mx sx 48) (cell x.2.1.max_x mx sx 48 + 1)) (s.1, s.2) fun column s => (pure (ForInStep.yield
            (Rs.setIdx s.1 (row * 48 + column) (Rs.idx s.1 (row * 48 + column) + 1), Rs.setIdx s.2 (Rs.idx s.1 (row * 48 + column)) x.1)) : Id _))).2)) : Id _))).2)) : Id _)) =
    (l.toList.flatMap fun b => (cells mx my sx sy b.2.1).map fun s => (s, b.1)).foldl putS o := by
  have push {β : Type} (c : Prop) [Decidable c] (a b : β) : (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by split_ifs <;> rfl
  simp only [push, Array.forIn_pure_yield_eq_foldl]
  simp only [id_run, id_pure, ← Array.foldl_toList]
  generalize l.toList = l
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.foldl_append, ← ih, List.foldl_cons]
    unfold cells
    by_cases c : is_empty b.2.1 = true
    · simp [c]
    · simp only [c, if_false, block, List.foldl_flatMap, List.foldl_map, putS, Bool.false_eq_true]

theorem build_eq (boxes : Array (Gen.iso19111.alternatives.Bounds ℝ × Gen.iso19111.alternatives.DegreeOrder)) : ∃ mx my sx sy : ℝ, 0 ≤ sx ∧ 0 ≤ sy ∧
    ∃ o : Array ℤ, o = (boxes.toList.flatMap fun b => cells mx my sx sy b.1).foldl count1 (Array.replicate 1153 0) ∧
    ∃ p : Array ℤ, p = (Rs.rangeI 1 (Int.ofNat o.size)).toList.foldl (fun o t => Rs.setIdx o t (Rs.idx o t + Rs.idx o (t - 1))) o ∧
    BoxIndex.build boxes = ⟨mx, my, sx, sy, p,
      (((boxes.mapIdx fun k x => ((k : ℤ), x)).toList.flatMap fun b => (cells mx my sx sy b.2.1).map fun s => (s, b.1)).foldl putS
        (p, Array.replicate (Rs.idx p (Int.ofNat p.size - 1)).toNat 0)).2, boxes.any (fun x => x.2.lon_lat), boxes.any (fun x => x.2.lat_lon)⟩ := by
  have ec : COLUMNS_F (α := ℝ) = 48 := by simp only [COLUMNS_F]; norm_num
  have er : ROWS_F (α := ℝ) = 24 := by simp only [ROWS_F]; norm_num
  have ec' : COLUMNS (α := ℝ) = 48 := rfl
  have e3 : Int.toNat ((48 : ℤ) * ROWS (α := ℝ) + 1) = 1153 := rfl
  have pre (r : Array ℤ) (o : Array ℤ) : Id.run (forIn r o fun slot s => (pure (ForInStep.yield (Rs.setIdx s slot (Rs.idx s slot + Rs.idx s (slot - 1)))) : Id _)) =
      r.toList.foldl (fun o t => Rs.setIdx o t (Rs.idx o t + Rs.idx o (t - 1))) o := by
    simp only [Array.forIn_pure_yield_eq_foldl]
    simp only [id_run, id_pure, ← Array.foldl_toList]
  unfold BoxIndex.build
  simp only [id_bind, ec, er, ec', count_loop, pre, put_loop, e3]
  split_ifs <;> exact ⟨_, _, _, _, scale_nonneg _ _ _ (by norm_num), scale_nonneg _ _ _ (by norm_num), _, rfl, _, rfl, rfl⟩

/-- What `candidates` gives for the grid that `build` makes: boxes of the list, each one once, in the order of the list, and every box that holds
the point among them. The caller then tests the same boxes, in the same order, as a scan of the whole list. -/
theorem candidates_complete (boxes : Array (Gen.iso19111.alternatives.Bounds ℝ × Gen.iso19111.alternatives.DegreeOrder)) (x y : ℝ) (r : Array ℤ)
    (h : (BoxIndex.build boxes).candidates x y = some r) :
    (∀ (k : ℕ) (hk : k < boxes.size), boxes[k].1.min_x ≤ x → x ≤ boxes[k].1.max_x → boxes[k].1.min_y ≤ y → y ≤ boxes[k].1.max_y → (k : ℤ) ∈ r.toList) ∧
      r.toList.Pairwise (· < ·) ∧ ∀ i ∈ r.toList, 0 ≤ i ∧ i < boxes.size := by
  obtain ⟨mx, my, sx, sy, x0, y0, o, eo, p, ep, e⟩ := build_eq boxes
  rw [e] at h
  obtain ⟨row, col, r0, r1, c0, c1, ecol, erow, -, er⟩ := candidates_slot _ _ _ _ h
  simp only at ecol erow er
  have cr (v o s : ℝ) := cell_range v o s 48 (by norm_num) (by norm_num)
  have cs (v o s : ℝ) := cell_range v o s 24 (by norm_num) (by norm_num)
  push_cast at cr cs
  let f (k : ℕ) : List ℤ := if hk : k < boxes.size then cells mx my sx sy boxes[k].1 else []
  let E : List (ℤ × ℤ) := (List.range boxes.size).flatMap fun k => (f k).map fun s => (s, (k : ℤ))
  have fr (k : ℕ) (t : ℤ) (ht : t ∈ f k) : 0 ≤ t ∧ t < 1152 := by
    simp only [f] at ht
    split_ifs at ht with hk
    · unfold cells at ht
      split_ifs at ht
      · cases ht
      · obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := (mem_block _ _ _ _ _).mp ht
        have := cr boxes[k].1.min_x mx sx
        have := cr boxes[k].1.max_x mx sx
        have := cs boxes[k].1.min_y my sy
        have := cs boxes[k].1.max_y my sy
        omega
    · cases ht
  have fp (k : ℕ) : (f k).Pairwise (· < ·) := by
    simp only [f]
    split_ifs with hk
    · unfold cells
      split_ifs
      · exact List.Pairwise.nil
      · exact block_pairwise _ _ _ _ (cr _ _ _).1 (by have := cr boxes[k].1.max_x mx sx; omega)
    · exact List.Pairwise.nil
  have hE : ∀ e ∈ E, 0 ≤ e.1 ∧ e.1 < 1152 := by
    intro e he
    obtain ⟨k, -, h2⟩ := List.mem_flatMap.mp he
    obtain ⟨s, h3, rfl⟩ := List.mem_map.mp h2
    exact fr k s h3
  have fk (k : ℕ) (hk : k ∈ List.range boxes.size) : cells mx my sx sy (boxes.getD k default).1 = f k := by
    have := List.mem_range.mp hk
    simp [f, this]
  have e1 : ((boxes.mapIdx fun k x => ((k : ℤ), x)).toList.flatMap fun b => (cells mx my sx sy b.2.1).map fun s => (s, b.1)) = E := by
    have : (boxes.mapIdx fun k x => ((k : ℤ), x)).toList = (List.range boxes.size).map fun k : ℕ => ((k : ℤ), boxes.getD k default) := by
      apply List.ext_getElem
      · simp
      · intro i a b; simp at a; simp [a]
    rw [this, List.flatMap_map]
    exact List.flatMap_congr fun k hk => by simp only [fk k hk]
  have e2 : (boxes.toList.flatMap fun b => cells mx my sx sy b.1) = E.map Prod.fst := by
    have : boxes.toList = (List.range boxes.size).map fun k : ℕ => boxes.getD k default := by
      apply List.ext_getElem
      · simp
      · intro i a b; simp at a; simp [a]
    rw [this, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    rw [fk k hk, List.map_map]
    simp [Function.comp_def]
  rw [e1] at er
  rw [e2] at eo
  have hS : ∀ t ∈ E.map Prod.fst, 0 ≤ t ∧ t < 1152 := by
    intro t ht; obtain ⟨e, h1, rfl⟩ := List.mem_map.mp ht; exact hE e h1
  obtain ⟨o1, o2⟩ := count1_foldl (E.map Prod.fst) 1152 (Array.replicate 1153 0) (by simp) hS
  rw [← eo] at o1 o2
  have z (j : ℤ) : Rs.idx (Array.replicate 1153 (0 : ℤ)) j = 0 := by
    unfold Rs.idx; rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split_ifs <;> rfl
  obtain ⟨p1, p2⟩ := prefix_sums (E.map Prod.fst) 1152 (by norm_num) o o1 (fun t ht => (hS t ht).1) (fun j j0 => by rw [o2 j j0, z, zero_add])
  rw [← ep] at p1 p2
  have last : (Rs.idx p (Int.ofNat p.size - 1)).toNat = E.length := by
    rw [show Int.ofNat p.size - 1 = 1152 by simp; omega, p2 1152 (by norm_num) (le_refl _), start_all _ _ (fun t ht => (hS t ht).2)]
    simp
  rw [last, putS_foldl] at er
  have main := counting_sort E 1152 (by norm_num) hE p (Array.replicate E.length 0) p1 p2 (by simp) (row * 48 + col) (by omega) (by omega)
  have rl : r.toList = asked E (row * 48 + col) := by rw [er, ← main]; rfl
  rw [rl]
  refine ⟨fun k hk b1 b2 b3 b4 => ?_, asked_pairwise _ _ fp _, fun i hi => ?_⟩
  · refine (mem_asked _ _ _ _).mpr ⟨k, hk, ?_, rfl⟩
    simp only [f, dif_pos hk]
    have ne : ¬ is_empty boxes[k].1 = true := by simp [is_empty]; exact ⟨by linarith, by linarith⟩
    unfold cells
    rw [if_neg ne]
    have h1 := cell_between _ _ _ mx sx 48 (by norm_num) (by norm_num) x0 b1 b2
    have h2 := cell_between _ _ _ my sy 24 (by norm_num) (by norm_num) y0 b3 b4
    push_cast at h1 h2
    exact (mem_block _ _ _ _ _).mpr ⟨row, col, by omega, by omega, by omega, by omega, rfl⟩
  · obtain ⟨j, h1, -, rfl⟩ := (mem_asked _ _ _ _).mp hi
    omega

/-- When `candidates` answers, a box in degrees never needs its longitude to be brought back in `[-180, 180]`. -/
theorem candidates_normal (boxes : Array (Gen.iso19111.alternatives.Bounds ℝ × Gen.iso19111.alternatives.DegreeOrder)) (x y : ℝ) (r : Array ℤ)
    (h : (BoxIndex.build boxes).candidates x y = some r) (k : ℕ) (hk : k < boxes.size) :
    (boxes[k].2.lon_lat = true → Gen.iso19111.alternatives.normalize_longitude x = x) ∧
      (boxes[k].2.lat_lon = true → Gen.iso19111.alternatives.normalize_longitude y = y) := by
  obtain ⟨mx, my, sx, sy, x0, y0, o, eo, p, ep, e⟩ := build_eq boxes
  rw [e] at h
  unfold BoxIndex.candidates at h
  simp only [num_isNan, Bool.false_eq_true, or_self, if_false, id_run, id_pure, num_eq] at h
  split_ifs at h with c
  rw [not_or] at c
  constructor
  · intro q
    by_contra d
    exact c.1 ⟨Array.any_eq_true.mpr ⟨k, hk, q⟩, d⟩
  · intro q
    by_contra d
    exact c.2 ⟨Array.any_eq_true.mpr ⟨k, hk, q⟩, d⟩

end ProjModel.Gen.iso19111.alternatives_index
