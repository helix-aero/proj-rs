import ProjProofs.Projections.TiffCodec

/-! # The words of LZW and of the predictors of TIFF -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.tiff_codec

open LotC

namespace lzw

/-- The text that a code of the table stands for: one byte below 258, then the text of the prefix and one byte. -/
inductive N7Says (t : Table) : ℤ → List ℤ → Prop
  | root (c : ℤ) (h0 : 0 ≤ c) (h1 : c < 258) : N7Says t c [Rs.idx t.last c]
  | step (c : ℤ) (l : List ℤ) (h0 : 258 ≤ c) (h1 : c < t.next) (h : N7Says t (Rs.idx t.prefix' c) l) : N7Says t c (l ++ [Rs.idx t.last c])

/-- A table in order: `first` and `len` are the first byte and the length of the text of each code. -/
structure N7Ok (t : Table) : Prop where
  s1 : t.prefix'.size = 4096
  s2 : t.last.size = 4096
  s3 : t.first.size = 4096
  s4 : t.len.size = 4096
  n0 : 258 ≤ t.next
  n1 : t.next ≤ 4096
  text : ∀ c, 0 ≤ c → c < t.next → ∃ l, N7Says t c l ∧ l.head? = some (Rs.idx t.first c) ∧ (l.length : ℤ) = Rs.idx t.len c

/-- A code stands for one text. -/
theorem n7_says_unique {t : Table} {c : ℤ} {l l' : List ℤ} (h : N7Says t c l) (h' : N7Says t c l') : l = l' := by
  induction h generalizing l' with
  | root c h0 h1 =>
    cases h' with
    | root => rfl
    | step _ l g0 g1 g => omega
  | step c l h0 h1 h ih =>
    cases h' with
    | root _ g0 g1 => omega
    | step _ l'' g0 g1 g => rw [ih g]

/-- The table before the first code: it is in order, and a code below 256 stands for the byte of that value. -/
theorem n7_new : N7Ok (Table.new (α := ℝ)) ∧ (Table.new (α := ℝ)).next = 258 ∧ ∀ c, 0 ≤ c → c < 256 → N7Says (Table.new (α := ℝ)) c [c] := by
  have L : ∀ c : ℤ, 0 ≤ c → c < 4096 → Rs.idx (Table.new (α := ℝ)).last c = c % 256 ∧ Rs.idx (Table.new (α := ℝ)).first c = c % 256 ∧
      Rs.idx (Table.new (α := ℝ)).len c = 1 := by
    intro c h0 h1
    have e : Rs.idx (Table.new (α := ℝ)).last c = c % 256 := by
      rw [idx_eq _ _ (by simp [Table.new, TABLE]; omega)]
      simp only [Table.new, Array.getElem_map, rangeI_get]
      rw [show (0 : ℤ) + (c.toNat : ℤ) = c by omega, Int.tmod_eq_emod_of_nonneg h0, if_pos ⟨by omega, by omega⟩]
      rfl
    refine ⟨e, e, ?_⟩
    rw [idx_eq _ _ (by simp [Table.new, TABLE]; omega)]
    simp [Table.new]
  have r : ∀ c : ℤ, 0 ≤ c → c < 258 → N7Says (Table.new (α := ℝ)) c [c % 256] := by
    intro c h0 h1
    have := N7Says.root (t := Table.new (α := ℝ)) c h0 h1
    rwa [(L c h0 (by omega)).1] at this
  refine ⟨⟨by simp [Table.new, TABLE], by simp [Table.new, TABLE], by simp [Table.new, TABLE], by simp [Table.new, TABLE], le_refl _, by simp [Table.new, FIRST], ?_⟩, rfl, ?_⟩
  · intro c h0 h1
    have h1 : c < 258 := h1
    obtain ⟨-, l2, l3⟩ := L c h0 (by omega)
    exact ⟨_, r c h0 h1, by rw [l2]; rfl, by rw [l3]; rfl⟩
  · intro c h0 h1
    have := r c h0 (by omega)
    rwa [Int.emod_eq_of_lt h0 h1] at this

/-- `add` gives the next code the text of the prefix followed by the byte, the rule of LZW; every code of before keeps its text, and the
table stays in order. -/
theorem n7_add (t : Table) (p b : ℤ) (h : N7Ok t) (room : t.next < 4096) (p0 : 0 ≤ p) (p1 : p < t.next) :
    N7Ok (Table.add (α := ℝ) t p b) ∧ (Table.add (α := ℝ) t p b).next = t.next + 1 ∧
      (∀ c l, N7Says t c l → N7Says (Table.add (α := ℝ) t p b) c l) ∧
      ∀ l, N7Says t p l → N7Says (Table.add (α := ℝ) t p b) t.next (l ++ [b]) := by
  have n0 := h.n0
  have e1 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := ℝ) t p b).prefix' c = if t.next = c then p else Rs.idx t.prefix' c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s1]; omega)
  have e2 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := ℝ) t p b).last c = if t.next = c then b else Rs.idx t.last c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s2]; omega)
  have e3 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := ℝ) t p b).first c = if t.next = c then Rs.idx t.first p else Rs.idx t.first c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s3]; omega)
  have e4 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := ℝ) t p b).len c = if t.next = c then Rs.idx t.len p + 1 else Rs.idx t.len c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s4]; omega)
  have e5 : (Table.add (α := ℝ) t p b).next = t.next + 1 := rfl
  have keep : ∀ c l, N7Says t c l → N7Says (Table.add (α := ℝ) t p b) c l := by
    intro c l s
    induction s with
    | root c h0 h1 =>
      have := N7Says.root (t := Table.add (α := ℝ) t p b) c h0 h1
      rwa [e2 c h0, if_neg (by omega)] at this
    | step c l h0 h1 s ih =>
      have := N7Says.step (t := Table.add (α := ℝ) t p b) c l h0 (by omega) (by rw [e1 c (by omega), if_neg (by omega)]; exact ih)
      rwa [e2 c (by omega), if_neg (by omega)] at this
  have new : ∀ l, N7Says t p l → N7Says (Table.add (α := ℝ) t p b) t.next (l ++ [b]) := by
    intro l s
    have := N7Says.step (t := Table.add (α := ℝ) t p b) t.next l n0 (by omega) (by rw [e1 _ (by omega), if_pos rfl]; exact keep p l s)
    rwa [e2 _ (by omega), if_pos rfl] at this
  refine ⟨⟨by simp [Table.add, id_run, h.s1], by simp [Table.add, id_run, h.s2], by simp [Table.add, id_run, h.s3], by simp [Table.add, id_run, h.s4], by omega, by omega, ?_⟩, e5, keep, new⟩
  intro c c0 c1
  by_cases e : t.next = c
  · subst e
    obtain ⟨l, s, l1, l2⟩ := h.text p p0 p1
    refine ⟨_, new l s, ?_, ?_⟩
    · rw [e3 _ c0, if_pos rfl]
      cases l with
      | nil => cases l1
      | cons a l => exact l1
    · rw [e4 _ c0, if_pos rfl, ← l2]; simp
  · obtain ⟨l, s, l1, l2⟩ := h.text c c0 (by omega)
    exact ⟨l, keep c l s, by rw [e3 _ c0, if_neg e]; exact l1, by rw [e4 _ c0, if_neg e]; exact l2⟩

/-- The bit `k` of a stream, the highest bit of each byte first. -/
def n7_bitAt (bytes : Array ℤ) (k : ℤ) : ℤ := Rs.idx bytes (k / 8) / 2 ^ (7 - k % 8).toNat % 2

/-- The number that `n` bits write from the bit `k`, the first one the heaviest. -/
def n7_number (bytes : Array ℤ) (k : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * n7_number bytes k n + n7_bitAt bytes (k + n)

theorem n7_number_range (bytes : Array ℤ) (k : ℤ) (n : ℕ) : 0 ≤ n7_number bytes k n ∧ n7_number bytes k n < 2 ^ n := by
  induction n with
  | zero => exact ⟨le_refl _, by norm_num [n7_number]⟩
  | succ n ih =>
    have b0 : 0 ≤ n7_bitAt bytes (k + n) := Int.emod_nonneg _ (by norm_num)
    have b1 : n7_bitAt bytes (k + n) < 2 := Int.emod_lt_of_pos _ (by norm_num)
    rw [pow_succ]
    simp only [n7_number]
    omega

/-- `read` takes a code of `width` bits, the highest bit of each byte first, and moves by `width` bits; it gives nothing, and does not
move, exactly when fewer bits are left. -/
theorem n7_read (s : Codes) (w : ℕ) (b0 : 0 ≤ s.bit) (hw : w < 2 ^ 64) (bytes : ∀ i, 0 ≤ Rs.idx s.bytes i) :
    Codes.read (α := ℝ) s w = if s.bit + w ≤ 8 * s.bytes.size then (some (n7_number s.bytes s.bit w), { s with bit := s.bit + w }) else (none, s) := by
  have e0 : (0 : ℤ) ≤ w ∧ (w : ℤ) ≤ 2 ^ 64 - 1 := by omega
  unfold Codes.read
  simp only [e0, and_self, if_true, Except.toOption, id_bind, id_pure, id_run, Int.ofNat_eq_natCast]
  by_cases c : s.bit + w ≤ 8 * s.bytes.size
  swap
  · rw [if_pos (by omega), if_neg c]
  rw [if_neg (by omega), if_pos c]
  generalize hr : (forIn (m := Id) (Rs.rangeI 0 (w : ℤ)) (s, (0 : ℤ)) _) = r
  suffices r = ({ s with bit := s.bit + w }, n7_number s.bytes s.bit w) by rw [this]
  rw [← hr]
  refine range_inv 0 w e0.1 ((s, 0) : Codes × ℤ) _ (fun i q => q = ({ s with bit := s.bit + i }, n7_number s.bytes s.bit i.toNat))
    (fun q => q = ({ s with bit := s.bit + w }, n7_number s.bytes s.bit w)) (by simp [n7_number]) (by intro q h; simpa using h) ?_
  rintro i - i0 i1 rfl
  right
  refine ⟨_, rfl, ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
  have n0 := n7_number_range s.bytes s.bit n
  have one : ∀ x : ℤ, 0 ≤ x → Rs.bitAnd x 1 = x % 2 := by
    intro x hx
    have := predictor.bitAnd_pow x 1 hx
    norm_num at this; exact this
  have bit : Rs.bitAnd (Rs.shr (Rs.idx s.bytes (Int.tdiv (s.bit + n) 8)) (7 - Int.tmod (s.bit + n) 8)) 1 = n7_bitAt s.bytes (s.bit + n) := by
    have nn : 0 ≤ Rs.shr (Rs.idx s.bytes (Int.tdiv (s.bit + n) 8)) (7 - Int.tmod (s.bit + n) 8) := Int.ediv_nonneg (bytes _) (by positivity)
    rw [one _ nn, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
    rfl
  have b0 : 0 ≤ n7_bitAt s.bytes (s.bit + n) := Int.emod_nonneg _ (by norm_num)
  have b1 : n7_bitAt s.bytes (s.bit + n) < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have orr : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → b < 2 → Rs.bitOr (Rs.shl a 1) b = 2 * a + b := by
    intro a b ha hb hb'
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    unfold Rs.bitOr Rs.shl
    have e : ((n : ℤ) * 2 ^ (1 : ℤ).toNat).toNat = 2 ^ 1 * n := by
      rw [show ((n : ℤ) * 2 ^ (1 : ℤ).toNat) = ((2 ^ 1 * n : ℕ) : ℤ) by push_cast; ring_nf]; rfl
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := m) (by omega) n
    rw [e, Int.toNat_natCast, ← this, Int.ofNat_eq_natCast]
    push_cast; ring
  simp only [Int.toNat_natCast]
  rw [bit, orr _ _ n0.1 b0 b1, show ((n : ℤ) + 1).toNat = n + 1 by omega]
  simp only [n7_number, add_assoc]

end lzw

namespace predictor

/-- The number that bytes write, the lightest first. -/
def n7_value (l : List ℤ) : ℤ := l.foldr (fun b r => b + 256 * r) 0

theorem n7_value_nonneg (l : List ℤ) (h : ∀ b ∈ l, 0 ≤ b ∧ b < 256) : 0 ≤ n7_value l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    have := ih fun b hb => h b (by simp [hb])
    have := h a (by simp)
    simp only [n7_value, List.foldr_cons] at *
    omega

theorem n7_value_digit (l : List ℤ) (h : ∀ b ∈ l, 0 ≤ b ∧ b < 256) (i : ℕ) (hi : i < l.length) : n7_value l / 2 ^ (8 * i) % 256 = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (by simp)
    have n := n7_value_nonneg l fun b hb => h b (by simp [hb])
    have e : n7_value (a :: l) = a + 256 * n7_value l := rfl
    cases i with
    | zero => rw [e]; simp; omega
    | succ i =>
      have := ih (fun b hb => h b (by simp [hb])) i (by simpa using hi)
      rw [List.getElem_cons_succ, ← this, e, show 8 * (i + 1) = 8 + 8 * i by ring, pow_add, ← Int.ediv_ediv_of_nonneg (by positivity)]
      congr 2
      omega

/-- `word` reads the bytes in the order asked, the lightest first (`Little`) or the heaviest first (`Big`), for any number of bytes. -/
theorem n7_word (x : Array ℤ) (order : ByteOrder) (h : ∀ b ∈ x, 0 ≤ b ∧ b < 256) :
    word (α := ℝ) x order = n7_value (match order with | .Little => x.toList | .Big => x.toList.reverse) := by
  have key : ∀ l : List ℤ, (∀ b ∈ l, 0 ≤ b ∧ b < 256) → l.reverse.foldl (fun acc b => Rs.bitOr (Rs.shl acc 8) b) 0 = n7_value l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hl a (by simp)
      have hl' : ∀ b ∈ l, 0 ≤ b ∧ b < 256 := fun b hb => hl b (by simp [hb])
      rw [List.reverse_cons, List.foldl_append, ih hl', List.foldl_cons, List.foldl_nil, shl_or _ _ (n7_value_nonneg l hl') ha.1 ha.2]
      simp only [n7_value, List.foldr_cons]; ring
  cases order
  · have := key x.toList (by simpa using h)
    rw [← this]; simp [word]
  · have := key x.toList.reverse (by simpa using h)
    rw [← this]; simp [word]

/-- What `put` writes, byte by byte. -/
theorem n7_put (s : Array ℤ) (v : ℤ) (hv : 0 ≤ v) (order : ByteOrder) :
    (put (α := ℝ) s v order).size = s.size ∧ ∀ i : ℕ, i < s.size →
      Rs.idx (put (α := ℝ) s v order) i = v / 2 ^ (8 * (match order with | .Little => i | .Big => s.size - 1 - i)) % 256 := by
  unfold put
  simp only [id_run, id_pure]
  generalize hr : (forIn (m := Id) (Rs.rangeI 0 (Int.ofNat s.size)) s _) = r
  show r.size = s.size ∧ ∀ i : ℕ, i < s.size → Rs.idx r i = v / 2 ^ (8 * (match order with | .Little => i | .Big => s.size - 1 - i)) % 256
  rw [← hr]
  refine range_inv 0 (Int.ofNat s.size) (by simp) s _ (fun i q => q.size = s.size ∧ ∀ j : ℕ, (j : ℤ) < i → j < s.size →
      Rs.idx q j = v / 2 ^ (8 * (match order with | .Little => j | .Big => s.size - 1 - j)) % 256)
    (fun q => q.size = s.size ∧ ∀ i : ℕ, i < s.size → Rs.idx q i = v / 2 ^ (8 * (match order with | .Little => i | .Big => s.size - 1 - i)) % 256)
    ⟨rfl, fun j h => by omega⟩ (fun q h => ⟨h.1, fun i hi => h.2 i (by simpa using hi) hi⟩) ?_
  · rintro i q i0 i1 ⟨h1, h2⟩
    right
    refine ⟨_, rfl, by simpa using h1, fun j hj hj' => ?_⟩
    simp only [Int.ofNat_eq_natCast] at i1
    rw [idx_setIdx _ _ _ _ i0 (by omega) (by omega)]
    by_cases e : i = (j : ℤ)
    · rw [if_pos e]
      subst e
      rw [byteAt _ _ hv, byte_ok]
      cases order
      · rw [show (8 * (j : ℤ)).toNat = 8 * j by omega]
      · rw [show (8 * (Int.ofNat s.size - 1 - (j : ℤ))).toNat = 8 * (s.size - 1 - j) by simp only [Int.ofNat_eq_natCast]; omega]
    · rw [if_neg e]; exact h2 j (by omega) hj'

/-- `put` writes back the bytes that `word` read, in both byte orders, for a word of any number of bytes. -/
theorem n7_put_word (x s : Array ℤ) (order : ByteOrder) (hs : s.size = x.size) (h : ∀ b ∈ x, 0 ≤ b ∧ b < 256) :
    put (α := ℝ) s (word (α := ℝ) x order) order = x := by
  rw [n7_word x order h]
  have nn : 0 ≤ n7_value (match order with | .Little => x.toList | .Big => x.toList.reverse) := by
    cases order <;> exact n7_value_nonneg _ (by simpa using h)
  obtain ⟨h1, h2⟩ := n7_put s _ nn order
  refine ext_idx _ _ (h1.trans hs) fun j j0 j1 => ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le j0
  have hn : n < x.size := by omega
  rw [h2 n (by omega), idx_eq _ _ (by simpa using hn)]
  cases order
  · rw [n7_value_digit _ (by simpa using h) n (by simpa using hn)]; simp
  · rw [n7_value_digit _ (by simpa using h) _ (by simp; omega)]
    simp only [List.getElem_reverse, Array.length_toList, Array.getElem_toList, Int.toNat_natCast]
    congr 1; omega

theorem n7_blit_cell (s t : Array ℤ) (size i i' : ℤ) (hs : 0 < size) (h0 : 0 ≤ i) (h1 : i * size + size ≤ s.size) (ht : t.size = size) (h2 : 0 ≤ i') :
    (Rs.blit s (i * size) t).size = s.size ∧ cell (Rs.blit s (i * size) t) size i' = if i' = i then t else cell s size i' := by
  have p0 : 0 ≤ i * size := mul_nonneg h0 hs.le
  have e : Rs.blit s (i * size) t = Rs.blit s (i * size) (Rs.blit (Rs.slice s (i * size) (Int.ofNat s.size)) 0 t) := by
    apply Array.ext_getElem?
    intro j
    rw [blit_get _ _ _ p0 (by omega)]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le p0
    rw [hn] at h1 ⊢
    simp only [Rs.blit, Int.toNat_natCast, Array.getElem?_append, Array.size_append, Array.size_extract, Array.getElem?_extract]
    split_ifs <;> first
      | omega
      | (congr 1; omega)
      | (rw [Array.getElem?_eq_none (by omega)])
  rw [e]
  exact ⟨blit_size _ _ _ p0 (by omega), cell_blit _ _ _ _ _ hs h0 h1 ht h2⟩

/-- What undoes one row. -/
noncomputable def n7_undoRow (p : Predictor) (row : Array ℤ) (stride size : ℤ) (order : ByteOrder) : Except Unit (Array ℤ) :=
  match p with | .Plain => .ok row | .Horizontal => undo_horizontal (α := ℝ) row stride size order | .Float => undo_float (α := ℝ) row stride size order

/-- `undo_predictor` undoes every row by itself, and changes nothing when there is no predictor: when each row of `out` is the coded
form of the row of `orig`, the answer is `orig`. With `undo_horizontal_encode` and `undo_float_encode` this is the round trip of a chunk. -/
theorem n7_undo_predictor (out orig : Array ℤ) (rows row_bytes stride bits : ℤ) (p : Predictor) (order : ByteOrder) (r0 : 0 < row_bytes)
    (h1 : (out.size : ℤ) = rows * row_bytes) (h2 : orig.size = out.size) (hs : stride ≠ 0) (b0 : 0 ≤ bits) (b1 : bits < 2 ^ 64)
    (h : ∀ i, 0 ≤ i → i < rows → n7_undoRow p (cell out row_bytes i) stride (bits / 8) order = .ok (cell orig row_bytes i)) :
    undo_predictor (α := ℝ) out row_bytes stride bits p order = .ok orig := by
  have rows0 : 0 ≤ rows := by
    by_contra c
    have : rows * row_bytes < 0 := mul_neg_of_neg_of_pos (by omega) r0
    omega
  have cs : ∀ (s : Array ℤ) i, (s.size : ℤ) = rows * row_bytes → 0 ≤ i → i < rows → ((cell s row_bytes i).size : ℤ) = row_bytes ∧ i * row_bytes + row_bytes ≤ s.size := by
    intro s i e i0 i1
    have a1 : 0 ≤ i * row_bytes := mul_nonneg i0 r0.le
    have a2 : (i + 1) * row_bytes ≤ rows * row_bytes := mul_le_mul_of_nonneg_right (by omega) r0.le
    have a3 : (i + 1) * row_bytes = i * row_bytes + row_bytes := by ring
    simp only [cell, Array.size_extract]
    omega
  cases p with
  | Plain =>
    have : out = orig := by
      refine cells_eq out orig row_bytes rows r0 h1 h2.symm fun i i0 i1 => ?_
      have := h i i0 i1
      simp only [n7_undoRow] at this
      injection this
    subst this
    rfl
  | Horizontal =>
    unfold undo_predictor
    have m : Int.emod (Int.ofNat out.size) row_bytes = 0 := by
      show ((out.size : ℕ) : ℤ) % row_bytes = 0
      rw [h1]; exact Int.mul_emod_left _ _
    have d : Int.tdiv (Int.ofNat out.size) row_bytes = rows := by
      show Int.tdiv ((out.size : ℕ) : ℤ) row_bytes = rows
      rw [h1, Int.mul_tdiv_cancel _ r0.ne']
    have t : Int.tdiv bits 8 = bits / 8 := Int.tdiv_eq_ediv_of_nonneg b0
    simp only [reduceCtorEq, if_false, m, r0.ne', hs, d, t, decide_true, not_true_eq_false, or_self, except_pure, except_bind_ok]
    rw [if_pos ⟨by omega, by omega⟩]
    simp only [Except.mapError, except_bind_ok]
    refine range_ok_bind 0 rows rows0 _ _ _ _ (fun i s => s.size = out.size ∧ ∀ k, 0 ≤ k → k < rows → cell s row_bytes k = if k < i then cell orig row_bytes k else cell out row_bytes k)
      ⟨rfl, fun k k0 _ => by rw [if_neg (by omega)]⟩ ?_ ?_
    · rintro s ⟨s1, s2⟩
      refine congrArg _ (cells_eq s orig row_bytes rows r0 (by omega) (by omega) fun i i0 i1 => ?_)
      rw [s2 i i0 i1, if_pos i1]
    · rintro i s i0 i1 ⟨s1, s2⟩
      have e : Rs.slice s (i * row_bytes) (i * row_bytes + row_bytes) = cell out row_bytes i := by
        have := s2 i i0 i1; rw [if_neg (by omega)] at this; exact this
      have u := h i i0 i1
      simp only [n7_undoRow] at u
      simp only [e, u, except_bind_ok]
      refine ⟨_, rfl, ?_⟩
      have c1 := cs orig i (by omega) i0 i1
      have c2 := cs s i (by omega) i0 i1
      refine ⟨by rw [(n7_blit_cell s _ row_bytes i i r0 i0 c2.2 c1.1 i0).1, s1], fun k k0 k1 => ?_⟩
      rw [(n7_blit_cell s _ row_bytes i k r0 i0 c2.2 c1.1 k0).2, s2 k k0 k1]
      by_cases ki : k = i
      · rw [if_pos ki, if_pos (by omega), ki]
      · rw [if_neg ki]; split_ifs <;> first | rfl | omega
  | Float =>
    unfold undo_predictor
    have m : Int.emod (Int.ofNat out.size) row_bytes = 0 := by
      show ((out.size : ℕ) : ℤ) % row_bytes = 0
      rw [h1]; exact Int.mul_emod_left _ _
    have d : Int.tdiv (Int.ofNat out.size) row_bytes = rows := by
      show Int.tdiv ((out.size : ℕ) : ℤ) row_bytes = rows
      rw [h1, Int.mul_tdiv_cancel _ r0.ne']
    have t : Int.tdiv bits 8 = bits / 8 := Int.tdiv_eq_ediv_of_nonneg b0
    simp only [reduceCtorEq, if_false, m, r0.ne', hs, d, t, decide_true, not_true_eq_false, or_self, except_pure, except_bind_ok]
    rw [if_pos ⟨by omega, by omega⟩]
    simp only [Except.mapError, except_bind_ok]
    refine range_ok_bind 0 rows rows0 _ _ _ _ (fun i s => s.size = out.size ∧ ∀ k, 0 ≤ k → k < rows → cell s row_bytes k = if k < i then cell orig row_bytes k else cell out row_bytes k)
      ⟨rfl, fun k k0 _ => by rw [if_neg (by omega)]⟩ ?_ ?_
    · rintro s ⟨s1, s2⟩
      refine congrArg _ (cells_eq s orig row_bytes rows r0 (by omega) (by omega) fun i i0 i1 => ?_)
      rw [s2 i i0 i1, if_pos i1]
    · rintro i s i0 i1 ⟨s1, s2⟩
      have e : Rs.slice s (i * row_bytes) (i * row_bytes + row_bytes) = cell out row_bytes i := by
        have := s2 i i0 i1; rw [if_neg (by omega)] at this; exact this
      have u := h i i0 i1
      simp only [n7_undoRow] at u
      simp only [e, u, except_bind_ok]
      refine ⟨_, rfl, ?_⟩
      have c1 := cs orig i (by omega) i0 i1
      have c2 := cs s i (by omega) i0 i1
      refine ⟨by rw [(n7_blit_cell s _ row_bytes i i r0 i0 c2.2 c1.1 i0).1, s1], fun k k0 k1 => ?_⟩
      rw [(n7_blit_cell s _ row_bytes i k r0 i0 c2.2 c1.1 k0).2, s2 k k0 k1]
      by_cases ki : k = i
      · rw [if_pos ki, if_pos (by omega), ki]
      · rw [if_neg ki]; split_ifs <;> first | rfl | omega

end predictor

end ProjModel.Gen.projections.tiff_codec
