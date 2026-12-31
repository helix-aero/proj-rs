import ProjProofs.LemmasC
import ProjModel.Gen.projections.tiff_codec.lzw

/-! # LZW: the decoder undoes every encoder of TIFF 6.0, section 13 -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ProjModel.X4Lzw

open Gen.projections.tiff_codec.lzw LotC

variable {α : Type} [Num α]

/-! ## The bits of a stream -/

/-- The `n` lowest bits of a number, the heaviest first. -/
def x4_bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => v.testBit n :: x4_bits n v

/-- The bits of a file, the heaviest bit of each byte first. -/
def x4_stream (bytes : List ℤ) : List Bool := bytes.flatMap fun b => x4_bits 8 b.toNat

theorem x4_bits_length (n v : ℕ) : (x4_bits n v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [x4_bits, ih]

theorem x4_bits_get (n v k : ℕ) (h : k < n) : (x4_bits n v)[k]? = some (v.testBit (n - 1 - k)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [x4_bits]
    | succ k => rw [x4_bits, List.getElem?_cons_succ, ih k (by omega)]; congr 2; omega

theorem x4_stream_length (bytes : List ℤ) : (x4_stream bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons a l ih => simp only [x4_stream, List.flatMap_cons, List.length_append, x4_bits_length, List.length_cons] at *; omega

theorem x4_stream_get (bytes : List ℤ) (k : ℕ) (h : k < 8 * bytes.length) :
    (x4_stream bytes)[k]? = some ((bytes.getD (k / 8) 0).toNat.testBit (7 - k % 8)) := by
  induction bytes generalizing k with
  | nil => simp at h
  | cons a l ih =>
    simp only [x4_stream, List.flatMap_cons]
    by_cases c : k < 8
    · rw [List.getElem?_append_left (by rw [x4_bits_length]; exact c), x4_bits_get _ _ _ c, show k / 8 = 0 by omega, show k % 8 = k by omega]
      rfl
    · rw [List.getElem?_append_right (by rw [x4_bits_length]; omega), x4_bits_length]
      have := ih (k - 8) (by simp only [List.length_cons] at h; omega)
      simp only [x4_stream] at this
      rw [this, show k / 8 = (k - 8) / 8 + 1 by omega, show k % 8 = (k - 8) % 8 by omega]
      rfl

theorem x4_bits_of (l : List Bool) : ∃ v < 2 ^ l.length, l = x4_bits l.length v := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨v, h1, h2⟩ := ih
    have low : ∀ n u : ℕ, x4_bits n (2 ^ l.length * u + v) = x4_bits n v ∨ l.length < n := by
      intro n u
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        by_cases c : l.length < n + 1
        · exact Or.inr c
        · left
          rw [x4_bits, x4_bits, Nat.testBit_two_pow_mul_add u h1, if_pos (by omega), ih.resolve_right (by omega)]
    refine ⟨2 ^ l.length * a.toNat + v, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]; cases a <;> simp <;> omega
    · rw [List.length_cons, x4_bits, (low l.length a.toNat).resolve_right (by omega), ← h2, Nat.testBit_two_pow_mul_add _ h1, if_neg (by omega)]
      cases a <;> simp

theorem x4_bits_inj (n u v : ℕ) (hu : u < 2 ^ n) (hv : v < 2 ^ n) (h : x4_bits n u = x4_bits n v) : u = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < n
  · have := congrArg (fun l => l[n - 1 - i]?) h
    simp only [x4_bits_get _ _ _ (show n - 1 - i < n by omega), show n - 1 - (n - 1 - i) = i by omega, Option.some.injEq] at this
    exact this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- A code is read from the bits it was written with. -/
theorem x4_read (s : Codes) (w v : ℕ) (rest : List Bool) (b0 : 0 ≤ s.bit) (hw : w < 2 ^ 64) (hb : ∀ b ∈ s.bytes.toList, 0 ≤ b ∧ b ≤ 255)
    (hv : v < 2 ^ w) (h : (x4_stream s.bytes.toList).drop s.bit.toNat = x4_bits w v ++ rest) (ht : s.bit + w ≤ 8 * s.bytes.size) :
    Codes.read (α := α) s w = (some (v : ℤ), { s with bit := s.bit + w }) := by
  have e0 : (0 : ℤ) ≤ w ∧ (w : ℤ) ≤ 2 ^ 64 - 1 := by omega
  unfold Codes.read
  simp only [e0, and_self, if_true, Except.toOption, id_bind, id_pure, id_run, Int.ofNat_eq_natCast]
  rw [if_neg (by omega)]
  generalize hr : (forIn (m := Id) (Rs.rangeI 0 (w : ℤ)) (s, (0 : ℤ)) _) = r
  suffices r = ({ s with bit := s.bit + w }, (v : ℤ)) by rw [this]
  rw [← hr]
  refine range_inv 0 w e0.1 ((s, 0) : Codes × ℤ) _ (fun i q => q = ({ s with bit := s.bit + i }, ((v / 2 ^ (w - i.toNat) : ℕ) : ℤ)))
    (fun q => q = ({ s with bit := s.bit + w }, (v : ℤ))) (by simp [Nat.div_eq_of_lt hv]) (by intro q h; simpa using h) ?_
  rintro i - i0 i1 rfl
  right
  refine ⟨_, rfl, ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
  obtain ⟨b, hbit⟩ := Int.eq_ofNat_of_zero_le b0
  have hn : n < w := by omega
  have g := congrArg (fun l => l[n]?) h
  simp only [List.getElem?_drop, List.getElem?_append_left (show n < (x4_bits w v).length by rw [x4_bits_length]; exact hn), x4_bits_get _ _ _ hn] at g
  rw [hbit, Int.toNat_natCast, x4_stream_get _ _ (by rw [Array.length_toList]; omega), Option.some.injEq] at g
  have ib : (b + n) / 8 < s.bytes.size := by omega
  have e1 : Rs.idx s.bytes (Int.tdiv (s.bit + (n : ℤ)) 8) = s.bytes.toList.getD ((b + n) / 8) 0 := by
    rw [hbit, show Int.tdiv ((b : ℤ) + n) 8 = (((b + n) / 8 : ℕ) : ℤ) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; push_cast; rfl, idx_eq _ _ (by rw [Int.toNat_natCast]; exact ib)]
    simp only [Int.toNat_natCast]
    simp [List.getD, ib]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s.bytes.toList.getD ((b + n) / 8) 0 = m := by
    refine Int.eq_ofNat_of_zero_le ?_
    have : s.bytes.toList.getD ((b + n) / 8) 0 ∈ s.bytes.toList := by
      rw [List.getD_eq_getElem _ _ (by rw [Array.length_toList]; exact ib)]; exact List.getElem_mem _
    exact (hb _ this).1
  have e2 : (7 : ℤ) - Int.tmod (s.bit + (n : ℤ)) 8 = ((7 - (b + n) % 8 : ℕ) : ℤ) := by
    rw [hbit, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  rw [hm, Int.toNat_natCast] at g
  have e3 : Rs.bitAnd (Rs.shr (m : ℤ) ((7 - (b + n) % 8 : ℕ) : ℤ)) 1 = (((v.testBit (w - 1 - n)).toNat : ℕ) : ℤ) := by
    rw [← g]
    unfold Rs.bitAnd Rs.shr
    rw [Int.toNat_natCast, show ((m : ℤ) / 2 ^ (7 - (b + n) % 8)) = ((m / 2 ^ (7 - (b + n) % 8) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast,
      show (1 : ℤ).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.toNat_testBit, Int.ofNat_eq_natCast]
  have orr : ∀ (n : ℕ) (b : Bool), Rs.bitOr (Rs.shl (n : ℤ) 1) ((b.toNat : ℕ) : ℤ) = ((2 * n + b.toNat : ℕ) : ℤ) := by
    intro n b
    unfold Rs.bitOr Rs.shl
    have e : ((n : ℤ) * 2 ^ (1 : ℤ).toNat).toNat = 2 ^ 1 * n := by
      rw [show ((n : ℤ) * 2 ^ (1 : ℤ).toNat) = ((2 ^ 1 * n : ℕ) : ℤ) by push_cast; ring_nf]; rfl
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := b.toNat) (by cases b <;> simp) n
    rw [e, Int.toNat_natCast, ← this, Int.ofNat_eq_natCast]
  simp only [Int.toNat_natCast]
  rw [e1, hm, e2, e3, orr, show ((n : ℤ) + 1).toNat = n + 1 by omega]
  have st : v / 2 ^ (w - (n + 1)) = 2 * (v / 2 ^ (w - n)) + (v.testBit (w - 1 - n)).toNat := by
    rw [show w - n = w - (n + 1) + 1 by omega, show w - 1 - n = w - (n + 1) by omega, pow_succ, ← Nat.div_div_eq_div_mul, Nat.toNat_testBit]
    omega
  rw [st, add_assoc]

theorem x4_read_none (s : Codes) (w : ℕ) (hw : w < 2 ^ 64) (ht : 8 * s.bytes.size < s.bit + w) :
    Codes.read (α := α) s w = (none, s) := by
  have e0 : (0 : ℤ) ≤ w ∧ (w : ℤ) ≤ 2 ^ 64 - 1 := by omega
  unfold Codes.read
  simp only [e0, and_self, if_true, Except.toOption, id_bind, id_pure, id_run, Int.ofNat_eq_natCast]
  rw [if_pos (by omega)]

/-! ## The dictionary -/

/-- What a code stands for once the words `ws` were written since the last clear code (TIFF 6.0, section 13): a byte below 256; from 258 on,
in order and up to 4095, each word followed by the first byte of the next one. -/
def x4_stands (ws : List (List ℤ)) (c : ℕ) (w : List ℤ) : Prop :=
  (c < 256 ∧ w = [(c : ℤ)]) ∨ ∃ k u v, c = 258 + k ∧ c < 4096 ∧ ws[k]? = some u ∧ ws[k + 1]? = some v ∧ w = u ++ v.take 1

/-- The width of the next code after `n` words: 9 bits, then one more when the dictionary comes one short of a power of two, 12 at most. -/
def x4_width (n : ℕ) : ℕ := if n < 254 then 9 else if n < 766 then 10 else if n < 1790 then 11 else 12

/-- The streams that TIFF 6.0 allows for some bytes, after the words `ws`: at any place the code of a word, whatever the word chosen, or a
clear code; then the end code and anything after it, or nothing but fewer bits than a code. -/
inductive X4Stream : List (List ℤ) → List ℤ → List Bool → Prop
  | word (ws w c data bits) : x4_stands (ws ++ [w]) c w → X4Stream (ws ++ [w]) data bits → X4Stream ws (w ++ data) (x4_bits (x4_width ws.length) c ++ bits)
  | clear (ws data bits) : X4Stream [] data bits → X4Stream ws data (x4_bits (x4_width ws.length) 256 ++ bits)
  | stop (ws bits) : X4Stream ws [] (x4_bits (x4_width ws.length) 257 ++ bits)
  | cut (ws bits) : bits.length < x4_width ws.length → X4Stream ws [] bits

theorem x4_width_le (n : ℕ) : 9 ≤ x4_width n ∧ x4_width n ≤ 12 := by
  unfold x4_width; split_ifs <;> omega

theorem x4_width_room (n c : ℕ) (h : c < 258 + n) (h' : c < 4096) : c < 2 ^ x4_width n := by
  unfold x4_width; split_ifs <;> norm_num <;> omega

theorem x4_stands_lt {ws : List (List ℤ)} {w : List ℤ} {c : ℕ} (h : x4_stands (ws ++ [w]) c w) : c < 258 + ws.length ∧ c < 4096 ∧ c ≠ 256 ∧ c ≠ 257 := by
  rcases h with ⟨h, -⟩ | ⟨k, u, v, h1, h2, h3, h4, -⟩
  · omega
  · have := (List.getElem?_eq_some_iff.mp h4).1
    simp only [List.length_append, List.length_singleton] at this
    omega

theorem x4_lzw_iff {ws : List (List ℤ)} {data : List ℤ} {bits : List Bool} {v : ℕ} (hv : v < 2 ^ x4_width ws.length) :
    X4Stream ws data (x4_bits (x4_width ws.length) v ++ bits) ↔ (v = 256 ∧ X4Stream [] data bits) ∨ (v = 257 ∧ data = []) ∨
      ∃ w d, x4_stands (ws ++ [w]) v w ∧ data = w ++ d ∧ X4Stream (ws ++ [w]) d bits := by
  have pw : 2 ^ 9 ≤ 2 ^ x4_width ws.length := Nat.pow_le_pow_right (by norm_num) (x4_width_le _).1
  constructor
  · intro h
    generalize hb : x4_bits (x4_width ws.length) v ++ bits = B at h
    have cut : ∀ c b, c < 2 ^ x4_width ws.length → x4_bits (x4_width ws.length) v ++ bits = x4_bits (x4_width ws.length) c ++ b → v = c ∧ bits = b := by
      intro c b hc e
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [x4_bits_length, x4_bits_length])
      exact ⟨x4_bits_inj _ _ _ hv hc e1, e2⟩
    cases h with
    | word _ w c d b h1 h2 =>
      obtain ⟨rfl, rfl⟩ := cut c b (x4_width_room _ _ (x4_stands_lt h1).1 (x4_stands_lt h1).2.1) hb
      exact Or.inr (Or.inr ⟨w, d, h1, rfl, h2⟩)
    | clear _ _ b h1 => obtain ⟨rfl, rfl⟩ := cut 256 b (by omega) hb; exact Or.inl ⟨rfl, h1⟩
    | stop _ b => obtain ⟨rfl, rfl⟩ := cut 257 b (by omega) hb; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | cut _ _ h1 => rw [← hb, List.length_append, x4_bits_length] at h1; omega
  · rintro (⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨w, d, h1, rfl, h2⟩)
    · exact .clear _ _ _ h
    · exact .stop _ _
    · exact .word _ _ _ _ _ h1 h2

theorem x4_lzw_short {ws : List (List ℤ)} {data : List ℤ} {bits : List Bool} (h : bits.length < x4_width ws.length) : X4Stream ws data bits ↔ data = [] := by
  constructor
  · intro g
    cases g with
    | cut => rfl
    | stop => rfl
    | word _ w c d b h1 h2 => rw [List.length_append, x4_bits_length] at h; omega
    | clear _ _ b h1 => rw [List.length_append, x4_bits_length] at h; omega
  · rintro rfl; exact .cut _ _ h

/-! ## The table of the decoder -/

/-- The text of a code in the table. -/
inductive X4Says (t : Table) : ℤ → List ℤ → Prop
  | root (c : ℤ) (h0 : 0 ≤ c) (h1 : c < 256) : X4Says t c [c]
  | step (c : ℤ) (l : List ℤ) (h0 : 258 ≤ c) (h1 : c < t.next) (h : X4Says t (Rs.idx t.prefix' c) l) : X4Says t c (l ++ [Rs.idx t.last c])

structure X4Ok (t : Table) : Prop where
  s1 : t.prefix'.size = 4096
  s2 : t.last.size = 4096
  s3 : t.first.size = 4096
  s4 : t.len.size = 4096
  n0 : 258 ≤ t.next
  n1 : t.next ≤ 4096
  root : ∀ c, 0 ≤ c → c < 256 → Rs.idx t.last c = c ∧ Rs.idx t.first c = c ∧ Rs.idx t.len c = 1
  link : ∀ c, 258 ≤ c → c < t.next → (0 ≤ Rs.idx t.prefix' c ∧ Rs.idx t.prefix' c < t.next) ∧ Rs.idx t.first c = Rs.idx t.first (Rs.idx t.prefix' c) ∧ Rs.idx t.len c = Rs.idx t.len (Rs.idx t.prefix' c) + 1

theorem X4Says.sound {t : Table} {c : ℤ} {l : List ℤ} (h : X4Says t c l) (ok : X4Ok t) :
    l.take 1 = [Rs.idx t.first c] ∧ Rs.idx t.len c = l.length ∧ 0 ≤ c ∧ c < t.next := by
  have := ok.n0
  induction h with
  | root c h0 h1 => obtain ⟨-, r2, r3⟩ := ok.root c h0 h1; exact ⟨by rw [r2]; rfl, by rw [r3]; rfl, h0, by omega⟩
  | step c l h0 h1 h ih =>
    obtain ⟨a, b, -, -⟩ := ih
    obtain ⟨-, l1, l2⟩ := ok.link c h0 h1
    refine ⟨?_, by rw [l2, b]; simp, by omega, h1⟩
    cases l with
    | nil => cases a
    | cons x l => rw [l1]; simpa using a

/-- The last `n` bytes of the text of a code: those of its prefix, then its own byte. -/
def x4_word (t : Table) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, code => x4_word t n (Rs.idx t.prefix' code) ++ [Rs.idx t.last code]

theorem X4Says.word {t : Table} {c : ℤ} {l : List ℤ} (h : X4Says t c l) (ok : X4Ok t) : x4_word t l.length c = l := by
  induction h with
  | root c h0 h1 => simp [x4_word, (ok.root c h0 h1).1]
  | step c l h0 h1 h ih => rw [List.length_append, List.length_singleton, x4_word, ih]

theorem x4_id_bind {σ γ : Type} (x : Id σ) (K : σ → Id γ) (P : σ → Prop) (Q : γ → Prop) (hx : P (Id.run x)) (hK : ∀ s, P s → Q (Id.run (K s))) :
    Q (Id.run (x >>= K)) := hK _ hx

theorem x4_emit {t : Table} {c : ℤ} {l : List ℤ} (h : X4Says t c l) (ok : X4Ok t) (out : Array ℤ) :
    (Table.emit (α := α) t c out).toList = out.toList ++ l := by
  have hw := h.word ok
  have hn := (h.sound ok).2.1
  generalize l.length = n at hw hn
  subst hw
  unfold Table.emit
  dsimp only
  rw [hn]
  have e : Rs.slice out 0 (Int.ofNat out.size + (n : ℤ)) ++ Array.replicate ((Int.ofNat out.size + (n : ℤ)).toNat - out.size) (0 : ℤ) = out ++ Array.replicate n 0 := by
    have a : (Int.ofNat out.size + (n : ℤ)).toNat = out.size + n := by simp; omega
    unfold Rs.slice
    rw [a, show out.size + n - out.size = n by omega]
    congr 1
    apply Array.toList_inj.1
    rw [Array.toList_extract, List.extract_eq_take_drop, Int.toNat_zero, List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]
  rw [e]
  refine x4_id_bind _ _ (fun (s : Array ℤ × ℤ) => s.1.toList = out.toList ++ x4_word t n c) (fun (r : Array ℤ) => r.toList = out.toList ++ x4_word t n c) ?_ (fun s hs => hs)
  refine range_inv 0 n (by omega) _ _ (fun i (s : Array ℤ × ℤ) => ∃ (m : ℕ) (tail : List ℤ), (m : ℤ) = n - i ∧
    s.1.toList = out.toList ++ List.replicate m 0 ++ tail ∧ x4_word t n c = x4_word t m s.2 ++ tail)
    (fun (s : Array ℤ × ℤ) => s.1.toList = out.toList ++ x4_word t n c) ⟨n, [], by omega, by simp, by simp⟩ ?_ ?_
  · rintro ⟨a, b⟩ ⟨m, tail, h1, h2, h3⟩
    obtain rfl : m = 0 := by omega
    dsimp only at h2 h3 ⊢
    rw [h2, h3]; simp [x4_word]
  · rintro i ⟨a, b⟩ h0 h1 ⟨m, tail, g1, g2, g3⟩
    dsimp only at g2 g3 ⊢
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    right
    refine ⟨_, rfl, m, Rs.idx t.last b :: tail, by omega, ?_, ?_⟩
    · dsimp only
      have p : (Int.ofNat out.size + (n : ℤ) - 1 - i).toNat = (out.toList ++ List.replicate m 0).length := by simp; omega
      rw [Rs.setIdx, p, Array.toList_setIfInBounds, g2, List.replicate_succ', ← List.append_assoc, List.append_assoc _ [0] tail,
        List.set_append_right _ _ (le_refl _), Nat.sub_self]
      rfl
    · rw [g3, x4_word]; simp

theorem x4_new : X4Ok (Table.new (α := α)) ∧ (Table.new (α := α)).next = 258 := by
  refine ⟨⟨by simp [Table.new, TABLE], by simp [Table.new, TABLE], by simp [Table.new, TABLE], by simp [Table.new, TABLE], le_refl _, by simp [Table.new, FIRST], ?_, ?_⟩, rfl⟩
  · intro c h0 h1
    have e : Rs.idx (Table.new (α := α)).last c = c := by
      rw [idx_eq _ _ (by simp [Table.new, TABLE]; omega)]
      simp only [Table.new, Array.getElem_map, rangeI_get]
      rw [show (0 : ℤ) + (c.toNat : ℤ) = c by omega, Int.tmod_eq_emod_of_nonneg h0, if_pos ⟨by omega, by omega⟩, Int.emod_eq_of_lt h0 h1]
      rfl
    refine ⟨e, e, ?_⟩
    rw [idx_eq _ _ (by simp [Table.new, TABLE]; omega)]
    simp [Table.new]
  · intro c h0 h1
    simp only [Table.new, FIRST] at h1; omega

theorem x4_add (t : Table) (p b : ℤ) (h : X4Ok t) (room : t.next < 4096) (p0 : 0 ≤ p) (p1 : p < t.next) :
    X4Ok (Table.add (α := α) t p b) ∧ (Table.add (α := α) t p b).next = t.next + 1 ∧
      (∀ c l, X4Says t c l → X4Says (Table.add (α := α) t p b) c l) ∧
      ∀ l, X4Says t p l → X4Says (Table.add (α := α) t p b) t.next (l ++ [b]) := by
  have n0 := h.n0
  have e1 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := α) t p b).prefix' c = if t.next = c then p else Rs.idx t.prefix' c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s1]; omega)
  have e2 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := α) t p b).last c = if t.next = c then b else Rs.idx t.last c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s2]; omega)
  have e3 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := α) t p b).first c = if t.next = c then Rs.idx t.first p else Rs.idx t.first c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s3]; omega)
  have e4 : ∀ c, 0 ≤ c → Rs.idx (Table.add (α := α) t p b).len c = if t.next = c then Rs.idx t.len p + 1 else Rs.idx t.len c :=
    fun c hc => idx_setIdx _ _ _ _ (by omega) hc (by rw [h.s4]; omega)
  have e5 : (Table.add (α := α) t p b).next = t.next + 1 := rfl
  have keep : ∀ c l, X4Says t c l → X4Says (Table.add (α := α) t p b) c l := by
    intro c l s
    induction s with
    | root c h0 h1 => exact .root c h0 h1
    | step c l h0 h1 s ih =>
      have := X4Says.step (t := Table.add (α := α) t p b) c l h0 (by omega) (by rw [e1 c (by omega), if_neg (by omega)]; exact ih)
      rwa [e2 c (by omega), if_neg (by omega)] at this
  have new : ∀ l, X4Says t p l → X4Says (Table.add (α := α) t p b) t.next (l ++ [b]) := by
    intro l s
    have := X4Says.step (t := Table.add (α := α) t p b) t.next l n0 (by omega) (by rw [e1 _ (by omega), if_pos rfl]; exact keep p l s)
    rwa [e2 _ (by omega), if_pos rfl] at this
  refine ⟨⟨by simp [Table.add, id_run, h.s1], by simp [Table.add, id_run, h.s2], by simp [Table.add, id_run, h.s3], by simp [Table.add, id_run, h.s4], by omega, by omega, ?_, ?_⟩, e5, keep, new⟩
  · intro c c0 c1
    rw [e2 c c0, e3 c c0, e4 c c0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact h.root c c0 c1
  · intro c c0 c1
    rw [e1 c (by omega), e3 c (by omega), e4 c (by omega)]
    by_cases e : t.next = c
    · rw [if_pos e, if_pos e, if_pos e, e3 p p0, e4 p p0, if_neg (by omega), if_neg (by omega)]
      exact ⟨by omega, rfl, rfl⟩
    · obtain ⟨g0, g1, g2⟩ := h.link c c0 (by omega)
      rw [if_neg e, if_neg e, if_neg e, e3 _ g0.1, e4 _ g0.1, if_neg (by omega), if_neg (by omega)]
      exact ⟨by omega, g1, g2⟩

/-! ## One code -/

/-- What the decoder holds after the words `ws`. -/
structure X4Held (ws : List (List ℤ)) (t : Table) (width : ℤ) (prev : Option ℤ) : Prop where
  ok : X4Ok t
  next : t.next = min 4096 (258 + ((ws.length - 1 : ℕ) : ℤ))
  width : width = x4_width ws.length
  prev : (ws = [] ∧ prev = none) ∨ ∃ ws' p c, ws = ws' ++ [p] ∧ prev = some c ∧ X4Says t c p
  text : ∀ c w, x4_stands ws c w → X4Says t c w

theorem x4_stands_nil (c : ℕ) (w : List ℤ) : x4_stands ([] ++ [w]) c w ↔ c < 256 ∧ w = [(c : ℤ)] := by
  constructor
  · rintro (h | ⟨k, u, v, -, -, -, h, -⟩)
    · exact h
    · simp at h
  · exact Or.inl

theorem x4_stands_snoc (ws : List (List ℤ)) (p w w' : List ℤ) (c : ℕ) :
    x4_stands ((ws ++ [p]) ++ [w']) c w ↔ x4_stands (ws ++ [p]) c w ∨ (c = 258 + ws.length ∧ c < 4096 ∧ w = p ++ w'.take 1) := by
  constructor
  · rintro (h | ⟨k, u, v, h1, h2, h3, h4, h5⟩)
    · exact Or.inl (Or.inl h)
    · by_cases e : k + 1 < (ws ++ [p]).length
      · rw [List.getElem?_append_left (by omega)] at h3
        rw [List.getElem?_append_left e] at h4
        exact Or.inl (Or.inr ⟨k, u, v, h1, h2, h3, h4, h5⟩)
      · have l := (List.getElem?_eq_some_iff.mp h4).1
        simp only [List.length_append, List.length_singleton] at l e
        obtain rfl : k = ws.length := by omega
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)] at h3
        rw [List.getElem?_append_right (by simp)] at h4
        simp at h3 h4
        subst h3 h4
        exact Or.inr ⟨h1, h2, h5⟩
  · rintro ((h | ⟨k, u, v, h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, u, v, h1, h2, ?_, ?_, h5⟩
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1]; exact h3
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h4).1]; exact h4
    · exact Or.inr ⟨ws.length, p, w', h1, h2, by simp, by simp, h3⟩

theorem x4_stands_unique {ws : List (List ℤ)} {c : ℕ} {w w' : List ℤ} (h : x4_stands ws c w) (h' : x4_stands ws c w') : w = w' := by
  rcases h with ⟨h1, rfl⟩ | ⟨k, u, v, h1, h2, h3, h4, rfl⟩ <;> rcases h' with ⟨g1, rfl⟩ | ⟨k', u', v', g1, g2, g3, g4, rfl⟩
  · rfl
  · omega
  · omega
  · obtain rfl : k = k' := by omega
    rw [h3] at g3; rw [h4] at g4; cases g3; cases g4; rfl

theorem x4_grow (l : ℕ) (next : ℤ) (h : next = 259 + l) (h' : next ≤ 4096) :
    (if next + 1 ≥ Rs.shl 1 ((x4_width (l + 1) : ℕ) : ℤ) ∧ ((x4_width (l + 1) : ℕ) : ℤ) < 12 then ((x4_width (l + 1) : ℕ) : ℤ) + 1 else ((x4_width (l + 1) : ℕ) : ℤ)) =
      x4_width (l + 2) := by
  have e : Rs.shl 1 ((x4_width (l + 1) : ℕ) : ℤ) = 2 ^ x4_width (l + 1) := by unfold Rs.shl; rw [Int.toNat_natCast, one_mul]
  rw [e]
  by_cases a : l + 1 < 254
  · rw [show x4_width (l + 1) = 9 by simp only [x4_width, if_pos a]]
    by_cases b : l + 2 < 254
    · rw [if_neg (by norm_num; omega)]; simp only [x4_width, if_pos b]
    · rw [if_pos (by norm_num; omega)]; simp only [x4_width, if_neg b, if_pos (show l + 2 < 766 by omega)]; rfl
  by_cases a' : l + 1 < 766
  · rw [show x4_width (l + 1) = 10 by simp only [x4_width, if_neg a, if_pos a']]
    by_cases b : l + 2 < 766
    · rw [if_neg (by norm_num; omega)]; simp only [x4_width, if_neg (show ¬ l + 2 < 254 by omega), if_pos b]
    · rw [if_pos (by norm_num; omega)]; simp only [x4_width, if_neg (show ¬ l + 2 < 254 by omega), if_neg b, if_pos (show l + 2 < 1790 by omega)]; rfl
  by_cases a'' : l + 1 < 1790
  · rw [show x4_width (l + 1) = 11 by simp only [x4_width, if_neg a, if_neg a', if_pos a'']]
    by_cases b : l + 2 < 1790
    · rw [if_neg (by norm_num; omega)]; simp only [x4_width, if_neg (show ¬ l + 2 < 254 by omega), if_neg (show ¬ l + 2 < 766 by omega), if_pos b]
    · rw [if_pos (by norm_num; omega)]; simp only [x4_width, if_neg (show ¬ l + 2 < 254 by omega), if_neg (show ¬ l + 2 < 766 by omega), if_neg b]; rfl
  · rw [show x4_width (l + 1) = 12 by simp only [x4_width, if_neg a, if_neg a', if_neg a'']]
    rw [if_neg (by norm_num)]; simp only [x4_width, if_neg (show ¬ l + 2 < 254 by omega), if_neg (show ¬ l + 2 < 766 by omega), if_neg (show ¬ l + 2 < 1790 by omega)]

theorem x4_step {ws : List (List ℤ)} {t : Table} {width pc : ℤ} (h : X4Held ws t width (some pc)) {v : ℕ}
    (n6 : v ≠ 256) (n7 : v ≠ 257) :
    ((¬ (v : ℤ) < t.next ∧ ((v : ℤ) ≠ t.next ∨ t.next ≥ 4096)) ∧ ∀ w, ¬ x4_stands (ws ++ [w]) v w) ∨
    (¬ (¬ (v : ℤ) < t.next ∧ ((v : ℤ) ≠ t.next ∨ t.next ≥ 4096)) ∧ ∃ w, x4_stands (ws ++ [w]) v w ∧ (∀ w', x4_stands (ws ++ [w']) v w' → w' = w) ∧
      ∀ b, b = Rs.idx t.first (if (v : ℤ) < t.next then (v : ℤ) else pc) →
        ((t.next < 4096 → X4Held (ws ++ [w]) (Table.add (α := α) t pc b)
            (if (Table.add (α := α) t pc b).next + 1 ≥ Rs.shl 1 width ∧ width < 12 then width + 1 else width) (some v) ∧
            X4Says (Table.add (α := α) t pc b) v w) ∧
          (¬ t.next < 4096 → X4Held (ws ++ [w]) t width (some v) ∧ X4Says t v w))) := by
  obtain ⟨ok, hn, hw, hp, ht⟩ := h
  have n0 := ok.n0
  have n1 := ok.n1
  rcases hp with ⟨-, h⟩ | ⟨ws, p, c, rfl, h, hs⟩
  · cases h
  cases h
  obtain ⟨p1, p2, p3, p4⟩ := hs.sound ok
  have hl : (ws ++ [p]).length = ws.length + 1 := by simp
  rw [hl] at hn hw
  have hn : t.next = min 4096 (258 + (ws.length : ℤ)) := by rw [hn]; congr 2
  have pne : p ≠ [] := by rintro rfl; cases p1
  have hl2 : ∀ w : List ℤ, ((ws ++ [p]) ++ [w]).length = ws.length + 2 := by intro w; simp
  have finish : ∀ w, x4_stands ((ws ++ [p]) ++ [w]) v w → ∀ b, w.take 1 = [b] →
      ((t.next < 4096 → X4Held ((ws ++ [p]) ++ [w]) (Table.add (α := α) t pc b)
            (if (Table.add (α := α) t pc b).next + 1 ≥ Rs.shl 1 width ∧ width < 12 then width + 1 else width) (some v) ∧
            X4Says (Table.add (α := α) t pc b) v w) ∧
          (¬ t.next < 4096 → X4Held ((ws ++ [p]) ++ [w]) t width (some v) ∧ X4Says t v w)) := by
    intro w hw' b hb
    constructor
    · intro room
      obtain ⟨a1, a2, a3, a4⟩ := x4_add (α := α) t pc b ok room p3 p4
      have tx : ∀ (c : ℕ) w', x4_stands ((ws ++ [p]) ++ [w]) c w' → X4Says (Table.add (α := α) t pc b) c w' := by
        intro c w' h
        rcases (x4_stands_snoc _ _ _ _ _).mp h with h | ⟨h1, h2, rfl⟩
        · exact a3 _ _ (ht _ _ h)
        · rw [hb, show (c : ℤ) = t.next by omega]; exact a4 p hs
      refine ⟨⟨a1, ?_, ?_, Or.inr ⟨_, _, _, rfl, rfl, tx _ _ hw'⟩, tx⟩, tx _ _ hw'⟩
      · rw [a2, hl2]; omega
      · rw [hl2, hw]; exact x4_grow _ _ (by omega) (by omega)
    · intro full
      have tx : ∀ (c : ℕ) w', x4_stands ((ws ++ [p]) ++ [w]) c w' → X4Says t c w' := by
        intro c w' h
        rcases (x4_stands_snoc _ _ _ _ _).mp h with h | ⟨h1, h2, rfl⟩
        · exact ht _ _ h
        · omega
      refine ⟨⟨ok, by rw [hl2]; omega, ?_, Or.inr ⟨_, _, _, rfl, rfl, tx _ _ hw'⟩, tx⟩, tx _ _ hw'⟩
      rw [hw, hl2]
      simp only [x4_width]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases k : (v : ℤ) < t.next
  swap
  · by_cases k' : (v : ℤ) ≠ t.next ∨ t.next ≥ 4096
    · refine Or.inl ⟨⟨k, k'⟩, fun w hs => ?_⟩
      have := x4_stands_lt hs
      rw [hl] at this
      omega
    · right
      have one : (p ++ p.take 1).take 1 = p.take 1 := by
        cases p with
        | nil => exact absurd rfl pne
        | cons a l => simp
      refine ⟨by tauto, p ++ p.take 1, (x4_stands_snoc _ _ _ _ _).mpr (Or.inr ⟨by omega, by omega, by rw [one]⟩), ?_, ?_⟩
      · intro w' h
        rcases (x4_stands_snoc _ _ _ _ _).mp h with h | ⟨h1, h2, h3⟩
        · have := (ht _ _ h).sound ok; omega
        · rw [h3]
          congr 1
          rw [h3]
          cases p with
          | nil => exact absurd rfl pne
          | cons a l => simp
      · rintro b hb
        rw [if_neg k] at hb
        refine finish _ ((x4_stands_snoc _ _ _ _ _).mpr (Or.inr ⟨by omega, by omega, by rw [one]⟩)) b ?_
        rw [one, hb, p1]
  · right
    have old : ∃ w, x4_stands (ws ++ [p]) v w := by
      by_cases c : v < 256
      · exact ⟨_, Or.inl ⟨c, rfl⟩⟩
      · have i1 : v - 258 + 1 < (ws ++ [p]).length := by rw [hl]; omega
        exact ⟨_, Or.inr ⟨v - 258, _, _, by omega, by omega, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem i1, rfl⟩⟩
    obtain ⟨w, hw'⟩ := old
    refine ⟨by tauto, w, (x4_stands_snoc _ _ _ _ _).mpr (Or.inl hw'), ?_, ?_⟩
    · intro w' h
      rcases (x4_stands_snoc _ _ _ _ _).mp h with h | ⟨h1, h2, h3⟩
      · exact x4_stands_unique h hw'
      · omega
    · rintro b hb
      rw [if_pos k] at hb
      exact finish _ ((x4_stands_snoc _ _ _ _ _).mpr (Or.inl hw')) b (by rw [hb]; exact ((ht _ _ hw').sound ok).1)

/-! ## The whole stream -/

/-- `decode` answers some bytes exactly when the stream is one that TIFF 6.0 allows for them: it undoes every LZW encoder, whatever the way it
cuts the bytes into words and wherever it clears its table, and it accepts nothing else. -/
theorem x4_decode_iff (input : Array ℤ) (expected : ℤ) (out : Array ℤ) (bytes : ∀ b ∈ input.toList, 0 ≤ b ∧ b ≤ 255) (small : input.size ≤ 1000000) :
    decode (α := α) input expected = .ok out ↔ (out.size : ℤ) = expected ∧ X4Stream [] out.toList (x4_stream input.toList) := by
  unfold decode
  simp only [except_throw, except_pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  generalize hf : (fun (x : ℕ) (__s : Codes × Table × Array ℤ × ℤ × Option ℤ) => _) = f
  generalize hk : (fun (__s : Codes × Table × Array ℤ × ℤ × Option ℤ) => _) = k
  have key : ∀ (l : List ℕ) (ws : List (List ℤ)) (t : Table) (acc : Array ℤ) (width : ℤ) (prev : Option ℤ) (bit : ℕ), X4Held ws t width prev →
      ((x4_stream input.toList).drop bit).length < 9 * l.length →
      ((forIn l (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, prev) f >>= k) = .ok out ↔
        (out.size : ℤ) = expected ∧ ∃ d, out.toList = acc.toList ++ d ∧ X4Stream ws d ((x4_stream input.toList).drop bit)) := by
    intro l
    induction l with
    | nil => intro ws t acc width prev bit _ h; simp at h
    | cons a l ih =>
      intro ws t acc width prev bit held hl
      obtain ⟨w9, w12⟩ := x4_width_le ws.length
      have done : ∀ s : Codes × Table × Array ℤ × ℤ × Option ℤ, s.2.2.1 = acc → (∀ d, X4Stream ws d ((x4_stream input.toList).drop bit) ↔ d = []) →
          (k s = .ok out ↔ (out.size : ℤ) = expected ∧ ∃ d, out.toList = acc.toList ++ d ∧ X4Stream ws d ((x4_stream input.toList).drop bit)) := by
        rintro ⟨s1, s2, s3, s4⟩ rfl hd
        simp only [hd, ← hk, exists_eq_right, List.append_nil, Int.ofNat_eq_natCast, Array.toList_inj]
        split_ifs with c
        · constructor
          · intro e; cases e; exact ⟨c, rfl⟩
          · rintro ⟨-, rfl⟩; rfl
        · constructor
          · intro e; cases e
          · rintro ⟨e, rfl⟩; exact absurd e c
      rw [List.forIn_cons]
      have hs : ((x4_stream input.toList).drop bit).length = 8 * input.size - bit := by rw [List.length_drop, x4_stream_length, Array.length_toList]
      by_cases short : 8 * (input.size : ℤ) < bit + (x4_width ws.length : ℤ)
      · have r := x4_read_none (α := α) (⟨input, bit⟩ : Codes) (x4_width ws.length) (by omega) short
        have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, prev) = .ok (.done (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, prev)) := by
          rw [← hf]; simp only [held.width, r]
        rw [st]
        exact done _ rfl fun d => x4_lzw_short (by rw [hs]; omega)
      obtain ⟨v, hv, hb⟩ := x4_bits_of (((x4_stream input.toList).drop bit).take (x4_width ws.length))
      have hlen : (((x4_stream input.toList).drop bit).take (x4_width ws.length)).length = x4_width ws.length := by
        rw [List.length_take, hs]; omega
      rw [hlen] at hv hb
      have hsplit : (x4_stream input.toList).drop bit = x4_bits (x4_width ws.length) v ++ (x4_stream input.toList).drop (bit + x4_width ws.length) := by
        rw [← hb, ← List.drop_drop, List.take_append_drop]
      have r := x4_read (α := α) (⟨input, bit⟩ : Codes) (x4_width ws.length) v _ (by simp) (by omega) bytes hv (by simpa using hsplit) (by simp only; omega)
      have inv := fun d => x4_lzw_iff (data := d) (bits := (x4_stream input.toList).drop (bit + x4_width ws.length)) hv
      rw [← hsplit] at inv
      have hl' : ((x4_stream input.toList).drop (bit + x4_width ws.length)).length < 9 * l.length := by
        rw [hsplit, List.length_append, x4_bits_length, List.length_cons] at hl; omega
      by_cases c6 : v = 256
      · subst c6
        have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, prev) =
            .ok (.yield (({ bytes := input, bit := ((bit + x4_width ws.length : ℕ) : ℤ) } : Codes), { t with next := 258 }, acc, 9, none)) := by
          rw [← hf]; simp only [held.width, r, CLEAR, FIRST]; simp
        rw [st]
        refine (ih [] { t with next := 258 } acc 9 none _ ?_ hl').trans ?_
        · refine ⟨⟨held.ok.s1, held.ok.s2, held.ok.s3, held.ok.s4, le_refl _, by simp, held.ok.root, fun c h0 h1 => ?_⟩, by simp, by simp [x4_width], Or.inl ⟨rfl, rfl⟩, ?_⟩
          · simp only at h1; omega
          · rintro c w (⟨h, rfl⟩ | ⟨k, u, v, -, -, h, -⟩)
            · exact .root _ (by omega) (by omega)
            · simp at h
        · refine and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ => ?_
          rw [inv]
          constructor
          · exact fun h => Or.inl ⟨rfl, h⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨w, d', h, -⟩)
            · exact h
            · omega
            · exact absurd rfl (x4_stands_lt h).2.2.1
      by_cases c7 : v = 257
      · subst c7
        have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, prev) =
            .ok (.done (({ bytes := input, bit := ((bit + x4_width ws.length : ℕ) : ℤ) } : Codes), t, acc, width, prev)) := by
          rw [← hf]; simp only [held.width, r, CLEAR, END]; simp
        rw [st]
        refine done _ rfl fun d => ?_
        rw [inv]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨w, d', h, -⟩)
          · omega
          · exact h
          · exact absurd rfl (x4_stands_lt h).2.2.2
        · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
      have inv' : ∀ d, X4Stream ws d ((x4_stream input.toList).drop bit) ↔ ∃ w d', x4_stands (ws ++ [w]) v w ∧ d = w ++ d' ∧
          X4Stream (ws ++ [w]) d' ((x4_stream input.toList).drop (bit + x4_width ws.length)) := by
        intro d
        rw [inv]
        exact ⟨fun h => (h.resolve_left fun h => c6 h.1).resolve_left fun h => c7 h.1, fun h => Or.inr (Or.inr h)⟩
      have next : ∀ (w : List ℤ) (t' : Table) (acc' : Array ℤ) (width' : ℤ) (prev' : Option ℤ), x4_stands (ws ++ [w]) v w →
          (∀ w', x4_stands (ws ++ [w']) v w' → w' = w) → X4Held (ws ++ [w]) t' width' prev' → acc'.toList = acc.toList ++ w →
          ((forIn l (({ bytes := input, bit := ((bit + x4_width ws.length : ℕ) : ℤ) } : Codes), t', acc', width', prev') f >>= k) = .ok out ↔
            (out.size : ℤ) = expected ∧ ∃ d, out.toList = acc.toList ++ d ∧ X4Stream ws d ((x4_stream input.toList).drop bit)) := by
        intro w t' acc' width' prev' h1 h2 h3 h4
        rw [ih _ _ _ _ _ _ h3 hl', h4]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨d, e, h⟩; exact ⟨w ++ d, by rw [e, List.append_assoc], (inv' _).mpr ⟨w, d, h1, rfl, h⟩⟩
        · rintro ⟨d, e, h⟩
          obtain ⟨w', d', g1, rfl, g2⟩ := (inv' _).mp h
          obtain rfl := h2 _ g1
          exact ⟨d', by rw [e, List.append_assoc], g2⟩
      have z6 : ¬ (v : ℤ) = 256 := by omega
      have z7 : ¬ (v : ℤ) = 257 := by omega
      have pb : ((bit + x4_width ws.length : ℕ) : ℤ) = (bit : ℤ) + x4_width ws.length := by push_cast; rfl
      rcases held.prev with ⟨rfl, rfl⟩ | ⟨ws', p, pc, -, rfl, -⟩
      · by_cases small : v < 256
        · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, none) =
              .ok (.yield (({ bytes := input, bit := ((bit + x4_width ([] : List (List ℤ)).length : ℕ) : ℤ) } : Codes), t, acc.push v, width, some (v : ℤ))) := by
            rw [← hf]; simp only [held.width, r, CLEAR, END, if_neg z6, if_neg z7, pb]
            rw [if_pos (by omega)]; rfl
          rw [st]
          refine next [(v : ℤ)] _ _ _ _ ((x4_stands_nil _ _).mpr ⟨small, rfl⟩) ?_ ?_ (by simp)
          · intro w' h
            rcases (x4_stands_nil _ _).mp h with ⟨-, h⟩
            exact h
          · refine ⟨held.ok, held.next, held.width, Or.inr ⟨[], _, _, rfl, rfl, .root _ (by omega) (by omega)⟩, ?_⟩
            intro c w h
            rcases h with ⟨h, rfl⟩ | ⟨k, u, v, -, -, -, h, -⟩
            · exact .root _ (by omega) (by omega)
            · simp at h
        · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, none) = .error () := by
            rw [← hf]; simp only [held.width, r, CLEAR, END, if_neg z6, if_neg z7, pb]
            rw [if_neg (by omega)]; rfl
          rw [st]
          refine iff_of_false (by intro h; cases h) ?_
          rintro ⟨-, d, -, h⟩
          obtain ⟨w, d', g1, -, -⟩ := (inv' _).mp h
          rcases (x4_stands_nil _ _).mp g1 with ⟨h, -⟩
          exact small h
      · rcases x4_step (α := α) held c6 c7 with ⟨bad, no⟩ | ⟨good, w, h1, h2, h3⟩
        · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, some pc) = .error () := by
            rw [← hf]; simp only [held.width, r, CLEAR, END, TABLE, if_neg z6, if_neg z7, pb, decide_eq_true_eq]
            rw [if_pos bad]; rfl
          rw [st]
          refine iff_of_false (by intro h; cases h) ?_
          rintro ⟨-, d, -, h⟩
          obtain ⟨w, d', g1, -, -⟩ := (inv' _).mp h
          exact no _ g1
        · obtain ⟨h4, h5⟩ := h3 _ rfl
          have big : ∀ acc' : Array ℤ, acc'.toList = acc.toList ++ w → (acc'.size : ℤ) > expected →
              ¬ ((out.size : ℤ) = expected ∧ ∃ d, out.toList = acc.toList ++ d ∧ X4Stream ws d ((x4_stream input.toList).drop bit)) := by
            rintro acc' e1 e2 ⟨e3, d, e4, h⟩
            obtain ⟨w', d', g1, rfl, -⟩ := (inv' _).mp h
            obtain rfl := h2 _ g1
            have a1 := congrArg List.length e1
            have a2 := congrArg List.length e4
            simp only [List.length_append, Array.length_toList] at a1 a2
            omega
          by_cases room : t.next < 4096
          · obtain ⟨h6, h7⟩ := h4 room
            have em := x4_emit (α := α) h7 h6.ok acc
            by_cases excess : ((Table.emit (α := α) (Table.add (α := α) t pc (Rs.idx t.first (if (v : ℤ) < t.next then (v : ℤ) else pc))) v acc).size : ℤ) > expected
            · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, some pc) = .error () := by
                rw [← hf]; simp only [held.width, r, CLEAR, END, TABLE, if_neg z6, if_neg z7, pb, decide_eq_true_eq]
                rw [if_neg good, if_pos room]
                simp only [Int.ofNat_eq_natCast, if_pos excess]
                split_ifs <;> rfl
              rw [st]
              exact iff_of_false (by intro h; cases h) (big _ em excess)
            · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, some pc) =
                  .ok (.yield (({ bytes := input, bit := ((bit + x4_width ws.length : ℕ) : ℤ) } : Codes), Table.add (α := α) t pc (Rs.idx t.first (if (v : ℤ) < t.next then (v : ℤ) else pc)),
                    Table.emit (α := α) (Table.add (α := α) t pc (Rs.idx t.first (if (v : ℤ) < t.next then (v : ℤ) else pc))) v acc,
                    (if (Table.add (α := α) t pc (Rs.idx t.first (if (v : ℤ) < t.next then (v : ℤ) else pc))).next + 1 ≥ Rs.shl 1 width ∧ width < 12 then width + 1 else width), some (v : ℤ))) := by
                rw [← hf]; simp only [held.width, r, CLEAR, END, TABLE, if_neg z6, if_neg z7, pb, decide_eq_true_eq]
                rw [if_neg good, if_pos room]
                simp only [Int.ofNat_eq_natCast, if_neg excess]
                split_ifs <;> rfl
              rw [st]
              exact next w _ _ _ _ h1 h2 h6 em
          · obtain ⟨h6, h7⟩ := h5 room
            have em := x4_emit (α := α) h7 h6.ok acc
            by_cases excess : ((Table.emit (α := α) t v acc).size : ℤ) > expected
            · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, some pc) = .error () := by
                rw [← hf]; simp only [held.width, r, CLEAR, END, TABLE, if_neg z6, if_neg z7, pb, decide_eq_true_eq]
                rw [if_neg good, if_neg room]
                simp only [Int.ofNat_eq_natCast, if_pos excess]; rfl
              rw [st]
              exact iff_of_false (by intro h; cases h) (big _ em excess)
            · have st : f a (({ bytes := input, bit := (bit : ℤ) } : Codes), t, acc, width, some pc) =
                  .ok (.yield (({ bytes := input, bit := ((bit + x4_width ws.length : ℕ) : ℤ) } : Codes), t,
                    Table.emit (α := α) t v acc, width, some (v : ℤ))) := by
                rw [← hf]; simp only [held.width, r, CLEAR, END, TABLE, if_neg z6, if_neg z7, pb, decide_eq_true_eq]
                rw [if_neg good, if_neg room]
                simp only [Int.ofNat_eq_natCast, if_neg excess]
              rw [st]
              exact next w _ _ _ _ h1 h2 h6 em
  obtain ⟨n1, n2⟩ := x4_new (α := α)
  have := key (List.range' 0 Rs.loopFuel) [] (Table.new (α := α)) #[] 9 none 0 ⟨n1, by rw [n2]; simp, by simp [x4_width], Or.inl ⟨rfl, rfl⟩, by
      rintro c w (⟨h, rfl⟩ | ⟨k, u, v, -, -, h, -⟩)
      · exact .root _ (by omega) (by omega)
      · simp at h⟩ (by
      rw [List.drop_zero, x4_stream_length, Array.length_toList, List.length_range']; simp only [Rs.loopFuel]; omega)
  simpa using this

theorem x4_bytes_of (n : ℕ) (bits : List Bool) (h : bits.length = 8 * n) :
    ∃ l : List ℤ, l.length = n ∧ (∀ b ∈ l, 0 ≤ b ∧ b ≤ 255) ∧ x4_stream l = bits := by
  induction n generalizing bits with
  | zero => exact ⟨[], rfl, by simp, (List.length_eq_zero_iff.mp (by simpa using h)).symm⟩
  | succ n ih =>
    obtain ⟨v, h1, h2⟩ := x4_bits_of (bits.take 8)
    have e : (bits.take 8).length = 8 := by rw [List.length_take]; omega
    rw [e] at h1 h2
    obtain ⟨l, g1, g2, g3⟩ := ih (bits.drop 8) (by rw [List.length_drop]; omega)
    refine ⟨(v : ℤ) :: l, by simp [g1], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · norm_num at h1; omega
      · exact g2 b hb
    · have : x4_stream ((v : ℤ) :: l) = x4_bits 8 v ++ x4_stream l := by simp [x4_stream]
      rw [this, g3, ← h2, List.take_append_drop]

/-- Every text of bytes has an LZW stream, and `decode` gives the text back from it: nothing in the format is out of reach of the reader. -/
theorem x4_every_text (data : Array ℤ) (bytes : ∀ b ∈ data.toList, 0 ≤ b ∧ b ≤ 255) (small : data.size ≤ 600000) :
    ∃ input : Array ℤ, (∀ b ∈ input.toList, 0 ≤ b ∧ b ≤ 255) ∧ X4Stream [] data.toList (x4_stream input.toList) ∧
      decode (α := α) input data.size = .ok data := by
  have key : ∀ (l : List ℤ) (ws : List (List ℤ)), (∀ b ∈ l, 0 ≤ b ∧ b ≤ 255) → ∃ bits : List Bool, bits.length ≤ 12 * l.length + 12 ∧
      ∀ pad, X4Stream ws l (bits ++ pad) := by
    intro l
    induction l with
    | nil => exact fun ws _ => ⟨x4_bits (x4_width ws.length) 257, by rw [x4_bits_length]; have := x4_width_le ws.length; simp; omega, fun pad => .stop _ _⟩
    | cons a l ih =>
      intro ws hb
      obtain ⟨bits, h1, h2⟩ := ih (ws ++ [[a]]) fun b h => hb b (List.mem_cons_of_mem _ h)
      have ha := hb a (by simp)
      refine ⟨x4_bits (x4_width ws.length) a.toNat ++ bits, ?_, fun pad => ?_⟩
      · rw [List.length_append, x4_bits_length, List.length_cons]; have := x4_width_le ws.length; omega
      · rw [List.append_assoc]
        exact .word ws [a] _ l _ (Or.inl ⟨by omega, by rw [Int.toNat_of_nonneg ha.1]⟩) (h2 pad)
  obtain ⟨bits, h1, h2⟩ := key data.toList [] bytes
  have dl : data.toList.length = data.size := Array.length_toList
  obtain ⟨l, g1, g2, g3⟩ := x4_bytes_of ((bits.length + 7) / 8) (bits ++ List.replicate (8 * ((bits.length + 7) / 8) - bits.length) false)
    (by rw [List.length_append, List.length_replicate]; omega)
  have st : X4Stream [] data.toList (x4_stream l) := by rw [g3]; exact h2 _
  refine ⟨l.toArray, g2, st, ?_⟩
  have sz : l.toArray.size ≤ 1000000 := by rw [List.size_toArray, g1]; omega
  rw [x4_decode_iff _ _ _ g2 sz]
  exact ⟨rfl, st⟩

end ProjModel.X4Lzw
