import ProjProofs.Projections.Inflate

/-! # `inflate`: the Huffman codes and the header -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.models.inflate

open LotC

/-- The first `n` bits of the stream `v`, the first one the heaviest: a Huffman code (RFC 1951, section 3.1.1). -/
def n7_code (v : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * n7_code v n + v / 2 ^ n % 2

/-- The smallest code of `n` bits (RFC 1951, section 3.2.2). -/
def n7_first (count : Array ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * (n7_first count n + if n = 0 then 0 else Rs.idx count n)

/-- The number of codes shorter than `n` bits. -/
def n7_before (count : Array ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => n7_before count n + if n = 0 then 0 else Rs.idx count n

theorem n7_or_bit (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 2) : Rs.bitOr (2 * a) b = 2 * a + b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  unfold Rs.bitOr
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := m) (by omega) n
  rw [show (2 * (n : ℤ)).toNat = 2 ^ 1 * n by omega, Int.toNat_natCast, ← this, Int.ofNat_eq_natCast]
  push_cast; ring

theorem n7_code_nonneg (v : ℤ) (n : ℕ) : 0 ≤ n7_code v n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => have : 0 ≤ v / 2 ^ n % 2 := Int.emod_nonneg _ (by norm_num); simp only [n7_code]; omega

/-- `decode` reads the canonical Huffman code of RFC 1951, section 3.2.2: the shortest run of `l` bits, `l` from 1 to 15, whose value,
the first bit the heaviest, is below the first code of `l` bits plus the number of codes of `l` bits; the symbol is the one of that rank,
and exactly `l` bits are taken. -/
theorem n7_decode (s : Bits) (h : Huff) (ok : s.Ok) (hc : ∀ l : ℕ, 1 ≤ l → l ≤ 15 → 0 ≤ Rs.idx h.count l ∧ Rs.idx h.count l < 2 ^ 16) (sym : ℤ)
    (hs : (Bits.decode (α := ℝ) s h).1 = some sym) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 15 ∧ (l : ℤ) ≤ s.count ∧ (Bits.decode (α := ℝ) s h).2.Ok ∧ (Bits.decode (α := ℝ) s h).2.left = s.left / 2 ^ l ∧
      (Bits.decode (α := ℝ) s h).2.count = s.count - l ∧ n7_first h.count l ≤ n7_code s.left l ∧
      n7_code s.left l < n7_first h.count l + Rs.idx h.count l ∧
      Rs.getO h.symbol (n7_before h.count l + (n7_code s.left l - n7_first h.count l)) = some sym ∧
      ∀ k : ℕ, 1 ≤ k → k < l → n7_first h.count k + Rs.idx h.count k ≤ n7_code s.left k := by
  revert hs
  unfold Bits.decode
  simp only [id_bind, MAX_BITS]
  generalize hr : Id.run (forIn (Rs.rangeI 1 (15 + 1)) (none, s, (0 : ℤ), (0 : ℤ), (0 : ℤ)) _) = r
  let Q : Option (Option ℤ × Bits) × Bits × ℤ × ℤ × ℤ → Prop := fun r => (r.1 = none) ∨ ∃ out q, r.1 = some (out, q) ∧ (out = some sym → ∃ l : ℕ, 1 ≤ l ∧ l ≤ 15 ∧ (l : ℤ) ≤ s.count ∧ q.Ok ∧ q.left = s.left / 2 ^ l ∧
      q.count = s.count - l ∧ n7_first h.count l ≤ n7_code s.left l ∧
      n7_code s.left l < n7_first h.count l + Rs.idx h.count l ∧
      Rs.getO h.symbol (n7_before h.count l + (n7_code s.left l - n7_first h.count l)) = some sym ∧
      ∀ k : ℕ, 1 ≤ k → k < l → n7_first h.count k + Rs.idx h.count k ≤ n7_code s.left k)
  have key : Q r := by
    rw [← hr]
    refine range_inv 1 (15 + 1) (by norm_num) _ _ (fun i (q : Option (Option ℤ × Bits) × Bits × ℤ × ℤ × ℤ) => q.1 = none ∧ ∃ n : ℕ, i = n + 1 ∧ q.2.1.Ok ∧
        q.2.1.left = s.left / 2 ^ n ∧ q.2.1.count = s.count - n ∧ q.2.2.1 = 2 * n7_code s.left n ∧ q.2.2.2.1 = n7_first h.count (n + 1) ∧
        q.2.2.2.2 = n7_before h.count (n + 1) ∧ (∀ k : ℕ, 1 ≤ k → k ≤ n → n7_first h.count k + Rs.idx h.count k ≤ n7_code s.left k)) Q
      ⟨rfl, 0, by norm_num, ok, by simp, by simp, rfl, by simp [n7_first], by simp [n7_before], fun k a b => by omega⟩ (fun q hq => Or.inl hq.1) ?_
    clear hr
    rintro i ⟨o, q, code, first, index⟩ i0 i1 ⟨-, n, rfl, qo, q1, q2, e1, e2, e3, e4⟩
    simp only at qo q1 q2 e1 e2 e3
    have hb := Bits.pull_spec q 1 qo (by norm_num) (by norm_num)
    have cn := hc (n + 1) (by omega) (by omega)
    push_cast at cn
    split_ifs at hb with av
    swap
    · left
      exact ⟨_, by simp only [hb]; rfl, Or.inr ⟨_, _, rfl, fun e => by cases e⟩⟩
    obtain ⟨p1, p2, p3, p4⟩ := hb
    have b0 : 0 ≤ q.left % 2 := Int.emod_nonneg _ (by norm_num)
    have b1 : q.left % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have t1 : (2 : ℤ) ^ (1 : ℤ).toNat = 2 := by norm_num
    rw [t1] at p1 p2
    have cc : Rs.bitOr code (q.left % 2) = n7_code s.left (n + 1) := by
      rw [e1, n7_or_bit _ _ (n7_code_nonneg _ _) b0 b1, q1]; rfl
    have low : n7_first h.count (n + 1) ≤ n7_code s.left (n + 1) := by
      have d0 : 0 ≤ s.left / 2 ^ n % 2 := Int.emod_nonneg _ (by norm_num)
      simp only [n7_first, n7_code]
      by_cases z : n = 0
      · subst z; simp only [n7_first, n7_code]; simp at d0 ⊢; omega
      · have := e4 n (by omega) (le_refl _); rw [if_neg z]; omega
    have left2 : (Bits.pull (α := ℝ) q 1).2.left = s.left / 2 ^ (n + 1) := by
      rw [p2, q1, pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]
    simp only [p1, cc, e2]
    by_cases hit : n7_code s.left (n + 1) < n7_first h.count (n + 1) + Rs.idx h.count (n + 1)
    · left
      rw [if_pos hit, if_pos ⟨by omega, by omega⟩]
      refine ⟨_, rfl, Or.inr ⟨_, _, rfl, fun e => ⟨n + 1, by omega, by omega, ?_, p4, left2, ?_, low, by push_cast; exact hit, by rw [← e3]; exact e, fun k k1 k2 => e4 k k1 (by omega)⟩⟩⟩
      · push_cast; omega
      · rw [p3, q2]; push_cast; ring
    · right
      rw [if_neg hit, if_pos ⟨by omega, by omega⟩]
      refine ⟨_, rfl, rfl, n + 1, by push_cast; ring, p4, left2, by rw [p3, q2]; push_cast; ring, ?_, ?_, ?_, ?_⟩
      · simp only [Rs.shl]; norm_num; ring
      · rw [show n7_first h.count (n + 1 + 1) = 2 * (n7_first h.count (n + 1) + if n + 1 = 0 then 0 else Rs.idx h.count ((n + 1 : ℕ) : ℤ)) from rfl, if_neg (Nat.succ_ne_zero n)]
        simp only [Rs.shl]; push_cast; norm_num; ring
      · rw [show n7_before h.count (n + 1 + 1) = n7_before h.count (n + 1) + (if n + 1 = 0 then 0 else Rs.idx h.count ((n + 1 : ℕ) : ℤ)) from rfl, if_neg (Nat.succ_ne_zero n)]
        simp only [e3]; push_cast; rfl
      · intro k k1 k2
        rcases Nat.lt_or_ge n k with g | g
        · have : k = n + 1 := by omega
          subst this; push_cast; omega
        · exact e4 k k1 g
  rcases key with k | ⟨out, q, k, k'⟩
  · simp only [k, id_run, id_pure]; intro e; cases e
  · simp only [k, id_run, id_pure]; exact k'

/-- A zlib stream (RFC 1950) is refused unless its two first bytes are a multiple of 31, name `deflate` and ask for no dictionary; then
the answer is that of `inflate_blocks` on what follows. The checksum at the end is not read. -/
theorem n7_zlib_decode (data out : Array ℤ) (h0 : 0 ≤ Rs.idx data 0) (h1 : 0 ≤ Rs.idx data 1) (h : zlib_decode (α := ℝ) data = some out) :
    6 ≤ data.size ∧ (Rs.idx data 0 * 256 + Rs.idx data 1) % 31 = 0 ∧ Rs.idx data 0 % 16 = 8 ∧ Rs.bitAnd (Rs.idx data 1) 32 = 0 ∧
      inflate_blocks (α := ℝ) (data.extract 2 data.size) = some out := by
  unfold zlib_decode at h
  simp only [id_run, id_pure] at h
  split_ifs at h with c1 c2
  push Not at c2
  obtain ⟨⟨c2, c3⟩, c4⟩ := c2
  rw [Int.tmod_eq_emod_of_nonneg (by omega)] at c2
  have := bitAnd_pow (Rs.idx data 0) 4 h0
  norm_num at this
  rw [this] at c3
  exact ⟨by simpa using c1, c2, c3, c4, h⟩

end ProjModel.Gen.projections.models.inflate
