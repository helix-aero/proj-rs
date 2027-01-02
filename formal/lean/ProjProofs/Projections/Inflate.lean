import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate`: the bits of the stream -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.inflate

open LotC

/-- The bytes not read yet, as one number: the first byte has the lowest weight (RFC 1951, section 3.1.1). -/
def ahead (l : List ℤ) : ℤ := l.foldr (fun b r => b + 256 * r) 0

/-- What is left to read: the bits of the accumulator, then the bytes. -/
def Bits.left (s : Bits) : ℤ := s.acc + 2 ^ s.bits.toNat * ahead (s.data.toList.drop s.pos.toNat)

/-- The number of bits left. -/
def Bits.count (s : Bits) : ℤ := s.bits + 8 * ((s.data.size : ℤ) - s.pos)

/-- What `new` makes and `pull` keeps. -/
structure Bits.Ok (s : Bits) : Prop where
  pos0 : 0 ≤ s.pos
  pos1 : s.pos ≤ s.data.size
  bits0 : 0 ≤ s.bits
  acc0 : 0 ≤ s.acc
  acc1 : s.acc < 2 ^ s.bits.toNat
  bytes : ∀ b ∈ s.data, 0 ≤ b ∧ b < 256

theorem Bits.new_ok (data : Array ℤ) (h : ∀ b ∈ data, 0 ≤ b ∧ b < 256) : Bits.Ok (Bits.new (α := ℝ) data) :=
  ⟨le_refl _, by simp [Bits.new], le_refl _, le_refl _, by simp [Bits.new], h⟩

theorem or_shl (a b : ℤ) (k : ℕ) (ha : 0 ≤ a) (ha' : a < 2 ^ k) (hb : 0 ≤ b) : Rs.bitOr a (Rs.shl b k) = a + 2 ^ k * b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have hn : n < 2 ^ k := by exact_mod_cast ha'
  unfold Rs.bitOr Rs.shl
  have e : ((m : ℤ) * 2 ^ ((k : ℤ)).toNat).toNat = 2 ^ k * m := by
    rw [show ((m : ℤ) * 2 ^ ((k : ℤ)).toNat) = ((2 ^ k * m : ℕ) : ℤ) by push_cast; rw [Int.toNat_natCast]; ring]; rfl
  have := Nat.two_pow_add_eq_or_of_lt hn m
  rw [e, Int.toNat_natCast, Nat.or_comm, ← this, Int.ofNat_eq_natCast]
  push_cast; ring

theorem bitAnd_pow (x : ℤ) (k : ℕ) (h : 0 ≤ x) : Rs.bitAnd x (2 ^ k - 1) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.bitAnd
  have : ((2 : ℤ) ^ k - 1).toNat = 2 ^ k - 1 := by
    rw [show (2 : ℤ) ^ k - 1 = ((2 ^ k - 1 : ℕ) : ℤ) by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl]; rfl
  rw [this, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- `pull(n)` takes the `n` lowest bits of what is left, and leaves the others: nothing is lost or read twice. It refuses only when fewer
than `n` bits are left. -/
theorem Bits.pull_spec (s : Bits) (n : ℤ) (h : s.Ok) (n0 : 0 ≤ n) (n1 : n ≤ 32) :
    if n ≤ s.count then
      (Bits.pull (α := ℝ) s n).1 = some (s.left % 2 ^ n.toNat) ∧ (Bits.pull (α := ℝ) s n).2.left = s.left / 2 ^ n.toNat ∧
        (Bits.pull (α := ℝ) s n).2.count = s.count - n ∧ (Bits.pull (α := ℝ) s n).2.Ok
    else (Bits.pull (α := ℝ) s n).1 = none := by
  unfold Bits.pull
  simp only [id_bind]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : (r.1 = none ∧ n ≤ r.2.bits ∧ r.2.Ok ∧ r.2.left = s.left ∧ r.2.count = s.count) ∨ ((∃ t, r.1 = some (none, t)) ∧ s.count < n) := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _ (fun r : Option (Option ℤ × Bits) × Bits => r.1 = none ∧ r.2.Ok ∧ r.2.left = s.left ∧ r.2.count = s.count)
      (fun r => (r.1 = none ∧ n ≤ r.2.bits ∧ r.2.Ok ∧ r.2.left = s.left ∧ r.2.count = s.count) ∨ ((∃ t, r.1 = some (none, t)) ∧ s.count < n))
      (fun r => (32 - r.2.bits).toNat) ⟨rfl, h, rfl, rfl⟩ (by have := h.bits0; simp only [Rs.loopFuel]; omega) ?_
    rintro - ⟨o, q⟩ ⟨h1, ok, h2, h3⟩
    simp only at h1 ok h2 h3
    subst h1
    by_cases c : q.bits < n
    swap
    · left
      exact ⟨_, by simp only [c, not_false_eq_true, if_true]; rfl, Or.inl ⟨rfl, not_lt.mp c, ok, h2, h3⟩⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok
    by_cases d : q.pos < q.data.size
    · right
      have hd : q.pos.toNat < q.data.size := by omega
      have g : Rs.getO q.data q.pos = some (q.data[q.pos.toNat]) := by unfold Rs.getO; exact Array.getElem?_eq_getElem hd
      obtain ⟨b0, b1⟩ := o6 _ (Array.getElem_mem hd)
      obtain ⟨b, hb⟩ : ∃ b, b = q.data[q.pos.toNat] := ⟨_, rfl⟩
      rw [← hb] at g b0 b1
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le o3
      rw [hk, Int.toNat_natCast] at o5
      have e8 : (q.bits + 8).toNat = k + 8 := by omega
      have new := or_shl q.acc b k o4 o5 b0
      have p8 : (2 : ℤ) ^ (k + 8) = 2 ^ k * 256 := by rw [pow_add]; norm_num
      have pk : (0 : ℤ) < 2 ^ k := by positivity
      refine ⟨_, by simp only [c, not_true, if_false, g]; rfl, ⟨rfl, ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_, ?_, o6⟩, ?_, ?_⟩, by simp only; omega⟩
      · simp only [hk, new]; positivity
      · simp only [e8]; rw [hk, new, p8]; nlinarith
      · rw [← h2]
        simp only [Bits.left, e8]
        have e1 : (q.pos + 1).toNat = q.pos.toNat + 1 := by omega
        have dr : q.data.toList.drop q.pos.toNat = b :: q.data.toList.drop (q.pos.toNat + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hd), hb]; rfl
        rw [e1, dr, hk, new, p8, Int.toNat_natCast]
        simp only [ahead, List.foldr_cons]
        ring
      · rw [← h3]; simp only [Bits.count]; ring
    · left
      have g : Rs.getO q.data q.pos = none := by unfold Rs.getO; exact Array.getElem?_eq_none (by omega)
      refine ⟨_, by simp only [c, not_true, if_false, g]; rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
      rw [← h3]; simp only [Bits.count]; omega
  rcases key with ⟨h1, h2, ok, h3, h4⟩ | ⟨⟨t, h1⟩, h2⟩
  · simp only [h1, id_run, id_pure]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ok
    have hc : n ≤ s.count := by rw [← h4]; simp only [Bits.count]; omega
    rw [if_pos hc, ← h3, ← h4]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le n0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le o3
    have mk : m ≤ k := by omega
    have pm : (0 : ℤ) < 2 ^ m := by positivity
    have split : (2 : ℤ) ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add]; congr 1; omega
    have mask : (if n = 32 then (2 : ℤ) ^ 32 - 1 else Rs.shl 1 n - 1) = 2 ^ m - 1 := by
      split_ifs with c
      · have : m = 32 := by omega
        rw [this]
      · unfold Rs.shl; rw [hm, Int.toNat_natCast, one_mul]
    rw [mask, bitAnd_pow _ _ o4, hm, Int.toNat_natCast]
    simp only [Bits.left, hk, Int.toNat_natCast, Rs.shr]
    have sub : ((k : ℤ) - (m : ℤ)).toNat = k - m := by omega
    refine ⟨?_, ?_, by simp only [Bits.count, hk]; ring, ⟨o1, o2, by simp only; omega, Int.ediv_nonneg o4 pm.le, ?_, o6⟩⟩
    · rw [split, mul_assoc, Int.add_mul_emod_self_left]
    · rw [sub, split, mul_assoc, Int.add_mul_ediv_left _ _ pm.ne']
    · simp only [sub]
      rw [Int.ediv_lt_iff_lt_mul pm, mul_comm, ← split]
      rwa [hk, Int.toNat_natCast] at o5
  · rw [if_neg (by omega), h1]; rfl

end ProjModel.Gen.projections.models.inflate
