import ProjProofs.LemmasC
import ProjModel.Gen.projections.tiff_codec.lzw
import ProjModel.Gen.projections.tiff_codec.packbits
import ProjModel.Gen.projections.tiff_codec.predictor

/-! # `tiff_codec`: LZW, PackBits and predictors -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.tiff_codec

open LotC

/-- An LZW stream that decodes gives exactly the bytes that the chunk asks for. -/
theorem lzw.decode_size (input out : Array ℤ) (expected : ℤ) (h : lzw.decode (α := ℝ) input expected = .ok out) : (out.size : ℤ) = expected := by
  unfold lzw.decode at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  simp only [except_pure, except_throw] at h
  split_ifs at h with c
  cases h; exact c

namespace packbits

/-- One packet of a PackBits stream. -/
inductive Packet where
  | lit (bytes : List Int)
  | run (byte : Int) (count : Nat)
  | nop

namespace Packet

/-- The bytes of a packet in the stream (TIFF 6.0, section 9). -/
def code : Packet → List Int
  | lit bytes => ((bytes.length : Int) - 1) :: bytes
  | run byte count => [257 - (count : Int), byte]
  | nop => [128]

/-- What a packet stands for. -/
def text : Packet → List Int
  | lit bytes => bytes
  | run byte count => List.replicate count byte
  | nop => []

/-- The sizes that the format has. -/
def Ok : Packet → Prop
  | lit bytes => 1 ≤ bytes.length ∧ bytes.length ≤ 128
  | run _ count => 2 ≤ count ∧ count ≤ 128
  | nop => True

end Packet

theorem okOr_eq {β : Type} (x : Option β) (r : β) (h : Rs.okOr x () = .ok r) : x = some r := by
  cases x with
  | none => cases h
  | some v => cases h; rfl

/-- A stream that decodes gives exactly the bytes that the chunk asks for, never more, whatever the stream holds. -/
theorem decode_size (input out : Array ℤ) (expected : ℤ) (h0 : 0 ≤ expected) (hs : input.size < 1000000)
    (hb : ∀ b ∈ input, 0 ≤ b ∧ b ≤ 255) (h : decode (α := ℝ) input expected = .ok out) : (out.size : ℤ) = expected := by
  unfold decode at h
  simp only [except_throw, except_pure] at h
  obtain ⟨r, h1, h2⟩ := bind_eq_ok h
  cases h2
  refine while_inv_e Rs.loopFuel _ r _ (fun s : Array ℤ × ℤ => (s.1.size : ℤ) ≤ expected ∧ 0 ≤ s.2)
    (fun s => (s.1.size : ℤ) = expected) (fun s => input.size - s.2.toNat) ⟨by simpa using h0, le_refl _⟩ (by simpa [Rs.loopFuel] using hs) ?_ h1
  rintro - ⟨o, k⟩ t ⟨hle, hk⟩ ht
  simp only at hle hk ht ⊢
  by_cases c : Int.ofNat o.size < expected
  swap
  · rw [if_pos c] at ht; cases ht
    simp only [Int.ofNat_eq_natCast] at c ⊢; omega
  rw [if_neg (not_not.mpr c)] at ht
  simp only [Int.ofNat_eq_natCast] at c ht
  obtain ⟨hd, g1, ht⟩ := bind_eq_ok ht
  have g1 := okOr_eq _ _ g1
  unfold Rs.getO at g1
  obtain ⟨g2, g3⟩ := Array.getElem?_eq_some_iff.mp g1
  have g4 := hb hd (g3 ▸ Array.getElem_mem g2)
  by_cases c1 : 0 ≤ hd ∧ hd ≤ 127
  · rw [if_pos c1] at ht
    obtain ⟨lit, g5, ht⟩ := bind_eq_ok ht
    have g5 := okOr_eq _ _ g5
    split_ifs at g5 with c2
    cases g5; cases ht
    simp only [Rs.slice, Rs.imin, Array.size_append, Array.size_extract]
    refine ⟨⟨?_, by omega⟩, by omega⟩
    push_cast; omega
  · rw [if_neg c1] at ht
    split at ht
    · cases ht; exact ⟨⟨hle, by simp only; omega⟩, by simp only; omega⟩
    · obtain ⟨b, g5, ht⟩ := bind_eq_ok ht
      cases ht
      simp only [Rs.slice, Rs.imin, Array.size_append, Array.size_extract, Array.size_replicate]
      refine ⟨⟨?_, by omega⟩, by omega⟩
      push_cast; omega

/-- `decode` undoes every PackBits encoder: whatever way the bytes were cut into packets, and whatever follows them
in the stream. -/
theorem decode_encode (packets : List Packet) (rest : List ℤ) (ok : ∀ p ∈ packets, p.Ok) (hs : (packets.flatMap Packet.code).length < 1000000) :
    decode (α := ℝ) (packets.flatMap Packet.code ++ rest).toArray (packets.flatMap Packet.text).length =
      .ok (packets.flatMap Packet.text).toArray := by
  unfold decode
  simp only [except_throw, except_pure]
  refine while_ok_bind Rs.loopFuel _ _ _ _
    (fun s : Array ℤ × ℤ => ∃ a b, packets = a ++ b ∧ s.1 = (a.flatMap Packet.text).toArray ∧ s.2 = (a.flatMap Packet.code).length)
    (fun s => s.1 = (packets.flatMap Packet.text).toArray)
    (fun s => ((packets.flatMap Packet.code).length - s.2.toNat)) ⟨[], packets, rfl, rfl, rfl⟩ ?_ (fun s h => by rw [h]) ?_
  · simpa [Rs.loopFuel] using hs
  · rintro - ⟨o, k⟩ ⟨a, b, e, h1, h2⟩
    simp only at h1 h2 ⊢
    subst h1 h2
    by_cases c : Int.ofNat ((a.flatMap Packet.text).toArray).size < ((packets.flatMap Packet.text).length : ℤ)
    swap
    · left
      refine ⟨_, by rw [if_pos c], ?_⟩
      have : b.flatMap Packet.text = [] := by
        rw [e, List.flatMap_append, List.length_append] at c
        simp only [List.size_toArray, Int.ofNat_eq_natCast] at c
        exact List.length_eq_zero_iff.mp (by omega)
      simp [e, this]
    · right
      rw [if_neg (not_not.mpr c)]
      cases b with
      | nil => simp [e] at c
      | cons q b =>
        have hq := ok q (by simp [e])
        subst e
        have at' (n : ℕ) (hn : n < q.code.length) (z : ℤ) (hz : z = ((a.flatMap Packet.code).length : ℤ) + n) :
            Rs.getO ((a ++ q :: b).flatMap Packet.code ++ rest).toArray z = some (q.code[n]) := by
          subst hz
          unfold Rs.getO
          rw [show (((a.flatMap Packet.code).length : ℤ) + n).toNat = (a.flatMap Packet.code).length + n by omega]
          simp [List.getElem?_append, hn]
        have fin (o' : Array ℤ) (k' : ℤ) (h1 : o' = ((a ++ [q]).flatMap Packet.text).toArray) (h2 : k' = ((a ++ [q]).flatMap Packet.code).length) :
            (∃ a_1 b_1, a ++ q :: b = a_1 ++ b_1 ∧ (o', k').1 = (a_1.flatMap Packet.text).toArray ∧ (o', k').2 = (a_1.flatMap Packet.code).length) ∧
            ((a ++ q :: b).flatMap Packet.code).length - k'.toNat < ((a ++ q :: b).flatMap Packet.code).length - ((a.flatMap Packet.code).length : ℤ).toNat := by
          refine ⟨⟨a ++ [q], b, by simp, h1, h2⟩, ?_⟩
          have : 0 < q.code.length := by cases q <;> simp [Packet.code]
          subst h2
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, Int.toNat_natCast, List.append_nil]
          omega
        cases q with
        | nop =>
          rw [at' 0 (by simp [Packet.code]) _ (by simp)]
          refine ⟨_, rfl, fin _ _ (by simp [Packet.text]) (by simp [Packet.code])⟩
        | run byte count =>
          obtain ⟨q1, q2⟩ := hq
          rw [at' 0 (by simp [Packet.code]) _ (by simp), at' 1 (by simp [Packet.code]) _ (by simp)]
          simp only [Packet.code, List.getElem_cons_zero, List.getElem_cons_succ, Rs.okOr, except_bind_ok]
          rw [if_neg (by omega)]
          split
          · omega
          · refine ⟨_, rfl, fin _ _ ?_ (by
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, Packet.code, List.length_cons, List.append_nil, List.length_nil]
              push_cast; ring)⟩
            have room : ((a.flatMap Packet.text).length : ℤ) + count ≤ ((a ++ Packet.run byte count :: b).flatMap Packet.text).length := by
              simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Packet.text, List.length_replicate]; omega
            simp only [List.size_toArray, Int.ofNat_eq_natCast, Rs.imin, Rs.slice]
            rw [min_eq_left (by omega), show ((((a.flatMap Packet.text).length : ℤ) + (257 - (257 - (count : ℤ)))).toNat = (a.flatMap Packet.text).length + count) by omega]
            apply Array.toList_inj.mp
            simp [Packet.text]
        | lit bytes =>
          obtain ⟨q1, q2⟩ := hq
          have room : ((a.flatMap Packet.text).length : ℤ) + bytes.length ≤ ((a ++ Packet.lit bytes :: b).flatMap Packet.text).length := by
            simp only [List.flatMap_append, List.flatMap_cons, List.length_append, Packet.text]; omega
          have all : ((a ++ Packet.lit bytes :: b).flatMap Packet.code ++ rest) =
              (a.flatMap Packet.code ++ [(bytes.length : ℤ) - 1]) ++ (bytes ++ (b.flatMap Packet.code ++ rest)) := by
            simp [Packet.code]
          rw [at' 0 (by simp [Packet.code]) _ (by simp), all]
          simp only [Packet.code, List.getElem_cons_zero, List.getElem_cons_succ, Rs.okOr, except_bind_ok]
          rw [if_pos (by omega), if_pos ⟨by omega, by simp only [List.size_toArray, List.length_append, List.length_singleton, Int.ofNat_eq_natCast]; push_cast; omega⟩]
          refine ⟨_, rfl, fin _ _ ?_ (by
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, Packet.code, List.length_cons, List.append_nil]
            push_cast; ring)⟩
          simp only [List.size_toArray, Int.ofNat_eq_natCast, Rs.imin, Rs.slice]
          rw [min_eq_left (by omega), show (((a.flatMap Packet.code).length : ℤ) + 1).toNat = (a.flatMap Packet.code ++ [(bytes.length : ℤ) - 1]).length by rw [List.length_append, List.length_singleton]; omega,
            show (((a.flatMap Packet.code).length : ℤ) + 1 + ((bytes.length : ℤ) - 1 + 1)).toNat = (a.flatMap Packet.code ++ [(bytes.length : ℤ) - 1]).length + bytes.length by rw [List.length_append, List.length_singleton]; omega]
          apply Array.toList_inj.mp
          simp [Packet.text, List.extract_eq_take_drop, -List.append_assoc, List.drop_left, List.take_left]

end packbits

namespace predictor

theorem ext_idx (a b : Array ℤ) (h : a.size = b.size) (e : ∀ j : ℤ, 0 ≤ j → j < a.size → Rs.idx a j = Rs.idx b j) : a = b := by
  apply Array.ext h
  intro i h1 h2
  have := e i (by omega) (by omega)
  rw [idx_eq _ _ (by simpa using h1), idx_eq _ _ (by simpa using h2)] at this
  simpa using this

/-- The byte of the plane order that holds the byte `b` of a word, most significant first in the stream. -/
def planeOf (size b : ℤ) (order : ByteOrder) : ℤ := match order with | .Little => size - 1 - b | .Big => b

/-- `undo_float` undoes the floating point predictor of TIFF (technical note 3): `planes` holds the bytes of `orig`
sorted by weight, and `row` the differences of `planes` at `stride` bytes. -/
theorem undo_float_encode (orig planes row : Array ℤ) (stride size words : ℤ) (order : ByteOrder)
    (hs : 0 < size) (hw : 0 ≤ words) (h1 : (orig.size : ℤ) = words * size) (h2 : planes.size = orig.size) (h3 : row.size = orig.size)
    (st0 : 1 ≤ stride) (st1 : stride ≤ orig.size) (bytes : ∀ j : ℤ, 0 ≤ j → j < orig.size → 0 ≤ Rs.idx planes j ∧ Rs.idx planes j < 256)
    (sorted : ∀ i b : ℤ, 0 ≤ i → i < words → 0 ≤ b → b < size → Rs.idx planes (planeOf size b order * words + i) = Rs.idx orig (i * size + b))
    (first : ∀ j : ℤ, 0 ≤ j → j < stride → Rs.idx row j = Rs.idx planes j)
    (diff : ∀ j : ℤ, stride ≤ j → j < orig.size → Rs.idx row j = (Rs.idx planes j - Rs.idx planes (j - stride)) % 256) :
    undo_float (α := ℝ) row stride size order = .ok orig := by
  unfold undo_float
  simp only [except_throw, except_pure]
  have hdiv : Int.tdiv (Int.ofNat row.size) size = words := by
    rw [h3, Int.ofNat_eq_natCast, h1]; exact Int.mul_tdiv_cancel _ (by omega)
  rw [if_neg (by
    have : Int.emod (words * size) size = 0 := Int.mul_emod_left _ _
    rw [h3, Int.ofNat_eq_natCast, h1, this]
    simp [hs.ne'])]
  refine range_ok_bind stride _ (by rw [h3]; exact st1) row _ _ orig
    (fun i s => s.size = orig.size ∧ (∀ j : ℤ, 0 ≤ j → j < i → Rs.idx s j = Rs.idx planes j) ∧ (∀ j : ℤ, i ≤ j → j < orig.size → Rs.idx s j = Rs.idx row j))
    ⟨h3, first, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro s ⟨a1, a2, -⟩
    have : s = planes := ext_idx _ _ (by omega) (fun j j0 j1 => a2 j j0 (by rw [h3]; simp only [Int.ofNat_eq_natCast]; omega))
    subst this
    rw [show Int.tdiv (Int.ofNat s.size) size = words by rw [a1, ← h3]; exact hdiv]
    refine range_ok_bind 0 words hw s _ _ orig
      (fun i t => t.size = orig.size ∧ ∀ i' b : ℤ, 0 ≤ i' → i' < i → 0 ≤ b → b < size → Rs.idx t (i' * size + b) = Rs.idx orig (i' * size + b))
      ⟨a1, fun _ _ _ _ => by omega⟩ ?_ ?_
    · rintro t ⟨b1, b2⟩
      congr 1
      refine ext_idx _ _ b1 (fun j j0 j1 => ?_)
      have e := Int.ediv_mul_add_emod j size
      have := b2 (j / size) (j % size) (Int.ediv_nonneg j0 hs.le) (by rw [Int.ediv_lt_iff_lt_mul hs]; omega) (Int.emod_nonneg _ hs.ne') (Int.emod_lt_of_pos _ hs)
      rwa [e] at this
    · rintro i t i0 i1 ⟨b1, b2⟩
      refine range_ok_step 0 size hs.le t _ _ _
        (fun b t => t.size = orig.size ∧ (∀ i' b : ℤ, 0 ≤ i' → i' < i → 0 ≤ b → b < size → Rs.idx t (i' * size + b) = Rs.idx orig (i' * size + b)) ∧
          ∀ b' : ℤ, 0 ≤ b' → b' < b → Rs.idx t (i * size + b') = Rs.idx orig (i * size + b')) ⟨b1, b2, fun _ _ _ => by omega⟩ ?_ ?_
      · rintro t ⟨c1, c2, c3⟩
        refine ⟨_, rfl, c1, fun i' b i0' i1' h0 h1 => ?_⟩
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp i1') with h | rfl
        · exact c2 i' b i0' h h0 h1
        · exact c3 b h0 h1
      · rintro b t j0 j1 ⟨c1, c2, c3⟩
        have p0 : 0 ≤ i * size := mul_nonneg i0 hs.le
        have p1 : i * size + size ≤ words * size := by nlinarith
        refine ⟨_, rfl, by simpa using c1, fun i' b' i0' i1' h0 h1 => ?_, fun b' h0 h1 => ?_⟩
        · have q0 : 0 ≤ i' * size := mul_nonneg i0' hs.le
          have q1 : i' * size + size ≤ i * size := by nlinarith
          rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega)]
          exact c2 i' b' i0' i1' h0 h1
        · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega)]
          split_ifs with e
          · obtain rfl : b = b' := by omega
            exact sorted i b i0 i1 j0 j1
          · exact c3 b' h0 (by omega)
  · rintro i s i0 i1 ⟨a1, a2, a3⟩
    rw [h3, Int.ofNat_eq_natCast] at i1
    refine ⟨_, rfl, by simpa using a1, ?_, ?_⟩
    · intro j j0 j1
      rw [idx_setIdx _ _ _ _ (by omega) j0 (by omega)]
      split_ifs with e
      · subst e
        rw [a3 i (le_refl _) i1, a2 (i - stride) (by omega) (by omega), diff i i0 i1]
        have := bytes i (by omega) i1
        simp only [Rs.wrapU]
        norm_num
        omega
      · exact a2 j j0 (by omega)
    · intro j j0 j1
      rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega)]
      exact a3 j (by omega) j1

theorem bitAnd_pow (x : ℤ) (k : ℕ) (h : 0 ≤ x) : Rs.bitAnd x (2 ^ k - 1) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold Rs.bitAnd
  have : ((2 : ℤ) ^ k - 1).toNat = 2 ^ k - 1 := by
    rw [show (2 : ℤ) ^ k - 1 = ((2 ^ k - 1 : ℕ) : ℤ) by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl]; rfl
  rw [this, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem shl_or (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 256) : Rs.bitOr (Rs.shl a 8) b = a * 256 + b := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  unfold Rs.bitOr Rs.shl
  have e : ((n : ℤ) * 2 ^ (8 : ℤ).toNat).toNat = 2 ^ 8 * n := by
    rw [show ((n : ℤ) * 2 ^ (8 : ℤ).toNat) = ((2 ^ 8 * n : ℕ) : ℤ) by push_cast; ring_nf]; rfl
  have := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := m) (by omega) n
  rw [e, Int.toNat_natCast, ← this, Int.ofNat_eq_natCast]
  push_cast; ring

theorem word2 (a b : ℤ) (order : ByteOrder) (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256) :
    word (α := ℝ) #[a, b] order = match order with | .Little => b * 256 + a | .Big => a * 256 + b := by
  have z (x : ℤ) (h : 0 ≤ x ∧ x < 256) : Rs.bitOr (Rs.shl 0 8) x = x := by rw [shl_or 0 x (le_refl _) h.1 h.2]; ring
  cases order <;> simp [word, z a ha, z b hb, shl_or _ _ ha.1 hb.1 hb.2, shl_or _ _ hb.1 ha.1 ha.2]

theorem word4 (a b c d : ℤ) (order : ByteOrder) (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256) (hc : 0 ≤ c ∧ c < 256) (hd : 0 ≤ d ∧ d < 256) :
    word (α := ℝ) #[a, b, c, d] order = match order with
      | .Little => ((d * 256 + c) * 256 + b) * 256 + a | .Big => ((a * 256 + b) * 256 + c) * 256 + d := by
  have z (x : ℤ) (h : 0 ≤ x ∧ x < 256) : Rs.bitOr (Rs.shl 0 8) x = x := by rw [shl_or 0 x (le_refl _) h.1 h.2]; ring
  cases order
  · simp only [word, List.reverse_toArray, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_toArray', List.foldl_cons, List.foldl_nil, z d hd]
    rw [shl_or _ _ hd.1 hc.1 hc.2, shl_or _ _ (by omega) hb.1 hb.2, shl_or _ _ (by omega) ha.1 ha.2]
  · simp only [word, List.foldl_toArray', List.foldl_cons, List.foldl_nil, z a ha]
    rw [shl_or _ _ ha.1 hb.1 hb.2, shl_or _ _ (by omega) hc.1 hc.2, shl_or _ _ (by omega) hd.1 hd.2]

theorem byteAt (v k : ℤ) (hv : 0 ≤ v) : Rs.bitAnd (Rs.shr v k) 255 = v / 2 ^ k.toNat % 256 := by
  have := bitAnd_pow (Rs.shr v k) 8 (Int.ediv_nonneg hv (by positivity))
  norm_num at this
  rw [this]; rfl

theorem byte_ok (y : ℤ) : (if 0 ≤ y % 256 ∧ y % 256 ≤ 2 ^ 8 - 1 then (Except.ok (y % 256) : Except Unit ℤ) else Except.error ()).toOption.getD default = y % 256 := by
  rw [if_pos ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos y (b := 256) (by norm_num); omega⟩]; rfl

theorem put2 (p q v : ℤ) (hv : 0 ≤ v) (order : ByteOrder) :
    put (α := ℝ) #[p, q] v order = match order with | .Little => #[v % 256, v / 256 % 256] | .Big => #[v / 256 % 256, v % 256] := by
  have r : Rs.rangeI 0 2 = #[0, 1] := by rw [rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]; rfl
  cases order <;> simp only [put, byteAt v _ hv, byte_ok, List.size_toArray, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, zero_add, Nat.cast_zero, Nat.reduceAdd, Nat.cast_ofNat] <;>
    (norm_num [r]; simp [Rs.setIdx, Id.run]; rfl)

theorem put4 (p q r s v : ℤ) (hv : 0 ≤ v) (order : ByteOrder) :
    put (α := ℝ) #[p, q, r, s] v order = match order with
      | .Little => #[v % 256, v / 256 % 256, v / 65536 % 256, v / 16777216 % 256] | .Big => #[v / 16777216 % 256, v / 65536 % 256, v / 256 % 256, v % 256] := by
  cases order <;> simp only [put, byteAt v _ hv, byte_ok, List.size_toArray, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, zero_add, Nat.cast_zero, Nat.reduceAdd, Nat.cast_ofNat] <;>
    (norm_num [range4]; simp [Rs.setIdx, Id.run]; rfl)

theorem two (x : Array ℤ) (h : x.size = 2) : ∃ a b, x = #[a, b] := by
  obtain ⟨l⟩ := x
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem four (x : Array ℤ) (h : x.size = 4) : ∃ a b c d, x = #[a, b, c, d] := by
  obtain ⟨l⟩ := x
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- `put` writes the word that `word` read. -/
theorem put_word (x s : Array ℤ) (order : ByteOrder) (hx : x.size = 2 ∨ x.size = 4) (hs : s.size = x.size)
    (bytes : ∀ b ∈ x, 0 ≤ b ∧ b < 256) : put (α := ℝ) s (word (α := ℝ) x order) order = x := by
  rcases hx with h | h
  · obtain ⟨a, b, rfl⟩ := two x h
    obtain ⟨p, q, rfl⟩ := two s (by omega)
    have ha := bytes a (by simp)
    have hb := bytes b (by simp)
    rw [word2 a b order ha hb]
    cases order <;> simp only <;> rw [put2 _ _ _ (by omega)] <;> simp only <;> congr 3 <;> omega
  · obtain ⟨a, b, c, d, rfl⟩ := four x h
    obtain ⟨p, q, r, t, rfl⟩ := four s (by omega)
    have ha := bytes a (by simp)
    have hb := bytes b (by simp)
    have hc := bytes c (by simp)
    have hd := bytes d (by simp)
    rw [word4 a b c d order ha hb hc hd]
    cases order <;> simp only <;> rw [put4 _ _ _ _ _ (by omega)] <;> simp only [Array.mk.injEq, List.cons.injEq, and_true] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem word_range (x : Array ℤ) (order : ByteOrder) (hx : x.size = 2 ∨ x.size = 4) (bytes : ∀ b ∈ x, 0 ≤ b ∧ b < 256) :
    0 ≤ word (α := ℝ) x order ∧ word (α := ℝ) x order < 2 ^ (8 * x.size) := by
  rcases hx with h | h
  · obtain ⟨a, b, rfl⟩ := two x h
    have ha := bytes a (by simp)
    have hb := bytes b (by simp)
    rw [word2 a b order ha hb]
    cases order <;> norm_num <;> omega
  · obtain ⟨a, b, c, d, rfl⟩ := four x h
    have ha := bytes a (by simp)
    have hb := bytes b (by simp)
    have hc := bytes c (by simp)
    have hd := bytes d (by simp)
    rw [word4 a b c d order ha hb hc hd]
    cases order <;> norm_num <;> omega

/-- The bytes of the word `i` of a row. -/
noncomputable def cell (s : Array ℤ) (size i : ℤ) : Array ℤ := s.extract (i * size).toNat (i * size + size).toNat

theorem slice_cell (s : Array ℤ) (size i : ℤ) (h0 : 0 ≤ i * size) (hs : 0 ≤ size) :
    Rs.slice (Rs.slice s (i * size) (Int.ofNat s.size)) 0 size = cell s size i := by
  unfold Rs.slice cell
  apply Array.ext
  · simp; omega
  · intro j h1 h2
    simp

theorem blit_get (s t : Array ℤ) (k : ℤ) (h0 : 0 ≤ k) (h1 : k + t.size ≤ s.size) (j : ℕ) :
    (Rs.blit s k (Rs.blit (Rs.slice s k (Int.ofNat s.size)) 0 t))[j]? = if k ≤ j ∧ (j : ℤ) < k + t.size then t[j - k.toNat]? else s[j]? := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h1 : n + t.size ≤ s.size := by exact_mod_cast h1
  simp only [Rs.blit, Rs.slice, Int.toNat_natCast, Int.ofNat_eq_natCast, Array.getElem?_append, Array.size_append, Array.size_extract, Array.getElem?_extract, Int.toNat_zero]
  norm_num
  split_ifs <;> first
    | omega
    | rfl
    | (congr 1; omega)
    | (rw [Array.getElem?_eq_none (by omega)])

theorem blit_size (s t : Array ℤ) (k : ℤ) (h0 : 0 ≤ k) (h1 : k + t.size ≤ s.size) :
    (Rs.blit s k (Rs.blit (Rs.slice s k (Int.ofNat s.size)) 0 t)).size = s.size := by
  simp only [Rs.blit, Rs.slice, Array.size_append, Array.size_extract, Int.ofNat_eq_natCast]
  omega

theorem cell_get (s : Array ℤ) (size i : ℤ) (h0 : 0 ≤ i * size) (hs : 0 ≤ size) (j : ℕ) :
    (cell s size i)[j]? = if (j : ℤ) < size then s[(i * size).toNat + j]? else none := by
  unfold cell
  rw [Array.getElem?_extract]
  split_ifs <;> first | rfl | omega | (rw [Array.getElem?_eq_none (by omega)])

theorem cell_blit (s t : Array ℤ) (size i i' : ℤ) (hs : 0 < size) (h0 : 0 ≤ i) (h1 : i * size + size ≤ s.size) (ht : t.size = size) (h2 : 0 ≤ i') :
    cell (Rs.blit s (i * size) (Rs.blit (Rs.slice s (i * size) (Int.ofNat s.size)) 0 t)) size i' = if i' = i then t else cell s size i' := by
  have p0 : 0 ≤ i * size := mul_nonneg h0 hs.le
  have p1 : 0 ≤ i' * size := mul_nonneg h2 hs.le
  apply Array.ext_getElem?
  intro j
  rw [cell_get _ _ _ p1 hs.le, blit_get _ _ _ p0 (by omega)]
  by_cases e : i' = i
  · subst e
    simp only [if_true]
    split_ifs with a b b
    · congr 1; omega
    · omega
    · rw [Array.getElem?_eq_none (by omega)]
  · rw [if_neg e, cell_get _ _ _ p1 hs.le]
    split_ifs with a _
    · exfalso
      rcases lt_or_gt_of_ne e with h | h
      · have : i' * size + size ≤ i * size := by nlinarith
        omega
      · have : i * size + size ≤ i' * size := by nlinarith
        omega
    · rfl
    · rfl

theorem cells_eq (a b : Array ℤ) (size words : ℤ) (hs : 0 < size) (ha : (a.size : ℤ) = words * size) (h : a.size = b.size)
    (e : ∀ i : ℤ, 0 ≤ i → i < words → cell a size i = cell b size i) : a = b := by
  apply Array.ext_getElem?
  intro j
  by_cases c : j < a.size
  swap
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  have d := Int.ediv_mul_add_emod (j : ℤ) size
  have m0 := Int.emod_nonneg (j : ℤ) hs.ne'
  have m1 := Int.emod_lt_of_pos (j : ℤ) hs
  have q0 : 0 ≤ (j : ℤ) / size := Int.ediv_nonneg (by omega) hs.le
  have := e ((j : ℤ) / size) q0 (by rw [Int.ediv_lt_iff_lt_mul hs]; omega)
  have p0 : 0 ≤ (j : ℤ) / size * size := mul_nonneg q0 hs.le
  have := congrArg (fun x : Array ℤ => x[((j : ℤ) % size).toNat]?) this
  simp only [cell_get _ _ _ p0 hs.le] at this
  rw [if_pos (by omega), if_pos (by omega)] at this
  rwa [show ((j : ℤ) / size * size).toNat + ((j : ℤ) % size).toNat = j by omega] at this

/-- `undo_horizontal` undoes the horizontal differencing of TIFF (predictor 2) on samples of 16 or 32 bits: `row`
holds the differences, modulo the size of a sample, of the samples of `orig` at `stride` samples. -/
theorem undo_horizontal_encode (orig row : Array ℤ) (stride size words : ℤ) (order : ByteOrder) (hsize : size = 2 ∨ size = 4)
    (h1 : (orig.size : ℤ) = words * size) (h3 : row.size = orig.size) (st0 : 1 ≤ stride) (st1 : stride ≤ words)
    (bytes : ∀ b ∈ orig, 0 ≤ b ∧ b < 256)
    (first : ∀ i : ℤ, 0 ≤ i → i < stride → cell row size i = cell orig size i)
    (diff : ∀ i : ℤ, stride ≤ i → i < words → word (α := ℝ) (cell row size i) order =
      (word (α := ℝ) (cell orig size i) order - word (α := ℝ) (cell orig size (i - stride)) order) % 2 ^ (8 * size).toNat) :
    undo_horizontal (α := ℝ) row stride size order = .ok orig := by
  have hs : 0 < size := by omega
  have csize (s : Array ℤ) (i : ℤ) (h : s.size = orig.size) (h0 : 0 ≤ i) (hi : i < words) : ((cell s size i).size : ℤ) = size := by
    have : 0 ≤ i * size := mul_nonneg h0 hs.le
    have : i * size + size ≤ words * size := by nlinarith
    unfold cell; rw [Array.size_extract]; omega
  have cbytes (i : ℤ) : ∀ b ∈ cell orig size i, 0 ≤ b ∧ b < 256 := fun b hb => bytes b (by
    unfold cell at hb
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hb
    rw [Array.getElem_extract]; exact Array.getElem_mem _)
  unfold undo_horizontal
  simp only [except_throw, except_pure]
  have hdiv : Int.tdiv (Int.ofNat row.size) size = words := by
    rw [h3, Int.ofNat_eq_natCast, h1]; exact Int.mul_tdiv_cancel _ (by omega)
  have hmod : Int.emod (Int.ofNat row.size) size = 0 := by
    rw [h3, Int.ofNat_eq_natCast, h1]; exact Int.mul_emod_left _ _
  rw [if_neg (by rw [hmod]; simp [hsize]), hdiv]
  refine range_ok_bind stride words st1 row _ _ orig
    (fun i s => s.size = orig.size ∧ (∀ j : ℤ, 0 ≤ j → j < i → cell s size j = cell orig size j) ∧ (∀ j : ℤ, i ≤ j → j < words → cell s size j = cell row size j))
    ⟨h3, first, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro s ⟨a1, a2, -⟩
    rw [cells_eq s orig size words hs (by omega) a1 a2]
  · rintro i s i0 i1 ⟨a1, a2, a3⟩
    have p0 : 0 ≤ i * size := mul_nonneg (by omega) hs.le
    have p1 : i * size + size ≤ words * size := by nlinarith
    have p2 : 0 ≤ (i - stride) * size := mul_nonneg (by omega) hs.le
    simp only [slice_cell s size _ p0 hs.le, slice_cell s size _ p2 hs.le]
    rw [a3 i (le_refl _) i1, a2 (i - stride) (by omega) (by omega), diff i i0 i1]
    have c1 := csize orig i rfl (by omega) i1
    have c2 := csize orig (i - stride) rfl (by omega) (by omega)
    have c3 := csize row i h3 (by omega) i1
    have w1 := word_range (cell orig size i) order (by omega) (cbytes i)
    have w2 := word_range (cell orig size (i - stride)) order (by omega) (cbytes _)
    have sum : Rs.bitAnd (Rs.wrapU 32 ((word (α := ℝ) (cell orig size i) order - word (α := ℝ) (cell orig size (i - stride)) order) % 2 ^ (8 * size).toNat +
        word (α := ℝ) (cell orig size (i - stride)) order)) (if size = 4 then 2 ^ 32 - 1 else Rs.shl 1 (8 * size) - 1) = word (α := ℝ) (cell orig size i) order := by
      have n1 : (cell orig size i).size = size.toNat := by omega
      rw [n1] at w1
      rcases hsize with rfl | rfl
      · have := bitAnd_pow (Rs.wrapU 32 ((word (α := ℝ) (cell orig 2 i) order - word (α := ℝ) (cell orig 2 (i - stride)) order) % 2 ^ ((8 : ℤ) * 2).toNat +
          word (α := ℝ) (cell orig 2 (i - stride)) order)) 16 (Int.emod_nonneg _ (by norm_num))
        rw [if_neg (by norm_num), show Rs.shl 1 (8 * 2) - 1 = 2 ^ 16 - 1 by rfl, this]
        unfold Rs.wrapU
        norm_num at w1 ⊢
        omega
      · have := bitAnd_pow (Rs.wrapU 32 ((word (α := ℝ) (cell orig 4 i) order - word (α := ℝ) (cell orig 4 (i - stride)) order) % 2 ^ ((8 : ℤ) * 4).toNat +
          word (α := ℝ) (cell orig 4 (i - stride)) order)) 32 (Int.emod_nonneg _ (by norm_num))
        rw [if_pos rfl, this]
        unfold Rs.wrapU
        norm_num at w1 ⊢
        omega
    rw [sum, put_word _ _ order (by omega) (by omega) (cbytes i)]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [blit_size _ _ _ p0 (by omega)]; exact a1
    · intro j j0 j1
      rw [cell_blit _ _ _ _ _ hs (by omega) (by omega) c1 j0]
      split_ifs with e
      · rw [e]
      · exact a2 j j0 (by omega)
    · intro j j0 j1
      rw [cell_blit _ _ _ _ _ hs (by omega) (by omega) c1 (by omega), if_neg (by omega)]
      exact a3 j (by omega) j1

end predictor
end ProjModel.Gen.projections.tiff_codec
