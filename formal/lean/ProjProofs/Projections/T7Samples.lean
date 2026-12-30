import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import Mathlib.Tactic

/-! # The bytes of a TIFF sample, read in the byte order of the file -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Samples

open ProjModel Gen.projections.gridshift.geotiff.samples Gen.projections.tiff_codec

variable {α : Type} [Num α]

private theorem t7_leInt_leBytes (k : ℕ) (n : ℤ) : Rs.leInt (Rs.leBytes k n).toArray = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [Rs.leBytes, Rs.leInt, Int.emod_one]
  | succ k ih =>
    have h : Rs.leInt (Rs.leBytes (k + 1) n).toArray = n % 256 + 256 * Rs.leInt (Rs.leBytes k (n / 256)).toArray := by
      simp [Rs.leBytes, Rs.leInt]
    rw [h, ih, pow_succ, mul_comm ((256 : ℤ) ^ k), Int.emod_def n, Int.emod_def (n / 256), Int.emod_def n (256 * 256 ^ k),
      Int.ediv_ediv_of_nonneg (by norm_num)]
    ring

private theorem t7_leBytes_length (k : ℕ) (n : ℤ) : (Rs.leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Rs.leBytes, ih]

private theorem t7_wrapI (b : ℕ) (n : ℤ) (h1 : -2 ^ b ≤ n) (h2 : n < 2 ^ b) : Rs.wrapI (b + 1) (n % 2 ^ (b + 1)) = n := by
  have p : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
  unfold Rs.wrapI
  dsimp only
  rw [Int.emod_emod_of_dvd _ dvd_rfl, Nat.add_sub_cancel]
  rcases lt_or_ge n 0 with h | h
  · have e : n % 2 ^ (b + 1) = n + 2 ^ (b + 1) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e, if_pos (by omega)]
    ring
  · rw [Int.emod_eq_of_lt h (by omega), if_neg (by omega)]

/-- A sample is refused exactly when its piece has not the number of bytes of its type. Otherwise it is the number that the bytes write with the least significant one first, after the
bytes are turned round for a file in the big order; a signed type takes that number modulo its width, and a floating point one is the number with these bits. -/
theorem t7_from_piece (piece : Array Int) (order : ByteOrder) :
    let n := Rs.leInt (if order = .Big then piece.reverse else piece)
    u16_from_piece (α := α) piece order = (if piece.size = 2 then some n else none) ∧
      i16_from_piece (α := α) piece order = (if piece.size = 2 then some (Rs.wrapI 16 n) else none) ∧
      u32_from_piece (α := α) piece order = (if piece.size = 4 then some n else none) ∧
      i32_from_piece (α := α) piece order = (if piece.size = 4 then some (Rs.wrapI 32 n) else none) ∧
      f32_from_piece (α := α) piece order = (if piece.size = 4 then some (Num.ofBits32 n) else none) ∧
      f64_from_piece (α := α) piece order = (if piece.size = 8 then some (Num.ofBits n) else none) := by
  have e (k : ℕ) : (Int.ofNat piece.size ≠ (k : ℤ)) ↔ ¬ piece.size = k := not_congr Int.ofNat_inj
  have e2 := e 2
  have e4 := e 4
  have e8 := e 8
  push_cast at e2 e4 e8
  dsimp only
  unfold u16_from_piece i16_from_piece u32_from_piece i32_from_piece f32_from_piece f64_from_piece
  simp only [e2, e4, e8, ite_not]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases order <;> split <;> rfl

/-- A number that a file writes in a type is the number read back, in the two byte orders: the 16 and 32 bits of an unsigned or a signed integer, and the bits of an `f32` or an `f64`. -/
theorem t7_round_trip (n : ℤ) :
    let le (k : ℕ) := (Rs.leBytes k n).toArray
    (0 ≤ n → n < 2 ^ 16 → u16_from_piece (α := α) (le 2) .Little = some n ∧ u16_from_piece (α := α) (le 2).reverse .Big = some n) ∧
      (-2 ^ 15 ≤ n → n < 2 ^ 15 → i16_from_piece (α := α) (le 2) .Little = some n ∧ i16_from_piece (α := α) (le 2).reverse .Big = some n) ∧
      (0 ≤ n → n < 2 ^ 32 → u32_from_piece (α := α) (le 4) .Little = some n ∧ u32_from_piece (α := α) (le 4).reverse .Big = some n) ∧
      (-2 ^ 31 ≤ n → n < 2 ^ 31 → i32_from_piece (α := α) (le 4) .Little = some n ∧ i32_from_piece (α := α) (le 4).reverse .Big = some n) ∧
      (0 ≤ n → n < 2 ^ 32 → f32_from_piece (α := α) (le 4) .Little = some (Num.ofBits32 n) ∧ f32_from_piece (α := α) (le 4).reverse .Big = some (Num.ofBits32 n)) ∧
      (0 ≤ n → n < 2 ^ 64 → f64_from_piece (α := α) (le 8) .Little = some (Num.ofBits n) ∧ f64_from_piece (α := α) (le 8).reverse .Big = some (Num.ofBits n)) := by
  dsimp only
  have sz (k : ℕ) : (Rs.leBytes k n).toArray.size = k := t7_leBytes_length k n
  have rz (k : ℕ) : (Rs.leBytes k n).toArray.reverse.size = k := by rw [Array.size_reverse, sz]
  have p2 : (256 : ℤ) ^ 2 = 2 ^ (15 + 1) := by norm_num
  have p4 : (256 : ℤ) ^ 4 = 2 ^ (31 + 1) := by norm_num
  have p8 : (256 : ℤ) ^ 8 = 2 ^ 64 := by norm_num
  have l (k : ℕ) := t7_from_piece (α := α) (Rs.leBytes k n).toArray .Little
  have b (k : ℕ) := t7_from_piece (α := α) (Rs.leBytes k n).toArray.reverse .Big
  simp only [sz, rz, Array.reverse_reverse, reduceCtorEq, if_true, if_false, t7_leInt_leBytes] at l b
  have l2 := l 2
  have b2 := b 2
  have l4 := l 4
  have b4 := b 4
  have l8 := l 8
  have b8 := b 8
  simp only [if_true, p2, p4, p8] at l2 b2 l4 b4 l8 b8
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · rw [l2.1, b2.1, Int.emod_eq_of_lt h0 h1]; exact ⟨rfl, rfl⟩
  · rw [l2.2.1, b2.2.1, t7_wrapI 15 n h0 h1]; exact ⟨rfl, rfl⟩
  · rw [l4.2.2.1, b4.2.2.1, Int.emod_eq_of_lt h0 h1]; exact ⟨rfl, rfl⟩
  · rw [l4.2.2.2.1, b4.2.2.2.1, t7_wrapI 31 n h0 h1]; exact ⟨rfl, rfl⟩
  · rw [l4.2.2.2.2.1, b4.2.2.2.2.1, Int.emod_eq_of_lt h0 h1]; exact ⟨rfl, rfl⟩
  · rw [l8.2.2.2.2.2, b8.2.2.2.2.2, Int.emod_eq_of_lt h0 h1]; exact ⟨rfl, rfl⟩

/-- The sample of a piece is the one its type reads, and an error exactly when the type refuses the piece: for the six types, when the number of bytes is not theirs. -/
theorem t7_word {T : Type} [Inhabited T] (read : Array Int → ByteOrder → Option T) (piece : Array Int) (order : ByteOrder) :
    (∀ v, word (α := α) read piece order = .ok v ↔ read piece order = some v) ∧
      (word (α := α) read piece order = .error () ↔ read piece order = none) ∧
      (word (α := α) (u16_from_piece (α := α)) piece order = .error () ↔ piece.size ≠ 2) ∧
      (word (α := α) (i16_from_piece (α := α)) piece order = .error () ↔ piece.size ≠ 2) ∧
      (word (α := α) (u32_from_piece (α := α)) piece order = .error () ↔ piece.size ≠ 4) ∧
      (word (α := α) (i32_from_piece (α := α)) piece order = .error () ↔ piece.size ≠ 4) ∧
      ((word (α := α) (f32_from_piece (α := α)) piece order).toOption = none ↔ piece.size ≠ 4) ∧
      ((word (α := α) (f64_from_piece (α := α)) piece order).toOption = none ↔ piece.size ≠ 8) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t7_from_piece (α := α) piece order
  unfold word
  rw [h1, h2, h3, h4, h5, h6]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases read piece order <;> simp [Rs.okOr]
  · cases read piece order <;> simp [Rs.okOr]
  all_goals split <;> simp_all [Rs.okOr, Except.toOption]

end ProjModel.T7Samples
