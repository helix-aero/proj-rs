import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01

/-! # The bytes of an uncompressed tile, as the numbers of the grid -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Samples

open Gen.projections.gridshift.geotiff.samples Gen.projections.tiff_codec

variable {α : Type} [Num α]

/-! ## One sample -/

/-- A sample of each type, from its bytes `a`, `b`, `c`, ... in the order of the file: in the little order the first byte is the lowest, in the big one the last. A signed type with its high bit set is
the number minus 2^16 or 2^32; a float is the number with these bits. -/
theorem u6_from_piece (a b c d e f g h : ℤ) :
    u16_from_piece (α := α) #[a, b] .Little = some (a + 256 * b) ∧ u16_from_piece (α := α) #[a, b] .Big = some (b + 256 * a) ∧
      i16_from_piece (α := α) #[a, b] .Little = some (Rs.wrapI 16 (a + 256 * b)) ∧ i16_from_piece (α := α) #[a, b] .Big = some (Rs.wrapI 16 (b + 256 * a)) ∧
      u32_from_piece (α := α) #[a, b, c, d] .Little = some (a + 256 * (b + 256 * (c + 256 * d))) ∧ u32_from_piece (α := α) #[a, b, c, d] .Big = some (d + 256 * (c + 256 * (b + 256 * a))) ∧
      i32_from_piece (α := α) #[a, b, c, d] .Little = some (Rs.wrapI 32 (a + 256 * (b + 256 * (c + 256 * d)))) ∧
      i32_from_piece (α := α) #[a, b, c, d] .Big = some (Rs.wrapI 32 (d + 256 * (c + 256 * (b + 256 * a)))) ∧
      f32_from_piece (α := α) #[a, b, c, d] .Little = some (Num.ofBits32 (a + 256 * (b + 256 * (c + 256 * d)))) ∧
      f32_from_piece (α := α) #[a, b, c, d] .Big = some (Num.ofBits32 (d + 256 * (c + 256 * (b + 256 * a)))) ∧
      f64_from_piece (α := α) #[a, b, c, d, e, f, g, h] .Little = some (Num.ofBits (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * h)))))))) ∧
      f64_from_piece (α := α) #[a, b, c, d, e, f, g, h] .Big = some (Num.ofBits (h + 256 * (g + 256 * (f + 256 * (e + 256 * (d + 256 * (c + 256 * (b + 256 * a)))))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [u16_from_piece, i16_from_piece, u32_from_piece, i32_from_piece, f32_from_piece, f64_from_piece, Rs.leInt]

theorem u6_wrapI (n : ℤ) : (0 ≤ n → n < 65536 → Rs.wrapI 16 n = if n < 32768 then n else n - 65536) ∧
    (0 ≤ n → n < 4294967296 → Rs.wrapI 32 n = if n < 2147483648 then n else n - 4294967296) := by
  unfold Rs.wrapI
  norm_num only
  constructor <;> intro h0 h1 <;> rw [Int.emod_eq_of_lt h0 h1] <;> split <;> split <;> omega

/-- The six types refuse a piece exactly when it has not their number of bytes: 2 for the integers of 16 bits, 4 for those of 32 bits and `f32`, 8 for `f64`. -/
theorem u6_piece_size (piece : Array ℤ) (order : ByteOrder) :
    ((u16_from_piece (α := α) piece order).isSome = true ↔ piece.size = 2) ∧ ((i16_from_piece (α := α) piece order).isSome = true ↔ piece.size = 2) ∧
      ((u32_from_piece (α := α) piece order).isSome = true ↔ piece.size = 4) ∧ ((i32_from_piece (α := α) piece order).isSome = true ↔ piece.size = 4) ∧
      ((f32_from_piece (α := α) piece order).isSome = true ↔ piece.size = 4) ∧ ((f64_from_piece (α := α) piece order).isSome = true ↔ piece.size = 8) := by
  have e (k : ℕ) : (Int.ofNat piece.size ≠ (k : ℤ)) ↔ ¬ piece.size = k := not_congr Int.ofNat_inj
  have e2 := e 2
  have e4 := e 4
  have e8 := e 8
  push_cast at e2 e4 e8
  unfold u16_from_piece i16_from_piece u32_from_piece i32_from_piece f32_from_piece f64_from_piece
  simp only [e2, e4, e8, ite_not]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split <;> simp_all

/-! ## The samples of a decoded chunk -/

/-- By definition: what the decoder gives in one of the six types becomes 32-bit numbers, one for one and in order: an integer rounded, an `f32` as it is, an `f64` rounded. Any other type is refused,
and nothing else is. On an `f32` image it is what the stand-in gives. -/
theorem u6_to_f32 (integers : Array ℤ) (numbers : Array α) (decoded : Gen.outside.Decoded α) :
    to_f32_written (α := α) (.U16 integers) = .ok (integers.map fun v => Num.toF32 (Num.ofInt v)) ∧
      to_f32_written (α := α) (.I16 integers) = .ok (integers.map fun v => Num.toF32 (Num.ofInt v)) ∧
      to_f32_written (α := α) (.U32 integers) = .ok (integers.map fun v => Num.toF32 (Num.ofInt v)) ∧
      to_f32_written (α := α) (.I32 integers) = .ok (integers.map fun v => Num.toF32 (Num.ofInt v)) ∧
      to_f32_written (.F32 numbers) = .ok numbers ∧ to_f32_written (.F64 numbers) = .ok (numbers.map Num.toF32) ∧
      (to_f32_written decoded = .error () ↔ decoded = .Other) ∧ to_f32_written (.F32 numbers) = to_f32 (.F32 numbers) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  cases decoded <;> simp [to_f32_written]

/-! ## The samples of the bytes of a tile -/

theorem u6_push_list {ε β γ : Type} (f : β → Except ε γ) (l : List β) (out : Array γ) (body : β → Array γ → Except ε (ForInStep (Array γ)))
    (hb : ∀ x ∈ l, ∀ s, body x s = (f x).bind fun v => .ok (.yield (s.push v))) :
    forIn l out body = Except.map (fun r => out ++ r.toArray) (l.mapM f) := by
  induction l generalizing out with
  | nil => simp [Except.map, pure, Except.pure]
  | cons a l ih =>
    rw [List.forIn_cons, hb a (by simp), List.mapM_cons]
    cases f a with
    | error e => rfl
    | ok v =>
      refine (ih (out.push v) fun x hx => hb x (by simp [hx])).trans ?_
      cases l.mapM f with
      | error e => rfl
      | ok r => simp [Except.map, bind, Except.bind, pure, Except.pure]

theorem u6_push_loop {ε β γ : Type} (f : β → Except ε γ) (a : Array β) (body : β → Array γ → Except ε (ForInStep (Array γ)))
    (hb : ∀ x ∈ a, ∀ s, body x s = (f x).bind fun v => .ok (.yield (s.push v))) : (forIn a #[] body >>= fun s => (pure s : Except ε (Array γ))) = a.mapM f := by
  rcases a with ⟨l⟩
  rw [← Array.forIn_toList, u6_push_list f l #[] body (by simpa using hb), List.mapM_toArray]
  cases l.mapM f with
  | error e => rfl
  | ok r => simp [Except.map, bind, Except.bind, pure, Except.pure]

/-- One sample, for the format and the number of bits that the image declares. -/
def u6_sample (format bits : ℤ) (order : ByteOrder) (piece : Array ℤ) : Option α :=
  let n := Rs.leInt (if order = .Big then piece.reverse else piece)
  if format = 1 ∧ bits = 16 then some (Num.toF32 (Num.ofInt n))
  else if format = 2 ∧ bits = 16 then some (Num.toF32 (Num.ofInt (Rs.wrapI 16 n)))
  else if format = 1 ∧ bits = 32 then some (Num.toF32 (Num.ofInt n))
  else if format = 2 ∧ bits = 32 then some (Num.toF32 (Num.ofInt (Rs.wrapI 32 n)))
  else if format = 3 ∧ bits = 32 then some (Num.ofBits32 n)
  else if format = 3 ∧ bits = 64 then some (Num.toF32 (Num.ofBits n))
  else none

theorem u6_chunk_size {β : Type} (a : Array β) (k : ℕ) (p : Array β) (h : p ∈ Rs.chunksA a k) : p.size = k := by
  unfold Rs.chunksA at h
  obtain ⟨i, hi, rfl⟩ := Array.mem_map.1 h
  have hi := Array.mem_range.1 hi
  rw [Int.toNat_natCast] at hi ⊢
  rw [Array.size_extract]
  have : (i + 1) * k ≤ a.size := by
    have := Nat.mul_le_mul_right k (show i + 1 ≤ a.size / k from hi)
    exact this.trans (Nat.div_mul_le_self _ _)
  rw [Nat.min_eq_left this, Nat.succ_mul]; omega

theorem u6_word (piece : Array ℤ) (order : ByteOrder) :
    let n := Rs.leInt (if order = .Big then piece.reverse else piece)
    (piece.size = 2 → word (α := α) (u16_from_piece (α := α)) piece order = .ok n ∧ word (α := α) (i16_from_piece (α := α)) piece order = .ok (Rs.wrapI 16 n)) ∧
      (piece.size = 4 → word (α := α) (u32_from_piece (α := α)) piece order = .ok n ∧ word (α := α) (i32_from_piece (α := α)) piece order = .ok (Rs.wrapI 32 n) ∧
        word (α := α) (f32_from_piece (α := α)) piece order = .ok (Num.ofBits32 n)) ∧
      (piece.size = 8 → word (α := α) (f64_from_piece (α := α)) piece order = .ok (Num.ofBits n)) := by
  dsimp only
  unfold word u16_from_piece i16_from_piece u32_from_piece i32_from_piece f32_from_piece f64_from_piece
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> cases order <;> simp [Rs.okOr]

/-- The samples of the bytes of a tile: refused when a sample has no whole byte or when the bytes are not whole samples; otherwise each piece of the size of a sample is read by `u6_sample`, in order,
the first one that has no type refusing them all. -/
theorem u6_raw_samples (bytes : Array ℤ) (format bits : ℤ) (order : ByteOrder) (h0 : 0 ≤ bits) (h1 : bits < 2 ^ 32) :
    raw_samples_written (α := α) bytes format bits order =
      if bits / 8 = 0 ∨ ¬ (bits / 8) ∣ (bytes.size : ℤ) then .error () else (Rs.chunksA bytes (bits / 8)).mapM fun piece => Rs.okOr (u6_sample format bits order piece) () := by
  have t : Int.tdiv bits 8 = bits / 8 := Int.tdiv_eq_ediv_of_nonneg h0
  unfold raw_samples_written
  rw [t, ite_eq_left (by norm_num only at h1 ⊢; omega)]
  simp only [Except.mapError, bind, Except.bind]
  have dv : (¬ decide (Int.emod (Int.ofNat bytes.size) (bits / 8) = 0) = true) ↔ ¬ (bits / 8) ∣ (bytes.size : ℤ) := by
    rw [decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]; rfl
  simp only [dv]
  split
  · rfl
  · refine u6_push_loop (fun piece => Rs.okOr (u6_sample format bits order piece) ()) _ _ (fun piece hp s => ?_)
    have sz : piece.size = (bits / 8).toNat := u6_chunk_size bytes _ piece (by rw [Int.toNat_of_nonneg (by omega)]; exact hp)
    obtain ⟨w2, w4, w8⟩ := u6_word (α := α) piece order
    split
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [(w2 sz).1]; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [(w2 sz).2]; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [(w4 sz).1]; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [(w4 sz).2.1]; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [(w4 sz).2.2]; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [w8 sz]; rfl
    · next e1 e2 e3 e4 e5 e6 =>
      have none : u6_sample (α := α) format bits order piece = none := by
        unfold u6_sample
        dsimp only
        rw [ite_eq_right (fun c => e1 (by rw [c.1, c.2])), ite_eq_right (fun c => e2 (by rw [c.1, c.2])), ite_eq_right (fun c => e3 (by rw [c.1, c.2])),
          ite_eq_right (fun c => e4 (by rw [c.1, c.2])), ite_eq_right (fun c => e5 (by rw [c.1, c.2])), ite_eq_right (fun c => e6 (by rw [c.1, c.2]))]
      rw [none]; rfl

/-- The six kinds of sample a grid may have. -/
def U6Known (format bits : ℤ) : Prop := (format = 1 ∧ bits = 16) ∨ (format = 2 ∧ bits = 16) ∨ (format = 1 ∧ bits = 32) ∨ (format = 2 ∧ bits = 32) ∨ (format = 3 ∧ bits = 32) ∨ (format = 3 ∧ bits = 64)

theorem u6_sample_known (format bits : ℤ) (order : ByteOrder) (piece : Array ℤ) : (u6_sample (α := α) format bits order piece).isSome = true ↔ U6Known format bits := by
  unfold u6_sample U6Known
  dsimp only
  generalize Rs.leInt (if order = .Big then piece.reverse else piece) = n
  by_cases c1 : format = 1 ∧ bits = 16
  · rw [ite_eq_left c1]; exact ⟨fun _ => .inl c1, fun _ => rfl⟩
  rw [ite_eq_right c1]
  by_cases c2 : format = 2 ∧ bits = 16
  · rw [ite_eq_left c2]; exact ⟨fun _ => .inr (.inl c2), fun _ => rfl⟩
  rw [ite_eq_right c2]
  by_cases c3 : format = 1 ∧ bits = 32
  · rw [ite_eq_left c3]; exact ⟨fun _ => .inr (.inr (.inl c3)), fun _ => rfl⟩
  rw [ite_eq_right c3]
  by_cases c4 : format = 2 ∧ bits = 32
  · rw [ite_eq_left c4]; exact ⟨fun _ => .inr (.inr (.inr (.inl c4))), fun _ => rfl⟩
  rw [ite_eq_right c4]
  by_cases c5 : format = 3 ∧ bits = 32
  · rw [ite_eq_left c5]; exact ⟨fun _ => .inr (.inr (.inr (.inr (.inl c5)))), fun _ => rfl⟩
  rw [ite_eq_right c5]
  by_cases c6 : format = 3 ∧ bits = 64
  · rw [ite_eq_left c6]; exact ⟨fun _ => .inr (.inr (.inr (.inr (.inr c6)))), fun _ => rfl⟩
  rw [ite_eq_right c6]
  exact ⟨fun h => (by cases h), fun h => (by rcases h with h | h | h | h | h | h <;> exact absurd h (by assumption))⟩

theorem u6_mapM_list {ε β γ : Type} (f : β → Except ε γ) (g : β → γ) (l : List β) (h : ∀ x ∈ l, f x = .ok (g x)) : l.mapM f = .ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]; rfl

/-- The tile is refused exactly when its samples have no whole byte, when its bytes are not whole samples, or when it has bytes and its samples are of none of the six kinds. Otherwise it gives one number
for each piece of the size of a sample, in order. -/
theorem u6_raw_refused (bytes : Array ℤ) (format bits : ℤ) (order : ByteOrder) (h0 : 0 ≤ bits) (h1 : bits < 2 ^ 32) :
    (raw_samples_written (α := α) bytes format bits order = .error () ↔ bits / 8 = 0 ∨ ¬ (bits / 8) ∣ (bytes.size : ℤ) ∨ (bytes.size ≠ 0 ∧ ¬ U6Known format bits)) ∧
      ∀ r, raw_samples_written (α := α) bytes format bits order = .ok r → r.size = bytes.size / (bits / 8).toNat ∧
        ∀ i < r.size, r[i]? = u6_sample format bits order (bytes.extract (i * (bits / 8).toNat) ((i + 1) * (bits / 8).toNat)) := by
  rw [u6_raw_samples bytes format bits order h0 h1]
  by_cases c : bits / 8 = 0 ∨ ¬ (bits / 8) ∣ (bytes.size : ℤ)
  · rw [ite_eq_left c]
    exact ⟨⟨fun _ => by tauto, fun _ => rfl⟩, fun r h => (by cases h)⟩
  rw [ite_eq_right c]
  have k0 : 0 < (bits / 8).toNat := by omega
  by_cases known : U6Known format bits
  · have g : ∀ piece, ∃ v, u6_sample (α := α) format bits order piece = some v := fun piece => Option.isSome_iff_exists.1 ((u6_sample_known format bits order piece).2 known)
    choose g hg using g
    have e : (Rs.chunksA bytes (bits / 8)).mapM (fun piece => Rs.okOr (u6_sample (α := α) format bits order piece) ()) = .ok ((Rs.chunksA bytes (bits / 8)).map g) := by
      rcases Rs.chunksA bytes (bits / 8) with ⟨l⟩
      rw [List.mapM_toArray, u6_mapM_list _ g l fun x _ => by rw [hg]; rfl]
      simp
    rw [e]
    refine ⟨⟨fun h => (by cases h), fun h => (by tauto)⟩, fun r h => ?_⟩
    injection h with h
    subst h
    have sz : ((Rs.chunksA bytes (bits / 8)).map g).size = bytes.size / (bits / 8).toNat := by simp [Rs.chunksA]
    refine ⟨sz, fun i hi => ?_⟩
    rw [sz] at hi
    rw [hg]
    unfold Rs.chunksA
    rw [Array.getElem?_map, Array.getElem?_map, Array.getElem?_range, ite_eq_left hi]
    rfl
  · have none : ∀ piece, u6_sample (α := α) format bits order piece = none := fun piece => by
      rw [← Option.not_isSome_iff_eq_none, u6_sample_known]; exact known
    by_cases z : bytes.size = 0
    · have e : Rs.chunksA bytes (bits / 8) = #[] := Array.eq_empty_of_size_eq_zero (by simp [Rs.chunksA, z])
      rw [e, show (#[] : Array (Array ℤ)).mapM (fun piece => Rs.okOr (u6_sample (α := α) format bits order piece) ()) = .ok #[] by rw [List.mapM_toArray]; rfl]
      refine ⟨⟨fun h => (by cases h), fun h => (by tauto)⟩, fun r h => ?_⟩
      injection h with h
      subst h
      exact ⟨by simp [z], fun i hi => by simp at hi⟩
    · have e : (Rs.chunksA bytes (bits / 8)).mapM (fun piece => Rs.okOr (u6_sample (α := α) format bits order piece) ()) = .error () := by
        have sz : (Rs.chunksA bytes (bits / 8)).size ≠ 0 := by
          simp only [Rs.chunksA, Array.size_map, Array.size_range]
          have : (bits / 8).toNat ∣ bytes.size := by
            have := not_or.1 c |>.2
            rw [not_not] at this
            rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]
            exact this
          exact (Nat.div_pos (Nat.le_of_dvd (by omega) this) k0).ne'
        generalize Rs.chunksA bytes (bits / 8) = pieces at sz ⊢
        rcases pieces with ⟨_ | ⟨a, l⟩⟩
        · exact (sz rfl).elim
        · rw [List.mapM_toArray, List.mapM_cons, none]; rfl
      rw [e]
      exact ⟨⟨fun _ => .inr (.inr ⟨z, known⟩), fun _ => rfl⟩, fun r h => (by cases h)⟩

/-! ## The stand-in reads the same numbers -/

theorem u6_leInt_reverse (l : List ℤ) : Rs.leInt l.toArray.reverse = l.foldl (fun n b => n * 256 + b) 0 := by
  unfold Rs.leInt
  rw [Array.toList_reverse, List.foldr_reverse]
  congr 1
  funext n b
  ring

theorem u6_number_at (bytes : Array ℤ) (big : Bool) (start k : ℕ) (h : start + k ≤ bytes.size) (hs : bytes.size < 2 ^ 63) :
    Gen.outside.number_at (α := α) bytes big start k = Rs.leInt (if big = true then (bytes.extract start (start + k)).reverse else bytes.extract start (start + k)) := by
  have sz : (bytes.extract start (start + k)).size = k := by rw [Array.size_extract]; omega
  have at' : ∀ j : ℕ, j < k → Gen.outside.byte_at (α := α) bytes ((start : ℤ) + j) = (bytes.extract start (start + k))[j]?.getD 0 := by
    intro j hj
    unfold Gen.outside.byte_at Rs.getO
    have w : Rs.wrapU 64 ((start : ℤ) + j) = ((start + j : ℕ) : ℤ) := by
      unfold Rs.wrapU
      push_cast
      exact Int.emod_eq_of_lt (by omega) (by norm_num only at hs ⊢; omega)
    rw [w, Int.toNat_natCast, Array.getElem?_eq_getElem (by omega), Array.getElem?_extract, ite_eq_left (by omega), Array.getElem?_eq_getElem (by omega)]
    rfl
  generalize hp : bytes.extract start (start + k) = p at sz at' ⊢
  unfold Gen.outside.number_at
  dsimp only
  rw [← Array.forIn_toList]
  have loop : ∀ (step : ℤ → ℤ), Id.run (forIn (Rs.rangeI 0 k).toList (0 : ℤ) fun (j : ℤ) (out : ℤ) => pure (ForInStep.yield (out * 256 + Gen.outside.byte_at (α := α) bytes ((start : ℤ) + step j)))) =
      ((List.range k).map fun j : ℕ => Gen.outside.byte_at (α := α) bytes ((start : ℤ) + step j)).foldl (fun n b => n * 256 + b) 0 := by
    intro step
    rw [List.forIn_pure_yield_eq_foldl, List.foldl_map]
    simp [Rs.rangeI, List.foldl_map]
  cases big
  · refine (loop fun j => (k : ℤ) - 1 - j).trans ?_
    have e : ((List.range k).map fun j : ℕ => Gen.outside.byte_at (α := α) bytes ((start : ℤ) + ((k : ℤ) - 1 - j))) = p.toList.reverse := by
      apply List.ext_getElem (by simp [sz])
      intro j h1 h2
      have hj : j < k := by simpa using h1
      have := at' (k - 1 - j) (by omega)
      rw [List.getElem_map, List.getElem_range, show (k : ℤ) - 1 - j = ((k - 1 - j : ℕ) : ℤ) by omega, this, Array.getElem?_eq_getElem (by omega)]
      simp [List.getElem_reverse, sz]
    rw [e, ← u6_leInt_reverse]
    simp
  · refine (loop fun j => j).trans ?_
    have e : ((List.range k).map fun j : ℕ => Gen.outside.byte_at (α := α) bytes ((start : ℤ) + j)) = p.toList := by
      apply List.ext_getElem (by simp [sz])
      intro j h1 h2
      have hj : j < k := by simpa using h1
      rw [List.getElem_map, List.getElem_range, at' j hj, Array.getElem?_eq_getElem (by omega)]
      simp
    rw [e, ← u6_leInt_reverse]
    simp

theorem u6_leInt_range (l : List ℤ) (h : ∀ b ∈ l, 0 ≤ b ∧ b < 256) : 0 ≤ Rs.leInt l.toArray ∧ Rs.leInt l.toArray < 256 ^ l.length := by
  unfold Rs.leInt
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.foldr_cons, List.length_cons, pow_succ] at h2 ⊢
    omega

/-- For bytes, and a file that fits the memory, the reader the source writes and the one the rest of the model runs give the same samples, and refuse the same tiles. -/
theorem u6_raw_same (bytes : Array ℤ) (format bits : ℤ) (order : ByteOrder) (h0 : 0 ≤ bits) (h1 : bits < 2 ^ 32) (hs : bytes.size < 2 ^ 63) (hb : ∀ b ∈ bytes, 0 ≤ b ∧ b < 256) :
    raw_samples_written (α := α) bytes format bits order = raw_samples bytes format bits order := by
  rw [u6_raw_samples bytes format bits order h0 h1]
  have t : Int.tdiv bits 8 = bits / 8 := Int.tdiv_eq_ediv_of_nonneg h0
  unfold raw_samples
  rw [t]
  have dv : (Int.tmod (Int.ofNat bytes.size) (bits / 8) ≠ 0) ↔ ¬ (bits / 8) ∣ (bytes.size : ℤ) := not_congr (Int.dvd_iff_tmod_eq_zero).symm
  simp only [dv, bind, Except.bind]
  split
  · rfl
  · next c =>
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ bits / 8 by omega)
    have k0 : 0 < k := by omega
    have n : Int.tdiv (Int.ofNat bytes.size) (bits / 8) = ((bytes.size / k : ℕ) : ℤ) := by rw [hk]; rfl
    have chunks : Rs.chunksA bytes (bits / 8) = (Rs.rangeI 0 ((bytes.size / k : ℕ) : ℤ)).map fun i : ℤ => bytes.extract (i.toNat * k) (i.toNat * k + k) := by
      rw [hk]
      simp only [Rs.chunksA, Rs.rangeI, Nat.succ_mul, Function.comp_def, Array.map_map, Int.toNat_natCast, sub_zero, zero_add]
    rw [n, chunks, Array.mapM_map]
    refine (u6_push_loop _ _ _ (fun i hi s => ?_)).symm
    obtain ⟨i, hj, rfl⟩ : ∃ j : ℕ, j < bytes.size / k ∧ i = (j : ℤ) := by
      simp only [Rs.rangeI, Array.mem_map, Array.mem_range, sub_zero, zero_add, Int.toNat_natCast] at hi
      obtain ⟨j, h2, h3⟩ := hi
      exact ⟨j, h2, h3.symm⟩
    have fits : i * k + k ≤ bytes.size := by
      have := Nat.mul_le_mul_right k (show i + 1 ≤ bytes.size / k from hj)
      rw [Nat.succ_mul] at this
      exact this.trans (Nat.div_mul_le_self _ _)
    have w : ∀ m : ℕ, m ≤ bytes.size → Rs.wrapI 64 (m : ℤ) = m := by
      intro m hm
      unfold Rs.wrapI
      have : ((m : ℤ)) < 2 ^ 63 := by exact_mod_cast lt_of_le_of_lt hm hs
      norm_num only at this ⊢
      rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)]
    have at' := u6_number_at (α := α) bytes (decide (order = .Big)) (i * k) k fits hs
    rw [hk, show (i : ℤ) * (k : ℤ) = ((i * k : ℕ) : ℤ) by push_cast; rfl, w _ (by omega), w k (by omega), at']
    simp only [decide_eq_true_eq, Int.toNat_natCast]
    have range : 0 ≤ Rs.leInt (if order = .Big then (bytes.extract (i * k) (i * k + k)).reverse else bytes.extract (i * k) (i * k + k)) ∧
        Rs.leInt (if order = .Big then (bytes.extract (i * k) (i * k + k)).reverse else bytes.extract (i * k) (i * k + k)) < 256 ^ k := by
      have := u6_leInt_range (if order = .Big then (bytes.extract (i * k) (i * k + k)).reverse else bytes.extract (i * k) (i * k + k)).toList (by
        intro b h
        refine hb b ?_
        split at h
        · rw [Array.toList_reverse, List.mem_reverse, Array.mem_toList_iff] at h
          exact (Array.mem_extract_iff_getElem.1 h).elim fun j ⟨h1, h2⟩ => h2 ▸ Array.getElem_mem _
        · rw [Array.mem_toList_iff] at h
          exact (Array.mem_extract_iff_getElem.1 h).elim fun j ⟨h1, h2⟩ => h2 ▸ Array.getElem_mem _)
      have len : (if order = .Big then (bytes.extract (i * k) (i * k + k)).reverse else bytes.extract (i * k) (i * k + k)).toList.length = k := by
        split <;> simp <;> omega
      rwa [len] at this
    simp only [Function.comp, Int.toNat_natCast]
    unfold u6_sample
    dsimp only
    generalize Rs.leInt (if order = .Big then (bytes.extract (i * k) (i * k + k)).reverse else bytes.extract (i * k) (i * k + k)) = v at range ⊢
    split
    · next e => obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    · next e => obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    · next e => obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    · next e => obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have : k = 4 := by omega
      subst this
      rw [show Rs.wrapU 32 v = v from Int.emod_eq_of_lt range.1 (by have := range.2; norm_num at this ⊢; exact this)]
      rfl
    · next e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have : k = 8 := by omega
      subst this
      rw [show Rs.wrapU 64 v = v from Int.emod_eq_of_lt range.1 (by have := range.2; norm_num at this ⊢; exact this)]
      rfl
    · next e1 e2 e3 e4 e5 e6 =>
      rw [ite_eq_right (fun c => e1 (by rw [c.1, c.2])), ite_eq_right (fun c => e2 (by rw [c.1, c.2])), ite_eq_right (fun c => e3 (by rw [c.1, c.2])),
        ite_eq_right (fun c => e4 (by rw [c.1, c.2])), ite_eq_right (fun c => e5 (by rw [c.1, c.2])), ite_eq_right (fun c => e6 (by rw [c.1, c.2]))]
      rfl

end ProjModel.U6Samples
