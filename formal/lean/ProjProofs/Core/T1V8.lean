import ProjProofs.Core.T1Lanes

/-! # AVX-512: the eight lanes of `V8` do what the abstract packet of the kernels does -/

set_option linter.unusedSectionVars false

namespace ProjModel.T1V8

open T1Lanes

variable {α : Type} [Num α]

/-! ## Making and reading a register -/

/-- The token is given exactly when the processor says it has AVX-512. Under the token a function is only called. -/
theorem t1_v8_token (tok : Gen.simd.v8.Avx512) {T : Type} [Inhabited T] (f : Unit → T) :
    ((Gen.simd.v8.Avx512.detect (α := α)).isSome = true ↔ Rs.World.hasUnit "avx512" = true) ∧
      Gen.simd.v8.Avx512.vectorize (α := α) tok f = f () := by
  refine ⟨?_, rfl⟩
  unfold Gen.simd.v8.Avx512.detect Gen.outside.V4.try_new Gen.outside.has_unit
  cases Rs.World.hasUnit "avx512" <;> simp

/-- A register made of one value, of zeros or of eight values holds what the packet of width 8 holds, and gives the same array back. -/
theorem t1_v8_make (tok : Gen.simd.v8.Avx512) (value : α) (a into : Array α) (s : Gen.outside.V4) :
    Gen.simd.v8.V8.splat (α := α) tok value = t1_v8 tok.f0 (Gen.outside.Packet.splat (α := α) ⟨8⟩ value) ∧
      Gen.simd.v8.V8.zero (α := α) tok = t1_v8 tok.f0 (Gen.outside.Packet.zero (α := α) ⟨8⟩) ∧
      Gen.simd.v8.V8.load (α := α) tok a = t1_v8 tok.f0 (Gen.outside.Packet.load (α := α) ⟨8⟩ a) ∧
      Gen.simd.v8.V8.store (α := α) (t1_v8 s ⟨a⟩) into = a ∧ Gen.simd.v8.V8.to_array (α := α) (t1_v8 s ⟨a⟩) = a ∧
      Gen.simd.v8.V8.to_array (α := α) (Gen.simd.v8.V8.load (α := α) tok a) = a := by
  refine ⟨?_, ?_, rfl, t1_numbers_of a, t1_numbers_of a, t1_numbers_of a⟩
  · simp only [Gen.simd.v8.V8.splat, t1_v8, Gen.outside.Instructions.u_mm512_set1_pd, Gen.outside.Register.filled, Gen.outside.Register.of,
      Gen.outside.Packet.splat, Array.map_replicate]
  · simp only [Gen.simd.v8.V8.zero, t1_v8, Gen.outside.Instructions.u_mm512_setzero_pd, Gen.outside.Register.filled, Gen.outside.Register.of,
      Gen.outside.Packet.zero, Array.map_replicate]

/-- From a register of eight numbers, `splat_like` and `reload` give the registers of the packet. `with` and `mask` change the lanes and keep the token. -/
theorem t1_v8_remake (s : Gen.outside.V4) (p : Gen.outside.Packet α) (h : p.lanes.size = 8) (value : α) (b : Array α)
    (v : Gen.simd.v8.V8 α) (m : Gen.simd.v8.Mask) (r : Gen.outside.Register α) (n : Int) :
    Gen.simd.v8.V8.splat_like (α := α) (t1_v8 s p) value = t1_v8 s (Gen.outside.Packet.splat_like (α := α) p value) ∧
      Gen.simd.v8.V8.reload (α := α) (t1_v8 s p) b = t1_v8 s (Gen.outside.Packet.reload (α := α) p b) ∧
      Gen.simd.v8.V8.with' (α := α) v r = ⟨r, v.simd⟩ ∧ Gen.simd.v8.V8.mask (α := α) v n = ⟨n, v.simd⟩ ∧
      Gen.simd.v8.Mask.with' (α := α) m n = ⟨n, m.simd⟩ := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [Gen.simd.v8.V8.splat_like, Gen.simd.v8.V8.with', t1_v8, Gen.outside.Instructions.u_mm512_set1_pd, Gen.outside.Register.filled,
    Gen.outside.Register.of, Gen.outside.Packet.splat_like, Array.map_replicate, h]
  rfl

/-- A register whose eight lanes are numbers is the register of a packet of width 8: the theorems of this file speak of all of them. -/
theorem t1_v8_onto (v : Gen.simd.v8.V8 α) (h : ∀ l ∈ v.lanes.lanes, ∃ x, l = Gen.outside.Lane.Number x) (n : v.lanes.lanes.size = 8) :
    v = t1_v8 v.simd ⟨Gen.simd.v8.V8.to_array (α := α) v⟩ ∧ (Gen.simd.v8.V8.to_array (α := α) v).size = 8 := by
  refine ⟨?_, ?_⟩
  · cases v; exact congrArg (fun r => Gen.simd.v8.V8.mk r _) (t1_numbers _ h)
  · show (Gen.outside.Register.numbers (α := α) v.lanes).size = 8
    simp [Gen.outside.Register.numbers, n]

/-! ## Arithmetic -/

/-- The operations on two registers of numbers are those of the packet, lane by lane, for real numbers and for floats alike. -/
theorem t1_v8_two (s t : Gen.outside.V4) (p q : Gen.outside.Packet α) :
    Gen.simd.v8.V8.add (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.add (α := α) p q) ∧
      Gen.simd.v8.V8.sub (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.sub (α := α) p q) ∧
      Gen.simd.v8.V8.mul (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.mul (α := α) p q) ∧
      Gen.simd.v8.V8.div (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.div (α := α) p q) ∧
      Gen.simd.v8.V8.max' (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.max' (α := α) p q) ∧
      Gen.simd.v8.V8.min' (α := α) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.min' (α := α) p q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (fun r => Gen.simd.v8.V8.mk r s) (t1_with _ _ _ _ fun x y => ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · show (if x > y then _ else _) = Gen.outside.Lane.Number (if x > y then x else y); split <;> rfl
  · show (if x < y then _ else _) = Gen.outside.Lane.Number (if x < y then x else y); split <;> rfl

/-- Root, floor, nearest integer (the even one of two as near) and the fused product are those of the packet, lane by lane. -/
theorem t1_v8_one (s t u : Gen.outside.V4) (p q r : Gen.outside.Packet α) :
    Gen.simd.v8.V8.sqrt (α := α) (t1_v8 s p) = t1_v8 s (Gen.outside.Packet.sqrt (α := α) p) ∧
      Gen.simd.v8.V8.floor (α := α) (t1_v8 s p) = t1_v8 s (Gen.outside.Packet.floor (α := α) p) ∧
      Gen.simd.v8.V8.round (α := α) (t1_v8 s p) = t1_v8 s (Gen.outside.Packet.round (α := α) p) ∧
      Gen.simd.v8.V8.mul_add (α := α) (t1_v8 s p) (t1_v8 t q) (t1_v8 u r) = t1_v8 s (Gen.outside.Packet.mul_add (α := α) p q r) := by
  refine ⟨congrArg (fun r => Gen.simd.v8.V8.mk r s) (t1_each _ _ _ fun _ => rfl), ?_, ?_,
    congrArg (fun r => Gen.simd.v8.V8.mk ⟨r⟩ s) (t1_fma p.lanes q.lanes r.lanes)⟩
  · refine congrArg (fun r => Gen.simd.v8.V8.mk r s) ?_
    refine Eq.trans ?_ (t1_each p.lanes (fun x => .Number (Num.floor (Gen.outside.Lane.number (α := α) x))) _ fun _ => rfl)
    show Gen.outside.rounded (α := α) 1 _ = _
    exact ite_eq_left (by decide)
  · refine congrArg (fun r => Gen.simd.v8.V8.mk r s) ?_
    refine Eq.trans ?_ (t1_each p.lanes (fun x => .Number (Gen.outside.round_even (α := α) (Gen.outside.Lane.number (α := α) x))) _ fun _ => rfl)
    show Gen.outside.rounded (α := α) 0 _ = _
    exact ite_eq_right (by decide)

/-- On eight numbers, the sign bit cleared or flipped by a mask is the absolute value and the opposite of the packet. -/
theorem t1_v8_sign (s : Gen.outside.V4) (p : Gen.outside.Packet α) (h : p.lanes.size = 8) :
    Gen.simd.v8.V8.abs (α := α) (t1_v8 s p) = t1_v8 s (Gen.outside.Packet.abs (α := α) p) ∧
      Gen.simd.v8.V8.neg (α := α) (t1_v8 s p) = t1_v8 s (Gen.outside.Packet.neg (α := α) p) :=
  ⟨congrArg (fun r => Gen.simd.v8.V8.mk r s) (t1_const_with p.lanes 8 _ _ _ h t1_andnot_sign),
    congrArg (fun r => Gen.simd.v8.V8.mk r s) (t1_with_const p.lanes 8 _ _ _ h t1_xor_sign)⟩

/-- On two registers of eight real numbers, the size of the first joined to the sign bit of the second is `copysign` of the packet. -/
theorem t1_v8_copysign (s t : Gen.outside.V4) (p q : Gen.outside.Packet ℝ) (h : p.lanes.size = 8) (k : q.lanes.size = 8) :
    Gen.simd.v8.V8.copysign (α := ℝ) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.copysign (α := ℝ) p q) := by
  refine congrArg (fun r => Gen.simd.v8.V8.mk r s) ?_
  refine (congrArg₂ (Gen.outside.Instructions.u_mm512_or_pd (α := ℝ) s.avx512f) (t1_const_with p.lanes 8 _ _ _ h t1_andnot_sign) rfl).trans ?_
  have e : Gen.outside.Instructions.u_mm512_and_pd (α := ℝ) s.avx512f (Gen.outside.Instructions.u_mm512_set1_epi64 (α := ℝ) s.avx512f (-(2 ^ 63)))
      (Gen.outside.Register.of (α := ℝ) q.lanes) =
      ⟨q.lanes.map fun y => Gen.outside.Lane.and (α := ℝ) (.Bits (Gen.outside.wrapped (α := ℝ) (-(2 ^ 63)))) (.Number y)⟩ := by
    refine congrArg Gen.outside.Register.mk ?_
    refine (t1_const_left 8 _ _ _ (by simpa [Gen.outside.Register.of] using k)).trans ?_
    simp only [Gen.outside.Register.of, Array.map_map]; rfl
  refine (congrArg (Gen.outside.Instructions.u_mm512_or_pd (α := ℝ) s.avx512f _) e).trans ?_
  refine congrArg Gen.outside.Register.mk ?_
  simp only [Gen.outside.Register.of, Gen.outside.Packet.each, Gen.outside.Packet.copysign, Gen.outside.Packet.with', Array.map_map, t1_zip2]
  exact t1_map_congr _ _ _ fun x _ => t1_or_sign x.1 x.2

/-! ## Comparisons -/

/-- A comparison of two registers of numbers gives one bit for each lane, one where the packet says true, the first lane in the lowest bit. -/
theorem t1_v8_compare (s t : Gen.outside.V4) (p q : Gen.outside.Packet α) :
    Gen.simd.v8.V8.eq (α := α) (t1_v8 s p) (t1_v8 t q) = t1_m8 α s (Gen.outside.Packet.eq (α := α) p q) ∧
      Gen.simd.v8.V8.lt (α := α) (t1_v8 s p) (t1_v8 t q) = t1_m8 α s (Gen.outside.Packet.lt (α := α) p q) ∧
      Gen.simd.v8.V8.le (α := α) (t1_v8 s p) (t1_v8 t q) = t1_m8 α s (Gen.outside.Packet.le (α := α) p q) ∧
      Gen.simd.v8.V8.gt (α := α) (t1_v8 s p) (t1_v8 t q) = t1_m8 α s (Gen.outside.Packet.gt (α := α) p q) ∧
      Gen.simd.v8.V8.ge (α := α) (t1_v8 s p) (t1_v8 t q) = t1_m8 α s (Gen.outside.Packet.ge (α := α) p q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (fun r => Gen.simd.v8.Mask.mk r s) (congrArg (Gen.outside.packed (α := α)) ((t1_compared p.lanes q.lanes _).trans ?_))
  · exact congrArg _ (congrArg _ t1_predicates.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.2.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.2.1)

/-- On eight numbers, `is_finite` is the mask of the packet: the size of the number is at most the largest double. -/
theorem t1_v8_finite (s : Gen.outside.V4) (p : Gen.outside.Packet α) (h : p.lanes.size = 8) :
    Gen.simd.v8.V8.is_finite (α := α) (t1_v8 s p) = t1_m8 α s (Gen.outside.Packet.is_finite (α := α) p) := by
  unfold Gen.simd.v8.V8.is_finite
  rw [(t1_v8_sign s p h).1, (t1_v8_remake s p h _ #[] (t1_v8 s p) ⟨0, s⟩ ⟨#[]⟩ 0).1]
  refine (t1_v8_compare s s _ _).2.2.1.trans ?_
  refine congrArg (t1_m8 α s) (congrArg Gen.outside.PacketMask.mk ?_)
  simp only [Gen.outside.Packet.abs, Gen.outside.Packet.each, Gen.outside.Packet.splat_like, h]
  refine (t1_const_right 8 _ _ _ (by simpa using h)).trans ?_
  rw [Array.map_map]; rfl

/-- The mask of signs has the sign of each lane, as the packet gives it. -/
theorem t1_v8_sign_mask (s : Gen.outside.V4) (p : Gen.outside.Packet α) :
    Gen.simd.v8.V8.sign_mask (α := α) (t1_v8 s p) = t1_m8 α s (Gen.outside.Packet.sign_mask (α := α) p) := by
  refine congrArg (fun r => Gen.simd.v8.Mask.mk (Gen.outside.packed (α := α) r) s) ?_
  simp only [t1_v8, Gen.outside.Instructions.u_mm512_castpd_si512, Gen.outside.Register.of, Array.map_map]
  rfl

/-! ## Masks -/

/-- `and`, `or` and `not` of masks of eight lanes are those of the packet. -/
theorem t1_m8_logic (s t : Gen.outside.V4) (p q : Gen.outside.PacketMask) (h : p.lanes.size = 8) (k : q.lanes.size = 8) :
    Gen.simd.v8.Mask.and (α := α) (t1_m8 α s p) (t1_m8 α t q) = t1_m8 α s (Gen.outside.PacketMask.and (α := α) p q) ∧
      Gen.simd.v8.Mask.or (α := α) (t1_m8 α s p) (t1_m8 α t q) = t1_m8 α s (Gen.outside.PacketMask.or (α := α) p q) ∧
      Gen.simd.v8.Mask.not (α := α) (t1_m8 α s p) = t1_m8 α s (Gen.outside.PacketMask.not (α := α) p) := by
  have n : p.lanes.toList.length = q.lanes.toList.length := by simp [h, k]
  refine ⟨congrArg (fun r => Gen.simd.v8.Mask.mk r s) ?_, congrArg (fun r => Gen.simd.v8.Mask.mk r s) ?_,
    congrArg (fun r => Gen.simd.v8.Mask.mk r s) ?_⟩
  · simp only [t1_m8, t1_packed, Gen.outside.PacketMask.and, Rs.bitAnd, Int.toNat_natCast, t1_pack_and _ _ n]
    simp [Array.toList_zip]
  · simp only [t1_m8, t1_packed, Gen.outside.PacketMask.or, Rs.bitOr, Int.toNat_natCast, t1_pack_or _ _ n]
    simp [Array.toList_zip]
  · simp only [t1_m8, t1_packed, Gen.outside.PacketMask.not, Array.toList_map]
    have z := t1_pack_not p.lanes.toList
    rw [show p.lanes.toList.length = 8 by simp [h]] at z
    omega

/-- `bits`, `any` and `all` of a mask of eight lanes are those of the packet mask; `bits` is under 256. -/
theorem t1_m8_read (s : Gen.outside.V4) (p : Gen.outside.PacketMask) (h : p.lanes.size = 8) :
    Gen.simd.v8.Mask.bits (α := α) (t1_m8 α s p) = Gen.outside.PacketMask.bits (α := α) p ∧
      (0 ≤ Gen.simd.v8.Mask.bits (α := α) (t1_m8 α s p) ∧ Gen.simd.v8.Mask.bits (α := α) (t1_m8 α s p) < 256) ∧
      Gen.simd.v8.Mask.any (α := α) (t1_m8 α s p) = Gen.outside.PacketMask.any (α := α) p ∧
      Gen.simd.v8.Mask.all (α := α) (t1_m8 α s p) = Gen.outside.PacketMask.all (α := α) p := by
  have n : p.lanes.toList.length = 8 := by simp [h]
  have lt := t1_pack_lt p.lanes.toList
  rw [n] at lt
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Gen.simd.v8.Mask.bits, t1_m8, t1_packed]; omega
  · simp only [Gen.simd.v8.Mask.any, Gen.outside.PacketMask.any, t1_m8, t1_packed]
    rw [← Array.any_toList]
    have z := t1_pack_zero p.lanes.toList
    cases c : p.lanes.toList.any (fun x => x)
    · simp [z.2 c]
    · simp only [ne_eq, decide_eq_true_eq]
      intro k
      rw [z.1 (by exact_mod_cast k)] at c
      cases c
  · simp only [Gen.simd.v8.Mask.all, Gen.outside.PacketMask.all, t1_m8, t1_packed]
    rw [← Array.all_toList]
    have z := t1_pack_full p.lanes.toList
    rw [n] at z
    rw [Bool.eq_iff_iff, ← z, decide_eq_true_eq]
    omega

private theorem t1_pack_digits (n k : Nat) : t1_pack ((List.range n).map (fun i => decide (k / 2 ^ i % 2 = 1))) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [t1_pack, Nat.mod_one]
  | succ n ih =>
    have e : (List.range n).map ((fun i => decide (k / 2 ^ i % 2 = 1)) ∘ Nat.succ) = (List.range n).map (fun i => decide (k / 2 / 2 ^ i % 2 = 1)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, e, t1_pack, ih, pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.bit]
    omega

/-- Every mask of eight bits is the mask of a packet of width 8: the two theorems before speak of all of them. -/
theorem t1_m8_onto (m : Gen.simd.v8.Mask) (l : 0 ≤ m.lanes) (u : m.lanes < 256) :
    ∃ p : Gen.outside.PacketMask, p.lanes.size = 8 ∧ m = t1_m8 α m.simd p := by
  obtain ⟨n, s⟩ := m
  refine ⟨⟨(List.map (fun i => decide (n.toNat / 2 ^ i % 2 = 1)) (List.range 8)).toArray⟩, by simp, ?_⟩
  refine congrArg (fun r => Gen.simd.v8.Mask.mk r s) ?_
  rw [t1_packed]
  simp only at l u
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le l
  have : k < 256 := by omega
  simp only [Int.toNat_natCast]
  rw [t1_pack_digits, Nat.mod_eq_of_lt (by omega)]

/-- Under a mask of eight lanes, `select` takes the number of the first register where the mask is true and that of the second where it is false. -/
theorem t1_v8_select (s t u : Gen.outside.V4) (m : Gen.outside.PacketMask) (p q : Gen.outside.Packet α) (h : p.lanes.size = q.lanes.size)
    (k : m.lanes.size = q.lanes.size) :
    Gen.simd.v8.V8.select (α := α) (t1_m8 α u m) (t1_v8 s p) (t1_v8 t q) = t1_v8 s (Gen.outside.Packet.select (α := α) m p q) := by
  refine congrArg (fun r => Gen.simd.v8.V8.mk r s) ?_
  simp only [t1_v8, t1_m8, Gen.outside.Instructions.u_mm512_mask_blend_pd, t1_packed]
  refine (t1_push_loop _ _ Gen.outside.Register.mk).trans ?_
  refine congrArg Gen.outside.Register.mk ?_
  apply Array.ext
  · simp [Gen.outside.Register.of, Gen.outside.Packet.select, h, k]
  · intro i h1 h2
    have hq : i < q.lanes.size := by simpa [Gen.outside.Register.of] using h1
    have hp : i < p.lanes.size := h ▸ hq
    have hm : i < m.lanes.size := k ▸ hq
    have b := t1_pack_bit m.lanes.toList i
    rw [List.getD_eq_getElem _ _ (by simpa using hm)] at b
    have c : Rs.bitAnd (Rs.shr ((t1_pack m.lanes.toList : Nat) : Int) (i : Int)) 1 = 1 ↔ m.lanes[i] = true := by
      rw [← Array.getElem_toList, ← b]
      simp only [Rs.bitAnd, Rs.shr, Int.toNat_natCast]
      norm_cast
      rw [Nat.and_one_is_mod, Int.ofNat_eq_natCast]
      omega
    simp only [Gen.outside.Register.of, Gen.outside.Packet.select, Array.getElem_map, Array.getElem_mapIdx, Array.getElem_zip, c]
    split <;> simp [Rs.idx, hp]

end ProjModel.T1V8
