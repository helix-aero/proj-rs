import ProjProofs.Core.T1Lanes

/-! # AVX2: the four lanes of `V4` do what the abstract packet of the kernels does -/

set_option linter.unusedSectionVars false

namespace ProjModel.T1V4

open T1Lanes

variable {α : Type} [Num α]

/-! ## Making and reading a register -/

/-- The token is given exactly when the processor says it has AVX2. Under the token a function is only called. -/
theorem t1_v4_token (tok : Gen.simd.v4.Avx2) {T : Type} [Inhabited T] (f : Unit → T) :
    ((Gen.simd.v4.Avx2.detect (α := α)).isSome = true ↔ Rs.World.hasUnit "avx2" = true) ∧
      Gen.simd.v4.Avx2.vectorize (α := α) tok f = f () := by
  refine ⟨?_, rfl⟩
  unfold Gen.simd.v4.Avx2.detect Gen.outside.V3.try_new Gen.outside.has_unit
  cases Rs.World.hasUnit "avx2" <;> simp

/-- A register made of one value, of zeros or of four values holds what the packet of width 4 holds, and gives the same array back. -/
theorem t1_v4_make (tok : Gen.simd.v4.Avx2) (value : α) (a into : Array α) (s : Gen.outside.V3) :
    Gen.simd.v4.V4.splat (α := α) tok value = t1_v4 tok.f0 (Gen.outside.Packet.splat (α := α) ⟨4⟩ value) ∧
      Gen.simd.v4.V4.zero (α := α) tok = t1_v4 tok.f0 (Gen.outside.Packet.zero (α := α) ⟨4⟩) ∧
      Gen.simd.v4.V4.load (α := α) tok a = t1_v4 tok.f0 (Gen.outside.Packet.load (α := α) ⟨4⟩ a) ∧
      Gen.simd.v4.V4.store (α := α) (t1_v4 s ⟨a⟩) into = a ∧ Gen.simd.v4.V4.to_array (α := α) (t1_v4 s ⟨a⟩) = a ∧
      Gen.simd.v4.V4.to_array (α := α) (Gen.simd.v4.V4.load (α := α) tok a) = a := by
  refine ⟨?_, ?_, rfl, t1_numbers_of a, t1_numbers_of a, t1_numbers_of a⟩
  · simp only [Gen.simd.v4.V4.splat, t1_v4, Gen.outside.Instructions.u_mm256_set1_pd, Gen.outside.Register.filled, Gen.outside.Register.of,
      Gen.outside.Packet.splat, Array.map_replicate]
  · simp only [Gen.simd.v4.V4.zero, t1_v4, Gen.outside.Instructions.u_mm256_setzero_pd, Gen.outside.Register.filled, Gen.outside.Register.of,
      Gen.outside.Packet.zero, Array.map_replicate]

/-- From a register of four numbers, `splat_like` and `reload` give the registers of the packet. `with` and `mask` change the lanes and keep the token. -/
theorem t1_v4_remake (s : Gen.outside.V3) (p : Gen.outside.Packet α) (h : p.lanes.size = 4) (value : α) (b : Array α)
    (v : Gen.simd.v4.V4 α) (m : Gen.simd.v4.Mask α) (r : Gen.outside.Register α) :
    Gen.simd.v4.V4.splat_like (α := α) (t1_v4 s p) value = t1_v4 s (Gen.outside.Packet.splat_like (α := α) p value) ∧
      Gen.simd.v4.V4.reload (α := α) (t1_v4 s p) b = t1_v4 s (Gen.outside.Packet.reload (α := α) p b) ∧
      Gen.simd.v4.V4.with' (α := α) v r = ⟨r, v.simd⟩ ∧ Gen.simd.v4.V4.mask (α := α) v r = ⟨r, v.simd⟩ ∧
      Gen.simd.v4.Mask.with' (α := α) m r = ⟨r, m.simd⟩ := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [Gen.simd.v4.V4.splat_like, Gen.simd.v4.V4.with', t1_v4, Gen.outside.Instructions.u_mm256_set1_pd, Gen.outside.Register.filled,
    Gen.outside.Register.of, Gen.outside.Packet.splat_like, Array.map_replicate, h]
  rfl

/-- A register whose four lanes are numbers is the register of a packet of width 4: the theorems of this file speak of all of them. -/
theorem t1_v4_onto (v : Gen.simd.v4.V4 α) (h : ∀ l ∈ v.lanes.lanes, ∃ x, l = Gen.outside.Lane.Number x) (n : v.lanes.lanes.size = 4) :
    v = t1_v4 v.simd ⟨Gen.simd.v4.V4.to_array (α := α) v⟩ ∧ (Gen.simd.v4.V4.to_array (α := α) v).size = 4 := by
  refine ⟨?_, ?_⟩
  · cases v; exact congrArg (fun r => Gen.simd.v4.V4.mk r _) (t1_numbers _ h)
  · show (Gen.outside.Register.numbers (α := α) v.lanes).size = 4
    simp [Gen.outside.Register.numbers, n]

/-! ## Arithmetic -/

/-- The operations on two registers of numbers are those of the packet, lane by lane, for real numbers and for floats alike. -/
theorem t1_v4_two (s t : Gen.outside.V3) (p q : Gen.outside.Packet α) :
    Gen.simd.v4.V4.add (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.add (α := α) p q) ∧
      Gen.simd.v4.V4.sub (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.sub (α := α) p q) ∧
      Gen.simd.v4.V4.mul (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.mul (α := α) p q) ∧
      Gen.simd.v4.V4.div (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.div (α := α) p q) ∧
      Gen.simd.v4.V4.max' (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.max' (α := α) p q) ∧
      Gen.simd.v4.V4.min' (α := α) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.min' (α := α) p q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_with _ _ _ _ fun x y => ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · show (if x > y then _ else _) = Gen.outside.Lane.Number (if x > y then x else y); split <;> rfl
  · show (if x < y then _ else _) = Gen.outside.Lane.Number (if x < y then x else y); split <;> rfl

/-- Root, floor, nearest integer (the even one of two as near) and the fused product are those of the packet, lane by lane. -/
theorem t1_v4_one (s t u : Gen.outside.V3) (p q r : Gen.outside.Packet α) :
    Gen.simd.v4.V4.sqrt (α := α) (t1_v4 s p) = t1_v4 s (Gen.outside.Packet.sqrt (α := α) p) ∧
      Gen.simd.v4.V4.floor (α := α) (t1_v4 s p) = t1_v4 s (Gen.outside.Packet.floor (α := α) p) ∧
      Gen.simd.v4.V4.round (α := α) (t1_v4 s p) = t1_v4 s (Gen.outside.Packet.round (α := α) p) ∧
      Gen.simd.v4.V4.mul_add (α := α) (t1_v4 s p) (t1_v4 t q) (t1_v4 u r) = t1_v4 s (Gen.outside.Packet.mul_add (α := α) p q r) := by
  refine ⟨congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_each _ _ _ fun _ => rfl),
    congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_each _ _ _ fun _ => rfl), ?_,
    congrArg (fun r => Gen.simd.v4.V4.mk ⟨r⟩ s) (t1_fma p.lanes q.lanes r.lanes)⟩
  refine (congrArg (fun r => Gen.simd.v4.V4.mk r s) ?_ : _ = Gen.simd.v4.V4.mk (Gen.outside.Register.each (α := α) (Gen.outside.Register.of (α := α) p.lanes)
    (fun x => .Number (Gen.outside.round_even (α := α) (Gen.outside.Lane.number (α := α) x)))) s).trans
      (congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_each _ _ _ fun _ => rfl))
  show Gen.outside.rounded (α := α) (Rs.bitOr 0 8) _ = _
  exact ite_eq_right (by decide)

/-- On four numbers, the sign bit cleared or flipped by a mask is the absolute value and the opposite of the packet. -/
theorem t1_v4_sign (s : Gen.outside.V3) (p : Gen.outside.Packet α) (h : p.lanes.size = 4) :
    Gen.simd.v4.V4.abs (α := α) (t1_v4 s p) = t1_v4 s (Gen.outside.Packet.abs (α := α) p) ∧
      Gen.simd.v4.V4.neg (α := α) (t1_v4 s p) = t1_v4 s (Gen.outside.Packet.neg (α := α) p) :=
  ⟨congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_const_with p.lanes 4 _ _ _ h t1_andnot_sign),
    congrArg (fun r => Gen.simd.v4.V4.mk r s) (t1_with_const p.lanes 4 _ _ _ h t1_xor_sign)⟩

/-- On two registers of four real numbers, the size of the first joined to the sign bit of the second is `copysign` of the packet. -/
theorem t1_v4_copysign (s t : Gen.outside.V3) (p q : Gen.outside.Packet ℝ) (h : p.lanes.size = 4) (k : q.lanes.size = 4) :
    Gen.simd.v4.V4.copysign (α := ℝ) (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.copysign (α := ℝ) p q) := by
  refine congrArg (fun r => Gen.simd.v4.V4.mk r s) ?_
  refine (congrArg₂ (Gen.outside.Instructions.u_mm256_or_pd (α := ℝ) s.avx) (t1_const_with p.lanes 4 _ _ _ h t1_andnot_sign) rfl).trans ?_
  have e : Gen.outside.Instructions.u_mm256_and_pd (α := ℝ) s.avx (Gen.outside.Instructions.u_mm256_set1_epi64x (α := ℝ) s.avx (-(2 ^ 63)))
      (Gen.outside.Register.of (α := ℝ) q.lanes) =
      ⟨q.lanes.map fun y => Gen.outside.Lane.and (α := ℝ) (.Bits (Gen.outside.wrapped (α := ℝ) (-(2 ^ 63)))) (.Number y)⟩ := by
    refine congrArg Gen.outside.Register.mk ?_
    refine (t1_const_left 4 _ _ _ (by simpa [Gen.outside.Register.of] using k)).trans ?_
    simp only [Gen.outside.Register.of, Array.map_map]; rfl
  refine (congrArg (Gen.outside.Instructions.u_mm256_or_pd (α := ℝ) s.avx _) e).trans ?_
  refine congrArg Gen.outside.Register.mk ?_
  simp only [Gen.outside.Register.of, Gen.outside.Packet.each, Gen.outside.Packet.copysign, Gen.outside.Packet.with', Array.map_map, t1_zip2]
  exact t1_map_congr _ _ _ fun x _ => t1_or_sign x.1 x.2

/-! ## Comparisons -/

/-- A comparison of two registers of numbers gives, in each lane, all ones where the packet says true and zero where it says false. -/
theorem t1_v4_compare (s t : Gen.outside.V3) (p q : Gen.outside.Packet α) :
    Gen.simd.v4.V4.eq (α := α) (t1_v4 s p) (t1_v4 t q) = t1_m4 α s (Gen.outside.Packet.eq (α := α) p q) ∧
      Gen.simd.v4.V4.lt (α := α) (t1_v4 s p) (t1_v4 t q) = t1_m4 α s (Gen.outside.Packet.lt (α := α) p q) ∧
      Gen.simd.v4.V4.le (α := α) (t1_v4 s p) (t1_v4 t q) = t1_m4 α s (Gen.outside.Packet.le (α := α) p q) ∧
      Gen.simd.v4.V4.gt (α := α) (t1_v4 s p) (t1_v4 t q) = t1_m4 α s (Gen.outside.Packet.gt (α := α) p q) ∧
      Gen.simd.v4.V4.ge (α := α) (t1_v4 s p) (t1_v4 t q) = t1_m4 α s (Gen.outside.Packet.ge (α := α) p q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine congrArg (fun r => Gen.simd.v4.Mask.mk ⟨r⟩ s) (congrArg (Array.map _) ((t1_compared p.lanes q.lanes _).trans ?_))
  · exact congrArg _ (congrArg _ t1_predicates.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.2.2.1)
  · exact congrArg _ (congrArg _ t1_predicates.2.2.2.1)

/-- On four numbers, `is_finite` is the mask of the packet: the size of the number is at most the largest double. -/
theorem t1_v4_finite (s : Gen.outside.V3) (p : Gen.outside.Packet α) (h : p.lanes.size = 4) :
    Gen.simd.v4.V4.is_finite (α := α) (t1_v4 s p) = t1_m4 α s (Gen.outside.Packet.is_finite (α := α) p) := by
  unfold Gen.simd.v4.V4.is_finite
  rw [(t1_v4_sign s p h).1, (t1_v4_remake s p h _ #[] (t1_v4 s p) (t1_m4 α s ⟨#[]⟩) ⟨#[]⟩).1]
  refine (t1_v4_compare s s _ _).2.2.1.trans ?_
  refine congrArg (t1_m4 α s) (congrArg Gen.outside.PacketMask.mk ?_)
  simp only [Gen.outside.Packet.abs, Gen.outside.Packet.each, Gen.outside.Packet.splat_like, h]
  refine (t1_const_right 4 _ _ _ (by simpa using h)).trans ?_
  rw [Array.map_map]; rfl

/-- The register is its own mask of signs: what is read of it is the sign of each lane, as the packet gives it. -/
theorem t1_v4_sign_mask (s : Gen.outside.V3) (p : Gen.outside.Packet α) :
    t1_high (Gen.simd.v4.V4.sign_mask (α := α) (t1_v4 s p)) = Gen.outside.Packet.sign_mask (α := α) p := by
  simp only [t1_high, Gen.simd.v4.V4.sign_mask, Gen.simd.v4.V4.mask, t1_v4, Gen.outside.Register.of, Array.map_map]
  rfl

/-! ## Masks -/

/-- `and`, `or` and `not` of masks of comparisons are those of the packet, and give such masks again. -/
theorem t1_m4_logic (s t : Gen.outside.V3) (p q : Gen.outside.PacketMask) (h : p.lanes.size = 4) :
    Gen.simd.v4.Mask.and (α := α) (t1_m4 α s p) (t1_m4 α t q) = t1_m4 α s (Gen.outside.PacketMask.and (α := α) p q) ∧
      Gen.simd.v4.Mask.or (α := α) (t1_m4 α s p) (t1_m4 α t q) = t1_m4 α s (Gen.outside.PacketMask.or (α := α) p q) ∧
      Gen.simd.v4.Mask.not (α := α) (t1_m4 α s p) = t1_m4 α s (Gen.outside.PacketMask.not (α := α) p) := by
  refine ⟨congrArg (fun r => Gen.simd.v4.Mask.mk ⟨r⟩ s) ?_, congrArg (fun r => Gen.simd.v4.Mask.mk ⟨r⟩ s) ?_,
    congrArg (fun r => Gen.simd.v4.Mask.mk ⟨r⟩ s) ?_⟩
  · simp only [t1_m4, t1_zip2, Gen.outside.PacketMask.and, Array.map_map]
    exact t1_map_congr _ _ _ fun x _ => t1_and_test x.1 x.2
  · simp only [t1_m4, t1_zip2, Gen.outside.PacketMask.or, Array.map_map]
    exact t1_map_congr _ _ _ fun x _ => t1_or_test x.1 x.2
  · have e : (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) s.avx (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) s.avx)
        (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) s.avx) (Gen.outside.u_CMP_TRUE_UQ (α := α))).lanes =
        Array.replicate 4 (Gen.outside.Lane.Bits (Gen.outside.ONES (α := α))) := t1_ones_lanes 4 _
    show (Array.map _ (Array.zip _ (Gen.outside.Instructions.u_mm256_cmp_pd (α := α) s.avx (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) s.avx)
        (Gen.outside.Instructions.u_mm256_setzero_pd (α := α) s.avx) (Gen.outside.u_CMP_TRUE_UQ (α := α))).lanes)) = _
    rw [e, t1_const_right 4 _ _ _ (by simpa [t1_m4] using h)]
    simp only [t1_m4, Gen.outside.PacketMask.not, Array.map_map]
    exact t1_map_congr _ _ _ fun x _ => t1_not_test x

/-- `bits`, `any` and `all` of every mask of four lanes are those of the packet mask read in the highest bit of each lane; `bits` is under 16. -/
theorem t1_m4_read (m : Gen.simd.v4.Mask α) (h : m.lanes.lanes.size = 4) :
    Gen.simd.v4.Mask.bits (α := α) m = Gen.outside.PacketMask.bits (α := α) (t1_high m) ∧
      (0 ≤ Gen.simd.v4.Mask.bits (α := α) m ∧ Gen.simd.v4.Mask.bits (α := α) m < 16) ∧
      Gen.simd.v4.Mask.any (α := α) m = Gen.outside.PacketMask.any (α := α) (t1_high m) ∧
      Gen.simd.v4.Mask.all (α := α) m = Gen.outside.PacketMask.all (α := α) (t1_high m) := by
  have e : Gen.outside.Instructions.u_mm256_movemask_pd (α := α) m.simd.avx m.lanes = (t1_pack (t1_high m).lanes.toList : Int) :=
    t1_packed (α := α) (t1_high m).lanes
  have n : (t1_high m).lanes.toList.length = 4 := by simp [t1_high, h]
  have lt := t1_pack_lt (t1_high m).lanes.toList
  rw [n] at lt
  have b : Gen.simd.v4.Mask.bits (α := α) m = (t1_pack (t1_high m).lanes.toList : Int) := by
    unfold Gen.simd.v4.Mask.bits
    rw [e]
    simp only
    rw [ite_eq_left ⟨by omega, by omega⟩]
    rfl
  refine ⟨b.trans (t1_packed (α := α) _).symm, by rw [b]; omega, ?_, ?_⟩
  · unfold Gen.simd.v4.Mask.any Gen.outside.PacketMask.any
    rw [e, ← Array.any_toList]
    have z := t1_pack_zero (t1_high m).lanes.toList
    cases c : (t1_high m).lanes.toList.any (fun x => x)
    · simp [z.2 c]
    · simp only [ne_eq, decide_eq_true_eq]
      intro k
      rw [z.1 (by exact_mod_cast k)] at c
      cases c
  · unfold Gen.simd.v4.Mask.all Gen.outside.PacketMask.all
    rw [e, ← Array.all_toList]
    have z := t1_pack_full (t1_high m).lanes.toList
    rw [n] at z
    rw [Bool.eq_iff_iff, ← z, decide_eq_true_eq]
    omega

/-- `select` takes, in each lane, the number of the first register where the highest bit of the mask is one, that of the second where it is zero. -/
theorem t1_v4_select (s t : Gen.outside.V3) (m : Gen.simd.v4.Mask α) (p q : Gen.outside.Packet α) (h : p.lanes.size = q.lanes.size) :
    Gen.simd.v4.V4.select (α := α) m (t1_v4 s p) (t1_v4 t q) = t1_v4 s (Gen.outside.Packet.select (α := α) (t1_high m) p q) := by
  refine congrArg (fun r => Gen.simd.v4.V4.mk ⟨r⟩ s) ?_
  simp only [t1_v4, Gen.outside.Register.of, Gen.outside.Packet.select, t1_high, Array.map_map]
  apply Array.ext
  · simp [h, Nat.min_comm]
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_zip, Function.comp_apply]
    split <;> rfl

end ProjModel.T1V4
