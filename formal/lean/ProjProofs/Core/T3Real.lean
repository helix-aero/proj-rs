import ProjProofs.Core.T3Branch

namespace ProjModel

open Gen.outside

/-! ## Packets of one lane -/

section one
variable {α : Type} [Num α] (x y z v : α) (b c : Bool)

theorem t3_one_add : Packet.add ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x + y]⟩ := by simp [Packet.add, Packet.with']
theorem t3_one_sub : Packet.sub ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x - y]⟩ := by simp [Packet.sub, Packet.with']
theorem t3_one_mul : Packet.mul ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x * y]⟩ := by simp [Packet.mul, Packet.with']
theorem t3_one_div : Packet.div ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x / y]⟩ := by simp [Packet.div, Packet.with']
theorem t3_one_max : Packet.max' ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[if x > y then x else y]⟩ := by simp [Packet.max', Packet.with']
theorem t3_one_min : Packet.min' ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[if x < y then x else y]⟩ := by simp [Packet.min', Packet.with']
theorem t3_one_copysign : Packet.copysign ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[Num.copysign x y]⟩ := by simp [Packet.copysign, Packet.with']
theorem t3_one_neg : Packet.neg ⟨#[x]⟩ = ⟨#[-x]⟩ := by simp [Packet.neg, Packet.each]
theorem t3_one_abs : Packet.abs ⟨#[x]⟩ = ⟨#[Num.abs x]⟩ := by simp [Packet.abs, Packet.each]
theorem t3_one_sqrt : Packet.sqrt ⟨#[x]⟩ = ⟨#[Num.sqrt x]⟩ := by simp [Packet.sqrt, Packet.each]
theorem t3_one_floor : Packet.floor ⟨#[x]⟩ = ⟨#[Num.floor x]⟩ := by simp [Packet.floor, Packet.each]
theorem t3_one_round : Packet.round ⟨#[x]⟩ = ⟨#[round_even x]⟩ := by simp [Packet.round, Packet.each]
theorem t3_one_fma : Packet.mul_add ⟨#[x]⟩ ⟨#[y]⟩ ⟨#[z]⟩ = ⟨#[Num.fma x y z]⟩ := by simp [Packet.mul_add]
theorem t3_one_select : Packet.select ⟨#[b]⟩ ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[if b = true then x else y]⟩ := by simp [Packet.select]
theorem t3_one_splat_like : Packet.splat_like ⟨#[x]⟩ v = ⟨#[v]⟩ := by simp [Packet.splat_like]
theorem t3_one_splat : Packet.splat ⟨((1 : Nat) : Int)⟩ v = ⟨#[v]⟩ := by simp [Packet.splat]
theorem t3_one_zero : Packet.zero (α := α) ⟨((1 : Nat) : Int)⟩ = ⟨#[0.0]⟩ := by simp [Packet.zero]
theorem t3_one_lt : Packet.lt ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[decide (x < y)]⟩ := by simp [Packet.lt, Packet.test]
theorem t3_one_le : Packet.le ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[decide (x ≤ y)]⟩ := by simp [Packet.le, Packet.test]
theorem t3_one_gt : Packet.gt ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[decide (x > y)]⟩ := by simp [Packet.gt, Packet.test]
theorem t3_one_ge : Packet.ge ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[decide (x ≥ y)]⟩ := by simp [Packet.ge, Packet.test]
theorem t3_one_eq : Packet.eq ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[decide (Num.eq x y)]⟩ := by simp [Packet.eq, Packet.test]
theorem t3_one_finite : Packet.is_finite ⟨#[x]⟩ = ⟨#[decide (Num.abs x ≤ (1.7976931348623157e308 : α))]⟩ := by
  simp [Packet.is_finite]
theorem t3_one_sign : Packet.sign_mask ⟨#[x]⟩ = ⟨#[Num.isSignNegative x]⟩ := by simp [Packet.sign_mask]
theorem t3_one_not : PacketMask.not (α := α) ⟨#[b]⟩ = ⟨#[!b]⟩ := by simp [PacketMask.not]
theorem t3_one_and : PacketMask.and (α := α) ⟨#[b]⟩ ⟨#[c]⟩ = ⟨#[b && c]⟩ := by simp [PacketMask.and]
theorem t3_one_or : PacketMask.or (α := α) ⟨#[b]⟩ ⟨#[c]⟩ = ⟨#[b || c]⟩ := by simp [PacketMask.or]
theorem t3_one_all : PacketMask.all (α := α) ⟨#[b]⟩ = b := by simp [PacketMask.all]
theorem t3_one_any : PacketMask.any (α := α) ⟨#[b]⟩ = b := by simp [PacketMask.any]
theorem t3_one_patch2 (f : α → α → α) :
    Gen.simd.math.patch2 ⟨#[x]⟩ ⟨#[y]⟩ ⟨#[z]⟩ ⟨#[b]⟩ f = ⟨#[if b = true then f x y else z]⟩ := by
  rw [t3_patch2_eq, t3_patch2_lanes_eq]
  congr 1
  apply Array.ext
  · simp
  · intro k h1 h2
    simp at h1; subst h1; simp
theorem t3_one_patch (f : α → α) : Gen.simd.math.patch ⟨#[x]⟩ ⟨#[z]⟩ ⟨#[b]⟩ f = ⟨#[if b = true then f x else z]⟩ :=
  t3_one_patch2 x x z b (fun x _ => f x)

theorem t3_one_horner (x z : α) (l : Array α) (s : α) :
    (forIn (m := Id) l (⟨#[s]⟩ : Packet α) fun c q => ForInStep.yield (Packet.mul_add ⟨#[z]⟩ q (Packet.splat_like ⟨#[x]⟩ c)))
      = ⟨#[l.toList.foldl (fun q c => Num.fma z q c) s]⟩ := by
  rw [t3_for_fold]
  exact (t3_foldl_map (fun q : α => (⟨#[q]⟩ : Packet α)) (fun q c => Num.fma z q c) _
    (fun q c => by rw [t3_one_splat_like, t3_one_fma]) _ _).symm

end one

/-- Computes an instruction on packets of one lane. -/
macro "t3_ones" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [t3_one_add, t3_one_sub, t3_one_mul,
  t3_one_div, t3_one_max, t3_one_min, t3_one_copysign, t3_one_neg, t3_one_abs, t3_one_sqrt, t3_one_floor, t3_one_round,
  t3_one_fma, t3_one_select, t3_one_splat_like, t3_one_splat, t3_one_zero, t3_one_lt, t3_one_le, t3_one_gt, t3_one_ge,
  t3_one_eq, t3_one_finite, t3_one_sign, t3_one_not, t3_one_and, t3_one_or, t3_one_all, t3_one_any, t3_one_patch,
  t3_one_patch2, t3_one_horner, $ts,*])

/-! ## The lanes over `ℝ` -/

noncomputable section

theorem t3_estrin4_real (x a b c d e : ℝ) : Gen.simd.math.estrin4 ⟨#[x]⟩ #[a, b, c, d, e]
    = ⟨#[a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4]⟩ := by
  unfold Gen.simd.math.estrin4
  t3_ones [num_fma]
  simp [Rs.idx]
  ring

theorem t3_estrin5_real (x a b c d e f : ℝ) : Gen.simd.math.estrin5 ⟨#[x]⟩ #[a, b, c, d, e, f]
    = ⟨#[a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + f * x ^ 5]⟩ := by
  unfold Gen.simd.math.estrin5
  t3_ones [num_fma]
  simp [Rs.idx]
  ring

theorem t3_estrin5_monic_real (x a b c d e : ℝ) : Gen.simd.math.estrin5_monic ⟨#[x]⟩ #[a, b, c, d, e]
    = ⟨#[a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 + x ^ 5]⟩ := by
  unfold Gen.simd.math.estrin5_monic
  t3_ones [num_fma]
  simp [Rs.idx]
  ring

theorem t3_estrin12_real (x a b c d e f g h i j k l : ℝ) :
    Gen.simd.math.estrin12 ⟨#[x]⟩ #[a, b, c, d, e, f, g, h, i, j, k, l] = ⟨#[a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4
      + f * x ^ 5 + g * x ^ 6 + h * x ^ 7 + i * x ^ 8 + j * x ^ 9 + k * x ^ 10 + l * x ^ 11]⟩ := by
  unfold Gen.simd.math.estrin12
  t3_ones [num_fma]
  simp [Rs.idx]
  ring

/-- `hypot` over `ℝ` is the exact length of the vector, on each lane and on both sides of its overflow test. -/
theorem t3_hypot_real (x y : ℝ) : Packet.hypot ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[√(x ^ 2 + y ^ 2)]⟩ := by
  unfold Packet.hypot
  t3_ones [num_fma, num_hypot, num_abs, num_sqrt]
  have key : (if |x| > |y| then |x| else |y|) * (if |x| > |y| then |x| else |y|)
      + (if |x| < |y| then |x| else |y|) * (if |x| < |y| then |x| else |y|) = x ^ 2 + y ^ 2 := by
    rw [← sq_abs x, ← sq_abs y]
    rcases lt_trichotomy |x| |y| with h | h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
    · rw [h]; simp only [gt_iff_lt, lt_irrefl, ite_false]; ring
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
  rw [key, ite_self]

theorem t3_log1p_from_real (u a l : ℝ) :
    Gen.simd.math.log1p_from ⟨#[u]⟩ ⟨#[a]⟩ ⟨#[l]⟩ = ⟨#[if a = 1 then u else l * (u / (a - 1))]⟩ := by
  unfold Gen.simd.math.log1p_from
  t3_ones [num_eq]
  norm_num

theorem t3_positive_normal_real (x : ℝ) : Gen.simd.math.positive_normal ⟨#[x]⟩
    = ⟨#[decide ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308)]⟩ := by
  unfold Gen.simd.math.positive_normal
  t3_ones []
  rw [Bool.decide_and]

theorem t3_add_one_real (x : ℝ) : Packet.add_one ⟨#[x]⟩ = ⟨#[x + 1]⟩ := by
  unfold Packet.add_one; t3_ones [num_ofScientific]; norm_num

/-- `P(z²) / Q(z²)` of Cephes: what `atan_rational` multiplies `z³` with. -/
def t3AtanQuotient (s : ℝ) : ℝ :=
  (-6.485021904942025371773e1 + -1.228866684490136173410e2 * s + -7.500855792314704667340e1 * s ^ 2
    + -1.615753718733365076637e1 * s ^ 3 + -8.750608600031904122785e-1 * s ^ 4)
  / (1.945506571482613964425e2 + 4.853903996359136964868e2 * s + 4.328810604912902668951e2 * s ^ 2
    + 1.650270098316988542046e2 * s ^ 3 + 2.485846490142306297962e1 * s ^ 4 + s ^ 5)

/-- `atan_rational` over `ℝ`: `z + z³ P(z²)/Q(z²)`. -/
def t3AtanRational (z : ℝ) : ℝ := t3AtanQuotient (z ^ 2) * z ^ 3 + z

theorem t3_atan_rational_real (z : ℝ) : Gen.simd.math.atan_rational ⟨#[z]⟩ = ⟨#[t3AtanRational z]⟩ := by
  unfold Gen.simd.math.atan_rational Gen.simd.math.ATAN_P Gen.simd.math.ATAN_Q
  t3_ones [t3_estrin4_real, t3_estrin5_monic_real, num_fma]
  unfold t3AtanRational t3AtanQuotient
  rw [show z * (z * z) = z ^ 3 by ring, show z * z = z ^ 2 by ring]

end
end ProjModel
