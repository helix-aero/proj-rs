import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.fmath
import ProjModel.Gen.projmath

/-! # `fmath` and `projmath`: Horner, Estrin, the glibc `atanh` -/

namespace ProjModel.Gen

open Real LemmasB

set_option linter.all false

/-- The nine-term Estrin scheme is the polynomial of degree 8 with these coefficients. -/
theorem fmath.estrin9_eq (x c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) :
    fmath.estrin9 x #[c0, c1, c2, c3, c4, c5, c6, c7, c8] =
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 := by
  have h : fmath.estrin9 x #[c0, c1, c2, c3, c4, c5, c6, c7, c8] =
      ((c0 + c1 * x) + (x * x) * (c2 + c3 * x)) + ((x * x) * (x * x)) * ((c4 + c5 * x) + (x * x) * (c6 + c7 * x))
        + (((x * x) * (x * x)) * ((x * x) * (x * x))) * c8 := rfl
  rw [h]; ring

/-- The six-term Estrin scheme is the polynomial of degree 5 with these coefficients. -/
theorem fmath.estrin6_eq (x c0 c1 c2 c3 c4 c5 : ℝ) :
    fmath.estrin6 x #[c0, c1, c2, c3, c4, c5] =
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 := by
  have h : fmath.estrin6 x #[c0, c1, c2, c3, c4, c5] =
      ((c0 + c1 * x) + (x * x) * (c2 + c3 * x)) + ((x * x) * (x * x)) * (c4 + c5 * x) := rfl
  rw [h]; ring

/-- The copy of glibc's formula is the mathematical `atanh` from `2^-28` up to 1 in absolute value. -/
theorem fmath.atanh_libm_eq (x : ℝ) (h0 : 3.725290298461914e-9 ≤ |x|) (h1 : |x| < 1) :
    fmath.atanh_libm x = log ((1 + x) / (1 - x)) / 2 := by
  have pos : 0 < 1 - |x| := by linarith
  have ax : 0 ≤ |x| := abs_nonneg x
  have val : ∀ t : ℝ, t = log ((1 + |x|) / (1 - |x|)) / 2 →
      (if x < 0 then -|t| else |t|) = log ((1 + x) / (1 - x)) / 2 := by
    intro t ht
    have tn : 0 ≤ t := by
      rw [ht]
      have : 1 ≤ (1 + |x|) / (1 - |x|) := by rw [le_div_iff₀ pos]; linarith
      exact div_nonneg (log_nonneg this) (by norm_num)
    rw [abs_of_nonneg tn, ht]
    split
    · rename_i n
      rw [abs_of_neg n, ← sub_eq_add_neg, sub_neg_eq_add]
      have : (1 + x) / (1 - x) = ((1 - x) / (1 + x))⁻¹ := by rw [inv_div]
      rw [this, log_inv]; ring
    · rename_i n
      rw [abs_of_nonneg (not_lt.1 n)]
  have tiny : ¬ |x| < 3.725290298461914e-9 := not_lt.2 h0
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold fmath.atanh_libm
  num_goal
  simp only [Id.run, if_neg tiny, one, half]
  by_cases hh : |x| < 1 / 2
  · simp only [if_pos hh]
    apply val
    have e : 1 + (|x| + |x| + (|x| + |x|) * |x| / (1 - |x|)) = (1 + |x|) / (1 - |x|) := by
      field_simp; ring
    rw [e]; ring
  · simp only [if_neg hh, if_pos h1]
    apply val
    have e : 1 + (|x| + |x|) / (1 - |x|) = (1 + |x|) / (1 - |x|) := by
      field_simp; ring
    rw [e]; ring

/-- `atanh_small` answers exactly below 0.1 in absolute value, and is odd there. -/
theorem fmath.atanh_small_odd (x : ℝ) :
    fmath.atanh_small (-x) = (fmath.atanh_small x).map (fun y => -y) := by
  unfold fmath.atanh_small
  num_goal
  rw [abs_neg, neg_mul_neg]
  split
  · simp only [Option.map_some, Option.some.injEq]; ring
  · rfl

/-- `aatan2` of `projmath` is 0 near the origin, and elsewhere an angle in `(-π, π]`. -/
theorem projmath.aatan2_range (n d : ℝ) : -π < projmath.aatan2 n d ∧ projmath.aatan2 n d ≤ π := by
  unfold projmath.aatan2
  num_goal
  split
  · exact ⟨by linarith [pi_pos], pi_pos.le⟩
  · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- The Horner loop of `polyval` is the sum `p₀ + p₁ x + … + pₙ xⁿ`. -/
theorem projmath.polyval_eq (x : ℝ) (p : Array ℝ) (n : ℕ) (hn : n < Rs.loopFuel) :
    projmath.polyval x p (n : Int) = ∑ i ∈ Finset.range (n + 1), Rs.idx p (i : Int) * x ^ i := by
  have small : Rs.loopFuel < 2 ^ 64 :=
    lt_of_lt_of_le (show Rs.loopFuel < 2 ^ 20 by decide) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  unfold projmath.polyval
  generalize Rs.loopFuel = F at hn small ⊢
  have wrap : ∀ k : ℕ, k < F → Rs.wrapU 64 (k : Int) = (k : Int) := by
    intro k hk
    have : (k : Int) < 2 ^ 64 := by
      have : k < 2 ^ 64 := by omega
      exact_mod_cast this
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) this
  have loop : ∀ (l : List ℕ) (k : ℕ) (y : ℝ), k ≤ l.length → k < F →
      (Id.run (forIn l ((k : Int), y) fun _ (s : Int × ℝ) =>
        if ¬ (s.1 > 0) then pure (ForInStep.done (s.1, s.2))
        else pure (ForInStep.yield (s.1 - 1, s.2 * x + Rs.idx p (Rs.wrapU 64 (s.1 - 1)))))).2 =
        y * x ^ k + ∑ i ∈ Finset.range k, Rs.idx p (i : Int) * x ^ i := by
    intro l
    induction l with
    | nil =>
      intro k y h _
      have : k = 0 := by simpa using h
      subst this
      simp only [List.forIn_nil, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, add_zero]
      rfl
    | cons a l ih =>
      intro k y h hk
      rw [List.forIn_cons]
      cases k with
      | zero =>
        have z : ¬ (((0 : ℕ) : Int) > 0) := by omega
        simp only [z, not_false_eq_true, if_true, pure_bind, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
          add_zero]
        rfl
      | succ k =>
        have pos : ((k + 1 : ℕ) : Int) > 0 := by omega
        have dec : ((k + 1 : ℕ) : Int) - 1 = (k : Int) := by omega
        have hk' : k < F := by omega
        simp only [pos, not_true_eq_false, if_false, pure_bind, dec, wrap k hk']
        rw [ih k _ (by simpa using h) hk', Finset.sum_range_succ]
        ring
  have nn : ¬ (n : Int) < 0 := by omega
  have l := loop (List.range' 0 F) n (Rs.idx p (n : Int)) (by simpa using hn.le) hn
  rw [Finset.sum_range_succ, add_comm, ← l]
  simp only [if_neg nn, wrap n hn, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, if_true]
  have out : ∀ m : Id (Int × ℝ), Id.run (m >>= fun s => pure s.2) = (Id.run m).2 := fun _ => rfl
  exact out _

end ProjModel.Gen
