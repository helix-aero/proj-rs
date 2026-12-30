import ProjProofs.Core.T3Formulas
import ProjModel.Gen.engine.datum_ops.helmert_batch.s01

namespace ProjModel

open Gen.outside

noncomputable section

/-- `ln m` by the odd series in `s = (m−1)/(m+1)`, as `log_dd` sums it: `2(s + s³ Q(s²))`. -/
def t3LogSeries (m : ℝ) : ℝ :=
  let s := (m - 1) / (2 + (m - 1))
  2 * s + 2 * s ^ 3 * ((Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 11).reverse.toList.foldl
      (fun q c => s ^ 2 * q + c) (1 / 25))

/-- `log_dd` over `ℝ`, for one lane: all its compensation terms cancel exactly, the first part is the whole sum
`e·ln 2 + 2(s + s³ Q(s²))` and the second is zero. -/
theorem t3_log_dd_real (x : ℝ) : ∃ m e : ℝ, Gen.simd.math.centered_mantissa ⟨#[x]⟩ = (⟨#[m]⟩, ⟨#[e]⟩) ∧
    Gen.simd.math.log_dd ⟨#[x]⟩ = (⟨#[e * t3Ln2 + t3LogSeries m]⟩, ⟨#[0]⟩) := by
  obtain ⟨m0, e0, -, hc⟩ := t3_centered_real x
  refine ⟨_, _, hc, ?_⟩
  unfold Gen.simd.math.log_dd
  simp only [Id.run, bind, pure]
  rw [hc]
  generalize (if m0 > 1.4142135623730951 then m0 / 2 else m0) = m
  generalize (if m0 > 1.4142135623730951 then e0 + 1 else e0) = e
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  have e2 : (2.0 : ℝ) = 2 := by norm_num
  t3_ones [num_fma, t3_one_loop, Gen.simd.math.LN2_HI, Gen.simd.math.LN2_LO, num_ofScientific, e1, e2]
  have e3 : Rs.idx (Gen.fmath.ATANH_TAIL (α := ℝ)) 11 = (1 / 25 : ℝ) := by
    show (1.0 : ℝ) / 25.0 = 1 / 25
    norm_num
  rw [e3]
  unfold t3LogSeries t3Ln2
  dsimp only
  generalize m - 1 = f
  generalize hs : f / (2 + f) = s
  have hr : (-s * (2 + f) + f - s * (f - (2 + f - 2))) / (2 + f) = 0 := by
    by_cases h : 2 + f = 0
    · rw [h, div_zero]
    · have : s * (2 + f) = f := by rw [← hs]; exact div_mul_cancel₀ f h
      rw [show -s * (2 + f) + f - s * (f - (2 + f - 2)) = f - s * (2 + f) by ring, this, sub_self, zero_div]
  rw [hr, show s * s = s ^ 2 by ring]
  generalize List.foldl (fun q c => s ^ 2 * q + c) (1 / 25) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 11).reverse.toList = q
  refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 2 <;> ring_nf

/-- `powf` over `ℝ`, for one lane: with a positive normal base and `|y·L| ≤ 700`, where `L` is the logarithm that
`log_dd` gives, the exponential of `y·L` as `exp` computes it; in every other case the scalar power. -/
theorem t3_powf_real (x y : ℝ) :
    ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308 → |y| ≤ 1.7976931348623157e308 → ∃ (L : ℝ) (n : ℤ),
      Gen.simd.math.log_dd ⟨#[x]⟩ = (⟨#[L]⟩, ⟨#[0]⟩) ∧
      (|y * L| ≤ 700 → (round_even (y * L * 1.44269504088896338700) : ℝ) = n ∧
        Packet.powf ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[t3ExpPoly (y * L - n * t3Ln2) * 2 ^ n]⟩) ∧
      (700 < |y * L| → Packet.powf ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x ^ y]⟩)) ∧
    (¬ ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308) ∨ 1.7976931348623157e308 < |y| →
      Packet.powf ⟨#[x]⟩ ⟨#[y]⟩ = ⟨#[x ^ y]⟩) := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  have e0 : (0.0 : ℝ) = 0 := by norm_num
  have e7 : (700.0 : ℝ) = 700 := by norm_num
  constructor
  · intro hx hy
    obtain ⟨m, e, -, hd⟩ := t3_log_dd_real x
    generalize e * t3Ln2 + t3LogSeries m = L at hd
    obtain ⟨n, hn, hb⟩ := t3_round_even_real (y * L * 1.44269504088896338700)
    have hp : Gen.simd.math.positive_normal ⟨#[x]⟩ = ⟨#[true]⟩ := by rw [t3_positive_normal_real, decide_eq_true hx]
    refine ⟨L, n, hd, fun h => ⟨hn, ?_⟩, fun h => ?_⟩
    · obtain ⟨b1, b2⟩ := t3_turns_bound (y * L) n h hb
      unfold Packet.powf
      t3_ones [hp, hd, ite_true, num_fma, num_abs, num_ofScientific, hy, h, decide_true, Bool.and_self, Bool.not_true, e7,
        Gen.simd.math.INV_LN2, Gen.simd.math.LN2_HI, Gen.simd.math.LN2_LO, hn, t3_exp_reduced_real]
      rw [t3_scale_real _ n b1 b2, t3_one_patch2, ite_eq_right (by decide)]
      unfold t3Ln2
      congr 4
      ring_nf
    · have h' : ¬ |y * L| ≤ 700 := not_le.mpr h
      unfold Packet.powf
      t3_ones [hp, hd, ite_true, num_fma, num_abs, num_ofScientific, hy, h', decide_true, decide_false, Bool.and_false,
        Bool.not_false, e7, t3_exp_reduced_real, t3_one_scale, num_powf]
  · intro h
    obtain ⟨L, hd⟩ : ∃ L : ℝ, Gen.simd.math.log_dd (Packet.select (Gen.simd.math.positive_normal ⟨#[x]⟩) ⟨#[x]⟩
        (Packet.splat_like ⟨#[x]⟩ 1.0)) = (⟨#[L]⟩, ⟨#[0]⟩) := by
      rw [t3_positive_normal_real, t3_one_splat_like, t3_one_select]
      obtain ⟨m, e, -, hd⟩ := t3_log_dd_real (if decide ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308) = true
        then x else 1.0)
      exact ⟨_, hd⟩
    have hf : (decide ((2.2250738585072014e-308 : ℝ) ≤ x ∧ x ≤ 1.7976931348623157e308)
        && decide (|y| ≤ (1.7976931348623157e308 : ℝ))) = false := by
      rcases h with h | h
      · rw [decide_eq_false h]; rfl
      · rw [decide_eq_false (not_le.mpr h), Bool.and_false]
    unfold Packet.powf
    dsimp only
    rw [hd, t3_positive_normal_real]
    t3_ones [num_fma, num_abs, num_ofScientific, hf, Bool.false_and, Bool.not_false, t3_exp_reduced_real, t3_one_scale,
      num_powf, ite_true]

/-- The angle in the first half quadrant that `atan2` computes from the quotient `t` of the smaller by the larger number. -/
def t3HalfAngle (t : ℝ) : ℝ :=
  if 0.66 ≤ t then t3AtanRational ((t - 1) / (t + 1)) + 6.1232339957367660359e-17 * 0.5 + Real.pi / 4 else t3AtanRational t

/-- What `atan2` puts together before it copies the sign of `y`. -/
def t3Atan2Core (y x : ℝ) : ℝ :=
  if |x| < |y| then
    (if x < 0 then t3HalfAngle (|x| / |y|) else -t3HalfAngle (|x| / |y|)) + 6.1232339957367660359e-17 + 1.5707963267948965580
  else if x < 0 then -t3HalfAngle (|y| / |x|) + 1.2246467991473531772e-16 + 3.1415926535897931160
  else t3HalfAngle (|y| / |x|)

/-- `atan2` over `ℝ`, for one lane: the octant is chosen by the larger of `|x|` and `|y|` and by the sign of `x`, the angle
comes from the rational of `atan`, the sign from `y`; numbers beyond the largest `f64` go to the scalar function. -/
theorem t3_atan2_real (y x : ℝ) : Packet.atan2 ⟨#[y]⟩ ⟨#[x]⟩ =
    ⟨#[if |y| ≤ 1.7976931348623157e308 ∧ |x| ≤ 1.7976931348623157e308 then
      (if y < 0 then -|t3Atan2Core y x| else |t3Atan2Core y x|) else Complex.arg ⟨x, y⟩]⟩ := by
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  have e0 : (0.0 : ℝ) = 0 := by norm_num
  have h4 : (Rs.fracPi4 : ℝ) = Real.pi / 4 := by
    show Real.pi / (4.0 : ℝ) = Real.pi / 4
    norm_num
  unfold Packet.atan2
  t3_ones [t3_atan_rational_real, num_abs, num_atan2, num_copysign, num_eq, num_ofScientific, e0, e1, h4,
    Gen.simd.math.ATAN_SMALL, Gen.simd.math.PIO2_MID, Gen.simd.math.PIO2_HI, Gen.simd.math.PI_HI, Gen.simd.math.PI_LO,
    decide_eq_true_eq, ge_iff_le, gt_iff_lt]
  have hs : (Num.isSignNegative x) = decide (x < 0) := rfl
  rw [hs]
  by_cases hf : |y| ≤ 1.7976931348623157e308 ∧ |x| ≤ 1.7976931348623157e308
  · rw [ite_eq_left hf]
    simp only [hf.1, hf.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
    have ht : (if (decide (|y| = 0) && decide (|x| = 0)) = true then (0 : ℝ) else
        (if |x| < |y| then |x| else |y|) / (if |x| < |y| then |y| else |x|))
        = (if |x| < |y| then |x| else |y|) / (if |x| < |y| then |y| else |x|) := by
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp [h.1, h.2]
      · rfl
    rw [ht]
    congr 2
    unfold t3Atan2Core t3HalfAngle
    by_cases h1 : |x| < |y| <;> by_cases h2 : x < 0 <;>
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    all_goals
      split_ifs <;> first | rfl | norm_num
  · rw [ite_eq_right hf]
    have : (decide (|y| ≤ 1.7976931348623157e308) && decide (|x| ≤ (1.7976931348623157e308 : ℝ))) = false := by
      rw [← Bool.decide_and]; exact decide_eq_false hf
    rw [this]; rfl

/-- Over `ℝ` the one-lane kernels of `helmert` are the scalar formulas: the fused operations change nothing. -/
theorem t3_helmert_point (f : Gen.engine.datum_ops.helmert_batch.Forward ℝ)
    (g : Gen.engine.datum_ops.helmert_batch.Inverse ℝ) (x y z : ℝ) :
    Gen.engine.datum_ops.helmert_batch.Forward.lanes f ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ ⟨#[z]⟩ =
      some (⟨#[(Gen.engine.datum_ops.helmert_batch.Forward.point f x y z).1]⟩,
        ⟨#[(Gen.engine.datum_ops.helmert_batch.Forward.point f x y z).2.1]⟩,
        ⟨#[(Gen.engine.datum_ops.helmert_batch.Forward.point f x y z).2.2]⟩) ∧
    Gen.engine.datum_ops.helmert_batch.Inverse.lanes g ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ ⟨#[z]⟩ =
      some (⟨#[(Gen.engine.datum_ops.helmert_batch.Inverse.point g x y z).1]⟩,
        ⟨#[(Gen.engine.datum_ops.helmert_batch.Inverse.point g x y z).2.1]⟩,
        ⟨#[(Gen.engine.datum_ops.helmert_batch.Inverse.point g x y z).2.2]⟩) := by
  constructor
  · unfold Gen.engine.datum_ops.helmert_batch.Forward.lanes Gen.engine.datum_ops.helmert_batch.Forward.point
      Gen.engine.datum_ops.helmert_batch.Fixed.forward
    t3_ones [num_fma]
    refine congrArg some (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> congr 2 <;> ring_nf
  · unfold Gen.engine.datum_ops.helmert_batch.Inverse.lanes Gen.engine.datum_ops.helmert_batch.Inverse.point
      Gen.engine.datum_ops.helmert_batch.Fixed.inverse
    t3_ones [num_fma]
    refine congrArg some (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> congr 2 <;> ring_nf

end
end ProjModel
