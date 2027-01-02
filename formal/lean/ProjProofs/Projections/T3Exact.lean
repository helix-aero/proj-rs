import ProjProofs.Projections.T3Somerc
import ProjProofs.Projections.T3TmercInv
import ProjModel.Gen.merc.batch.s05
import ProjModel.Gen.merc.batch.s07
import ProjModel.Gen.tmerc.batch.s04
import ProjModel.Gen.lcc.batch.s05
import ProjModel.Gen.engine.cart_batch.s04

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α]

/-- The three helpers of `somerc` and `sterea`, written with the functions of the packet. -/
theorem t3_helpers (tok : PacketToken) (p : Packet α) (r : α) :
    Gen.projections.ellip.somerc_batch.vector.isometric tok p
      = ((Packet.splat tok Rs.fracPi4).add ((Packet.splat tok 0.5).mul p)).tan.log ∧
    Gen.projections.ellip.somerc_batch.vector.log_ratio tok p
      = (((Packet.splat tok 1.0).add p).div ((Packet.splat tok 1.0).sub p)).log ∧
    Gen.projections.sterea.sterea_batch.vector.srat tok p r
      = (((Packet.splat tok 1.0).sub p).div ((Packet.splat tok 1.0).add p)).powf (Packet.splat tok r) := ⟨rfl, rfl, rfl⟩

end

noncomputable section

theorem t3_rounds : (Rs.rangeI 0 (Gen.tmerc.ORDER (α := ℝ) - 1)).reverse.toList = [4, 3, 2, 1, 0] := by
  simp [Rs.rangeI, Gen.tmerc.ORDER, List.range_succ]

theorem t3_sin_steps (θ : ℝ) : Real.sin (2 * θ) = 2 * Real.cos θ * Real.sin θ ∧
    ∀ k : ℕ, Real.sin ((k + 2) * θ) = 2 * Real.cos θ * Real.sin ((k + 1) * θ) - Real.sin (k * θ) := by
  constructor
  · rw [Real.sin_two_mul]; ring
  · intro k
    have a : ((k : ℝ) + 2) * θ = (k + 1) * θ + θ := by ring
    have b : (k : ℝ) * θ = (k + 1) * θ - θ := by ring
    rw [a, b, Real.sin_add, Real.sin_sub]; ring

/-- `gatg` over `ℝ`, for one lane, at the cosine and sine of an angle `θ` (twice the latitude in the program): the latitude
plus the sine series `Σ p_k sin(kθ)` for `k` from 1 to 6. -/
theorem t3_gatg_real (p : Array ℝ) (b θ : ℝ) :
    Gen.tmerc.batch.vector.gatg ⟨((1 : Nat) : Int)⟩ p ⟨#[b]⟩ ⟨#[Real.cos θ]⟩ ⟨#[Real.sin θ]⟩
      = ⟨#[b + ∑ k ∈ Finset.range 6, Rs.idx p k * Real.sin ((k + 1) * θ)]⟩ := by
  unfold Gen.tmerc.batch.vector.gatg
  simp only [Id.run, bind, pure]
  have hr : (Rs.rangeI 0 (Gen.tmerc.ORDER (α := ℝ) - 1)).reverse.toList = [4, 3, 2, 1, 0] := t3_rounds
  have ho : Gen.tmerc.ORDER (α := ℝ) - 1 = 5 := by decide
  rw [t3_for_fold, hr, ho]
  simp only [List.foldl_cons, List.foldl_nil]
  t3_ones [num_fma, num_ofScientific]
  obtain ⟨h1, h2⟩ := t3_sin_steps θ
  have s2 := h2 0
  have s3 := h2 1
  have s4 := h2 2
  have s5 := h2 3
  have s6 := h2 4
  norm_num at s2 s3 s4 s5 s6
  congr 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [s6, s5, s4, s3, s2]
  ring

/-- Over `ℝ` the one-lane `clenshaw_complex` of the packet is the scalar `clenshaw_complex` of `tmerc`, whose value is the
Krüger series: the fused operations and the other order of the sums change nothing. -/
theorem t3_clenshaw_real (a : Array ℝ) (s c sh ch : ℝ) :
    Gen.tmerc.batch.vector.clenshaw_complex ⟨((1 : Nat) : Int)⟩ a ⟨#[s]⟩ ⟨#[c]⟩ ⟨#[sh]⟩ ⟨#[ch]⟩
      = (⟨#[(Gen.tmerc.clenshaw_complex a s c sh ch).1]⟩, ⟨#[(Gen.tmerc.clenshaw_complex a s c sh ch).2]⟩) := by
  unfold Gen.tmerc.batch.vector.clenshaw_complex Gen.tmerc.clenshaw_complex
  simp only [Id.run, bind, pure]
  rw [t3_for_fold, t3_for_fold, t3_rounds]
  simp only [List.foldl_cons, List.foldl_nil]
  have ho : Gen.tmerc.ORDER (α := ℝ) - 1 = 5 := by decide
  t3_ones [num_fma, num_ofScientific, ho]
  have e0 : (0.0 : ℝ) = 0 := by norm_num
  have e2 : (2.0 : ℝ) = 2 := by norm_num
  rw [e0, e2]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> refine congrArg (fun v : ℝ => (⟨#[v]⟩ : Packet ℝ)) ?_ <;> ring

/-! ## What the kernels refuse -/

theorem t3_guard_none {β : Type} (c : Prop) [Decidable c] (r : β) : (if ¬ c then none else some r) = none ↔ ¬ c := by
  split <;> simp_all

theorem t3_guard3_none {β : Type} (c : Prop) [Decidable c] (r : β) : (if c then some r else none) = none ↔ ¬ c := by
  split <;> simp_all

theorem t3_latitude_one (y : ℝ) : Gen.simd.kernels.latitude_in_domain ⟨((1 : Nat) : Int)⟩ ⟨#[y]⟩
    = ⟨#[decide (|y| ≤ 1.7976931348623157e308) && decide (|y| ≤ Real.pi / 2 + 1.0e-12)]⟩ := by
  unfold Gen.simd.kernels.latitude_in_domain
  t3_ones [num_abs, fracPi2_real]

theorem t3_latitude_max (y : ℝ) (h : |y| ≤ Real.pi / 2 + (1.0e-12 : ℝ)) : |y| ≤ 1.7976931348623157e308 := by
  have : Real.pi / 2 + (1.0e-12 : ℝ) ≤ 3 := by have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  exact h.trans (this.trans (by norm_num))

/-- A lane that the forward `merc` refuses, on the sphere and on every ellipsoid: a latitude more than `1e-12` beyond a
pole or a longitude above the largest `f64`, and no other. -/
theorem t3_merc_forward_refuses (l : Gen.merc.Mercator ℝ) (x y : ℝ) :
    Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ = none ↔
      Real.pi / 2 + 1.0e-12 < |y| ∨ 1.7976931348623157e308 < |x| := by
  unfold Gen.merc.batch.vector.forward_rad
  simp only [Id.run, bind, pure]
  rw [t3_guard_none, t3_latitude_one]
  t3_ones [num_abs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (lt_of_not_ge fun h' => absurd (t3_latitude_max y h') (not_le.mpr h))
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inr h)
    · exact .inr h

/-- A lane that the forward `tmerc` refuses: a latitude more than `1e-12` beyond a pole or a longitude above the largest
`f64`, and no other (too far from the central meridian it gives `NaN`, not none). -/
theorem t3_tmerc_forward_refuses (l : Gen.tmerc.Tmerc ℝ) (x y : ℝ) :
    Gen.tmerc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ = none ↔
      Real.pi / 2 + 1.0e-12 < |y| ∨ 1.7976931348623157e308 < |x| := by
  unfold Gen.tmerc.batch.vector.forward_rad
  simp only [Id.run, bind, pure]
  rw [t3_guard_none, t3_latitude_one]
  t3_ones [num_abs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (lt_of_not_ge fun h' => absurd (t3_latitude_max y h') (not_le.mpr h))
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inr h)
    · exact .inr h

/-- A lane that the inverse `merc` on the unit sphere refuses: a coordinate above the largest `f64`, and no other. -/
theorem t3_merc_inverse_refuses (l : Gen.merc.Mercator ℝ) (x y : ℝ) :
    Gen.merc.batch.vector.inverse_unit l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ = none ↔
      1.7976931348623157e308 < |x| ∨ 1.7976931348623157e308 < |y| := by
  unfold Gen.merc.batch.vector.inverse_unit
  simp only [Id.run, bind, pure]
  rw [t3_guard_none]
  t3_ones [num_abs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le]

/-- A lane that the forward `cart` refuses: a coordinate above the largest `f64`, and no other. -/
theorem t3_cart_forward_refuses (l : Gen.ellipsoid.Ellipsoid ℝ) (x y z : ℝ) :
    Gen.engine.cart_batch.vector.forward l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ ⟨#[z]⟩ = none ↔
      1.7976931348623157e308 < |x| ∨ 1.7976931348623157e308 < |y| ∨ 1.7976931348623157e308 < |z| := by
  unfold Gen.engine.cart_batch.vector.forward
  simp only [Id.run, bind, pure]
  rw [t3_guard_none]
  t3_ones [num_abs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le, or_assoc]

/-- A lane that the forward `lcc` refuses: a longitude above the largest `f64`, a latitude beyond a pole, or closer to a
pole than `EPS10`, and no other. -/
theorem t3_lcc_forward_refuses (l : Gen.lcc.Lcc ℝ) (x y : ℝ) :
    Gen.lcc.batch.vector.forward l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ = none ↔
      Real.pi / 2 + 1.0e-12 < |y * Gen.simd.kernels.DEG_TO_RAD| ∨
      1.7976931348623157e308 < |x * Gen.simd.kernels.DEG_TO_RAD| ∨
      |(|y * Gen.simd.kernels.DEG_TO_RAD| - Real.pi / 2)| < Gen.lcc.EPS10 := by
  unfold Gen.lcc.batch.vector.forward
  simp only [Id.run, bind, pure]
  rw [t3_guard_none, t3_one_splat, t3_one_mul, t3_one_mul, t3_latitude_one]
  t3_ones [num_abs, fracPi2_real]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
  constructor
  · rintro (((h | h) | h) | h)
    · exact .inl (lt_of_not_ge fun h' => absurd (t3_latitude_max _ h') (not_le.mpr h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-- A lane that the inverse `tmerc` refuses: scaled coordinates above the largest `f64`, or a scaled easting beyond
`CE_LIMIT` (150 degrees from the central meridian), and no other. -/
theorem t3_tmerc_inverse_refuses (l : Gen.tmerc.Tmerc ℝ) (x y : ℝ) :
    Gen.tmerc.batch.vector.inverse l ⟨((1 : Nat) : Int)⟩ ⟨#[x]⟩ ⟨#[y]⟩ = none ↔
      1.7976931348623157e308 < |(x - l.x0) * l.ra| ∨ 1.7976931348623157e308 < |(y - l.y0) * l.ra| ∨
        Gen.tmerc.CE_LIMIT < |(x - l.x0) * l.ra / l.qn| := by
  unfold Gen.tmerc.batch.vector.inverse
  simp only [Id.run, bind, pure]
  rw [t3_guard_none]
  t3_ones [num_abs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le, or_assoc]

end
end ProjModel
