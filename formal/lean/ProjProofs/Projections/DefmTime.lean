import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjProofs.Projections.Defmodel

/-! # `defmodel` time functions: velocity, exponential relaxation, rows of a piecewise model -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC Real

/-- The velocity factor: negative before the reference epoch, zero at it, positive after, and it grows by one per
year. -/
theorem defm_velocity_sign (e : Epoch ℝ) (t t' : ℝ) :
    (TimeFunction.evaluate_at (.Velocity e) t < 0 ↔ t < e.decimal_year) ∧
    (TimeFunction.evaluate_at (.Velocity e) t = 0 ↔ t = e.decimal_year) ∧
    (0 < TimeFunction.evaluate_at (.Velocity e) t ↔ e.decimal_year < t) ∧
    TimeFunction.evaluate_at (.Velocity e) t' - TimeFunction.evaluate_at (.Velocity e) t = t' - t := by
  have h : ∀ s : ℝ, TimeFunction.evaluate_at (.Velocity e) s = s - e.decimal_year := fun _ => rfl
  simp only [h]
  refine ⟨sub_neg, sub_eq_zero, sub_pos, by ring⟩

private theorem exp_form (r : Epoch ℝ) (o : Option (Epoch ℝ)) (k b i f t : ℝ) :
    TimeFunction.evaluate_at (.Exponential r o k b i f) t =
      if t < r.decimal_year then b else
        i + (f - i) * (1 - exp (-((match o with | some e => min t e.decimal_year | none => t) - r.decimal_year) / k)) := by
  by_cases h : t < r.decimal_year
  · simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, h, if_true]
  · cases o <;> simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, h, if_false, num_add, num_sub, num_mul,
      num_neg, num_div, one_lit] <;> rfl

/-- Without `end_epoch`, from the reference epoch on, what is left to reach the final factor is the initial gap times
`exp (-(t - t0) / k)`; with a positive `k` it is never larger than the initial gap. -/
theorem defm_exponential_remaining (r : Epoch ℝ) (k b i f t : ℝ) (hk : 0 < k) (ht : r.decimal_year ≤ t) :
    f - TimeFunction.evaluate_at (.Exponential r none k b i f) t = (f - i) * exp (-(t - r.decimal_year) / k) ∧
    |f - TimeFunction.evaluate_at (.Exponential r none k b i f) t| ≤ |f - i| := by
  have e : f - TimeFunction.evaluate_at (.Exponential r none k b i f) t = (f - i) * exp (-(t - r.decimal_year) / k) := by
    rw [exp_form, if_neg (not_lt.mpr ht)]; ring
  refine ⟨e, ?_⟩
  rw [e, abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le

/-- With an `end_epoch` not before the reference epoch, the factor no longer moves after the end epoch. -/
theorem defm_exponential_after_end (r e : Epoch ℝ) (k b i f t : ℝ) (he : r.decimal_year ≤ e.decimal_year)
    (ht : e.decimal_year ≤ t) :
    TimeFunction.evaluate_at (.Exponential r (some e) k b i f) t =
      TimeFunction.evaluate_at (.Exponential r (some e) k b i f) e.decimal_year := by
  rw [exp_form, exp_form, if_neg (not_lt.mpr (he.trans ht)), if_neg (not_lt.mpr he)]
  simp only [min_eq_right ht, min_self]

/-- When the factor before the reference epoch equals the initial factor, the exponential time function has no jump:
it is continuous in the date (with or without an end epoch not before the reference epoch). -/
theorem defm_exponential_continuous (r : Epoch ℝ) (o : Option (Epoch ℝ)) (k i f : ℝ)
    (ho : ∀ e, o = some e → r.decimal_year ≤ e.decimal_year) :
    Continuous (TimeFunction.evaluate_at (.Exponential r o k i i f)) := by
  rw [show TimeFunction.evaluate_at (.Exponential r o k i i f) = _ from funext (exp_form r o k i i f)]
  cases o with
  | none =>
    refine Continuous.if ?_ continuous_const (by fun_prop)
    intro a ha
    have : a = r.decimal_year := by
      have h := frontier_lt_subset_eq (continuous_id) (continuous_const (y := r.decimal_year)) ha
      exact h
    subst this
    simp
  | some e =>
    refine Continuous.if ?_ continuous_const (by fun_prop)
    intro a ha
    have : a = r.decimal_year := by
      have h := frontier_lt_subset_eq (continuous_id) (continuous_const (y := r.decimal_year)) ha
      exact h
    subst this
    simp [min_eq_left (ho e rfl)]

/-- With rows in strictly increasing epochs, the piecewise factor at the epoch of any row but the last is the factor of
that row. (At the epoch of the last row `after_last` decides.) -/
theorem defm_piecewise_at_row (before after : Bound) (model : Array (EpochScaleFactor ℝ)) (i : ℤ) (h0 : 0 ≤ i)
    (h1 : i + 1 < model.size)
    (up : ∀ j k : ℤ, 0 ≤ j → j < k → k < model.size →
      (Rs.idx model j).epoch.decimal_year < (Rs.idx model k).epoch.decimal_year) :
    TimeFunction.evaluate_at (.Piecewise before after model) (Rs.idx model i).epoch.decimal_year =
      (Rs.idx model i).scale_factor := by
  have lt := up i (i + 1) h0 (by omega) h1
  have mono : ∀ j k : ℤ, 0 ≤ j → j ≤ k → k < model.size →
      (Rs.idx model j).epoch.decimal_year ≤ (Rs.idx model k).epoch.decimal_year := by
    intro j k a b c
    rcases eq_or_lt_of_le b with rfl | h
    · exact le_rfl
    · exact (up j k a h c).le
  show piecewise before after model _ = _
  rw [piecewise_between before after model i _ h0 h1 mono le_rfl lt, div_eq_iff (by linarith)]
  ring

private theorem bind_none_of {β γ : Type} (o : Option β) (k : β → Option γ) (h : ∀ b, k b = none) :
    (o >>= k) = none := by
  cases o with
  | none => rfl
  | some b => exact h b

private theorem ite_none_of {β : Type} {P : Prop} [Decidable P] {a b : Option β} (ha : a = none) (hb : b = none) :
    (if P then a else b) = none := by split_ifs <;> assumption

/-- On a geographic CRS too, the forward pass refuses every latitude more than `1e-10` rad outside the model extent,
whatever the longitude: there is no extrapolation in latitude. -/
theorem defm_forward_outside_latitude (self : Evaluator ℝ) (x y z t : ℝ) (hg : self.geographic = true)
    (ho : y < (self.model.extent.normalized true).miny - 1.0e-10 ∨
      (self.model.extent.normalized true).maxy + 1.0e-10 < y) :
    self.evaluate x y z t = none := by
  have hb : ∀ X m : ℝ, (bbox_check X y .Forward (self.model.extent.normalized true) 1.0e-10 m).1 = false := by
    intro X m
    have hn : ¬(((X ≥ (self.model.extent.normalized true).minx - 1.0e-10 ∧
        X ≤ (self.model.extent.normalized true).maxx + 1.0e-10) ∧
        y ≥ (self.model.extent.normalized true).miny - 1.0e-10) ∧
        y ≤ (self.model.extent.normalized true).maxy + 1.0e-10) := by
      rintro ⟨⟨_, c⟩, d⟩
      rcases ho with h | h <;> linarith
    simp only [bbox_check, id_run, num_ge, num_le, num_sub, num_add]
    rw [if_neg hn]
    rfl
  show self.forward x y z t .Forward = none
  unfold Evaluator.forward
  rw [hg]
  simp only [if_true]
  refine ite_none_of rfl (bind_none_of _ _ fun a => bind_none_of _ _ fun b => ?_)
  simp only [hb, Bool.false_eq_true, not_false_eq_true, if_true]

end ProjModel.Gen.projections.models.defmodel
