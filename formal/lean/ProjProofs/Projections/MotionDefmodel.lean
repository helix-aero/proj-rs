import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02
import ProjProofs.Projections.ModelsDefmodelInv

/-! # `defmodel`: the time window, and the epochs at which the model moves nothing -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

private theorem bind_none {β γ : Type} (o : Option β) (k : β → Option γ) (h : ∀ b, k b = none) : (o >>= k) = none := by
  cases o with
  | none => rfl
  | some b => exact h b

private theorem ite_none {β : Type} {P : Prop} [Decidable P] {a b : Option β} (ha : a = none) (hb : b = none) :
    (if P then a else b) = none := by split_ifs <;> assumption

/-- A date outside the time extent of the master file is refused, in both passes. -/
theorem forward_outside_time (self : Evaluator ℝ) (x y z t : ℝ) (pass : Pass)
    (ht : t < self.model.time_extent.first.decimal_year ∨ self.model.time_extent.last.decimal_year < t) :
    self.forward x y z t pass = none := by
  unfold Evaluator.forward
  simp only [gt_iff_lt, if_pos ht]
  by_cases hg : self.geographic = true
  · rw [if_pos hg]
    refine ite_none rfl (bind_none _ _ fun a => bind_none _ _ fun b => ?_)
    exact ite_self _
  · rw [if_neg hg]
    exact ite_self _

private theorem forIn_idle {β σ : Type} (s : σ) (g : β → σ → Option (ForInStep σ)) (l : List β)
    (hg : ∀ b ∈ l, g b s = some (.yield s)) : forIn l s g = some s := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.forIn_cons, hg b List.mem_cons_self]
    exact ih fun c hc => hg c (List.mem_cons_of_mem _ hc)

/-- At a date where every component has a zero time factor, a model whose offsets are added (degrees, or metres with
`horizontal_offset_method = addition`) returns the point unchanged, height and longitude included, in both passes. -/
theorem forward_zero_factor (self : Evaluator ℝ) (x y z t : ℝ) (pass : Pass) (q : Array ℝ)
    (hm : self.horizontal_degree = true ∨ self.addition = true)
    (hf : ∀ p ∈ (self.model.components.zip self.slots).toList, p.1.time_function.evaluate_at t = 0)
    (h : self.forward x y z t pass = some q) : q = #[x, y, z] := by
  unfold Evaluator.forward at h
  simp only [← Array.forIn_toList] at h
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have en : ∀ c a b es : ℝ, east_north_to_lonlat c 0.0 0.0 a b es = (0, 0) := by
    intro c a b es
    simp [east_north_to_lonlat, z0]
  have fin : ∀ (P : Prop) [Decidable P] (r : Option (Array ℝ)), (if P then none else r) = some q → r = some q := by
    intro P _ r hr
    split_ifs at hr
    exact hr
  by_cases hg : self.geographic = true
  · rw [if_pos hg] at h
    have h := fin _ _ h
    obtain ⟨X, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Y, -, h⟩ := Option.bind_eq_some_iff.mp h
    have h := fin _ _ (fin _ _ h)
    rw [forIn_idle] at h
    swap
    · intro p hp
      have h0 := hf p hp
      cases hs : p.2.grid_set with
      | none => simp only [hs]; rfl
      | some g =>
        simp only [hs, h0]
        rw [if_pos (show Num.eq (0 : ℝ) 0.0 from (show (0 : ℝ) = 0.0 by norm_num))]
        exact ite_self _
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    by_cases h1 : self.horizontal_degree = true
    · rw [if_pos h1] at h
      simp only [Option.some.injEq] at h
      rw [← h]; simp [z0]
    · have ha : self.addition = true := hm.resolve_left h1
      rw [if_neg h1, if_neg (show ¬(self.addition = true ∧ ¬self.geographic = true) by simp [hg]), if_pos ha] at h
      simp only [en, Option.some.injEq] at h
      rw [← h]; simp [z0]
  · rw [if_neg hg] at h
    have h := fin _ _ (fin _ _ h)
    rw [forIn_idle] at h
    swap
    · intro p hp
      have h0 := hf p hp
      cases hs : p.2.grid_set with
      | none => simp only [hs]; rfl
      | some g =>
        simp only [hs, h0]
        rw [if_pos (show Num.eq (0 : ℝ) 0.0 from (show (0 : ℝ) = 0.0 by norm_num))]
        exact ite_self _
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    by_cases h1 : self.horizontal_degree = true
    · rw [if_pos h1] at h
      simp only [Option.some.injEq] at h
      rw [← h]; simp [z0]
    · have ha : self.addition = true := hm.resolve_left h1
      rw [if_neg h1, if_pos (show self.addition = true ∧ ¬self.geographic = true from ⟨ha, hg⟩)] at h
      simp only [Option.some.injEq] at h
      rw [← h]; simp [z0]

/-- The reference epoch of velocity models: when every component is a velocity referenced at `t`, the forward and the
inverse evaluation both give back the input, whatever the grids hold. -/
theorem velocity_reference_epoch (self : Evaluator ℝ) (x y z t : ℝ) (q : Array ℝ)
    (hm : self.horizontal_degree = true ∨ self.addition = true)
    (hv : ∀ c ∈ self.model.components.toList, ∃ e : Epoch ℝ, c.time_function = .Velocity e ∧ e.decimal_year = t)
    (h : self.evaluate x y z t = some q ∨ self.evaluate_inverse x y z t = some q) : q = #[x, y, z] := by
  have hf : ∀ p ∈ (self.model.components.zip self.slots).toList, p.1.time_function.evaluate_at t = 0 := by
    intro p hp
    have hm : p.1 ∈ self.model.components.toList := by
      rw [Array.toList_zip] at hp
      exact (List.of_mem_zip hp).1
    obtain ⟨e, he, ht⟩ := hv _ hm
    simp [TimeFunction.evaluate_at, he, ht]
  rcases h with h | h
  · exact forward_zero_factor self x y z t .Forward q hm hf h
  · obtain ⟨px, py, pz, r, h1, -, -, -, ha⟩ := evaluate_inverse_spec self x y z t q h
    have hr := forward_zero_factor self px py pz t .Inverse r hm hf h1
    have e0 : Rs.idx r 0 = px ∧ Rs.idx r 1 = py ∧ Rs.idx r 2 = pz := by
      subst hr; refine ⟨?_, ?_, ?_⟩ <;> simp [Rs.idx]
    rw [ha, e0.1, e0.2.1, e0.2.2]
    simp

/-- On a projected CRS the forward pass refuses every point more than `1e-5` (CRS units) outside the model extent: there
is no extrapolation. -/
theorem forward_outside_extent_projected (self : Evaluator ℝ) (x y z t : ℝ) (hg : self.geographic = false)
    (ho : x < self.model.extent.minx - 1.0e-5 ∨ self.model.extent.maxx + 1.0e-5 < x ∨
      y < self.model.extent.miny - 1.0e-5 ∨ self.model.extent.maxy + 1.0e-5 < y) :
    self.evaluate x y z t = none := by
  have hb : ∀ m : ℝ, (bbox_check x y .Forward (self.model.extent.normalized false) 1.0e-5 m).1 = false := by
    intro m
    have hn : ¬(((x ≥ self.model.extent.minx - 1.0e-5 ∧ x ≤ self.model.extent.maxx + 1.0e-5) ∧
        y ≥ self.model.extent.miny - 1.0e-5) ∧ y ≤ self.model.extent.maxy + 1.0e-5) := by
      rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      rcases ho with h | h | h | h <;> linarith
    simp only [bbox_check, SpatialExtent.normalized, Bool.false_eq_true, if_false, id_run, num_mul,
      show (1.0 : ℝ) = 1 by norm_num, mul_one]
    split_ifs <;> first | rfl | (exact absurd ‹_› hn)
  unfold Evaluator.evaluate Evaluator.forward
  simp only [hg, Bool.false_eq_true, if_false, hb, not_false_eq_true, if_true]

end ProjModel.Gen.projections.models.defmodel
