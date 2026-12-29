import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # What `unitconvert` puts in its structure, and the unit table -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

theorem named_units_factor_ne (u : NamedUnit ℝ) (hu : u ∈ named_units (α := ℝ)) : u.factor ≠ 0 := by
  simp [named_units, DEG_TO_RAD, GRAD_TO_RAD] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem scale_factor_ne (p : Gen.engine.Params) (key : String) (o : Option (Resolved ℝ))
    (h : take_scale p key = .ok o) : ∀ r, o = some r → r.factor ≠ 0 := by
  rintro r rfl
  unfold take_scale at h
  cases hf : Gen.engine.Params.flag (α := ℝ) p key
  · simp [hf, pure, Except.pure] at h
  · simp only [hf, not_true, if_false, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      unfold resolve_unit at hv
      split at hv
      · rename_i u hu
        simp only [pure, Except.pure, Except.ok.injEq] at hv
        subst hv
        exact named_units_factor_ne u (Array.mem_of_find?_eq_some hu)
      · have z : (0.0 : ℝ) = 0 := by norm_num
        cases hn : Gen.engine.proj_number (α := ℝ) ((Gen.engine.Params.text (α := ℝ) p key).getD "") with
        | none => simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hv
        | some x =>
          simp only [hn, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
          split_ifs at hv with h0
          cases hv
          simp only [not_or, num_eq, z] at h0
          exact h0.1

/-- A built `unitconvert` has factors that are not zero, so its inverse divides by nothing null; the frame
constants are copied, and both time units are what `parse_time` read. -/
theorem UnitConvert.create_spec (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (u : UnitConvert ℝ)
    (h : UnitConvert.create p f = .ok u) :
    u.xy_factor ≠ 0 ∧ u.z_factor ≠ 0 ∧ u.lam0 = f.lam0 ∧ u.from_greenwich = f.from_greenwich ∧ u.z0 = f.z0 ∧
      u.vfr_meter = f.vfr_meter ∧ u.over = f.over ∧ u.geoc = f.geoc ∧ u.lon_wrap = f.lon_wrap ∧
      parse_time (α := ℝ) p "t_in" = .ok u.t_in ∧ parse_time (α := ℝ) p "t_out" = .ok u.t_out := by
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold UnitConvert.create at h
  cases h1 : take_scale (α := ℝ) p "xy_in" with
  | error e => simp [h1, bind, Except.bind] at h
  | ok o1 =>
  cases h2 : take_scale (α := ℝ) p "xy_out" with
  | error e => cases o1 <;> simp [h1, h2, bind, Except.bind, pure, Except.pure] at h
  | ok o2 =>
  have n1 := scale_factor_ne _ _ _ h1
  have n2 := scale_factor_ne _ _ _ h2
  cases h4 : take_scale (α := ℝ) p "z_in" with
  | error e =>
    cases o1 <;> cases o2 <;> simp only [h1, h2, h4, bind, Except.bind, pure, Except.pure] at h <;>
      split at h <;> cases h
  | ok o4 =>
  cases h5 : take_scale (α := ℝ) p "z_out" with
  | error e =>
    cases o1 <;> cases o2 <;> cases o4 <;> simp only [h1, h2, h4, h5, bind, Except.bind, pure, Except.pure] at h <;>
      split at h <;> cases h
  | ok o5 =>
  have n4 := scale_factor_ne _ _ _ h4
  have n5 := scale_factor_ne _ _ _ h5
  cases h7 : parse_time (α := ℝ) p "t_in" with
  | error e =>
    cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
      simp only [h1, h2, h4, h5, h7, bind, Except.bind, pure, Except.pure] at h <;>
      (repeat' split at h) <;> cases h
  | ok t7 =>
  cases h8 : parse_time (α := ℝ) p "t_out" with
  | error e =>
    cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
      simp only [h1, h2, h4, h5, h7, h8, bind, Except.bind, pure, Except.pure] at h <;>
      (repeat' split at h) <;> cases h
  | ok t8 =>
  cases o1 <;> cases o2 <;> cases o4 <;> cases o5 <;>
    simp only [h1, h2, h4, h5, h7, h8, bind, Except.bind, pure, Except.pure] at h <;>
    (repeat' split at h) <;>
    (first
      | (cases h; done)
      | (try cases h
         refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
           simp only [one] <;>
           first
             | exact one_ne_zero
             | exact n1 _ rfl
             | exact n4 _ rfl
             | exact div_ne_zero (n1 _ rfl) (n2 _ rfl)
             | exact div_ne_zero one_ne_zero (n2 _ rfl)
             | exact div_ne_zero (n4 _ rfl) (n5 _ rfl)
             | exact div_ne_zero one_ne_zero (n5 _ rfl)))

/-- Each factor of the table is recognised as its own unit: no two units are within the tolerance. -/
theorem linear_proj_unit_table :
    ∀ u ∈ named_units (α := ℝ), u.linear = true → linear_proj_unit u.factor = some u.id' := by
  intro u hu hl
  simp [named_units, DEG_TO_RAD, GRAD_TO_RAD] at hu
  have e : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (simp at hl; done)) <;>
    norm_num [linear_proj_unit, named_units, DEG_TO_RAD, GRAD_TO_RAD, List.findSome?, e, abs_of_pos, abs_of_neg]

theorem angular_proj_unit_table :
    ∀ u ∈ named_units (α := ℝ), u.linear = false → angular_proj_unit u.factor = some u.id' := by
  intro u hu hl
  simp [named_units, DEG_TO_RAD, GRAD_TO_RAD] at hu
  have e : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (simp at hl; done)) <;>
    norm_num [angular_proj_unit, named_units, DEG_TO_RAD, GRAD_TO_RAD, List.findSome?, e, abs_of_pos, abs_of_neg]

/-- An id is only answered for a factor within `1e-10`, relative, of a linear unit of that id. -/
theorem linear_proj_unit_sound (x : ℝ) (s : String) (h : linear_proj_unit x = some s) :
    ∃ u ∈ named_units (α := ℝ), u.linear = true ∧ u.id' = s ∧ |u.factor - x| < 1.0e-10 * |x| := by
  unfold linear_proj_unit at h
  obtain ⟨u, hu, h'⟩ := Array.exists_of_findSome?_eq_some h
  split_ifs at h' with hc
  cases h'
  simp only [Bool.and_eq_true, decide_eq_true_eq, num_abs] at hc
  exact ⟨u, hu, hc.1, rfl, hc.2⟩

end ProjModel.Gen.projections.conversions
