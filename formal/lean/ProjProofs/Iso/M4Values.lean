import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s03
import ProjModel.Gen.iso19111.wkt.s16

/-! # Values read from and written to WKT, over the reals -/

namespace ProjModel.M4Values

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import Gen.iso19111.wkt

set_option linter.unusedSimpArgs false

theorem num_eq (x y : ℝ) : Num.eq x y = (x = y) := rfl

theorem num_abs (x : ℝ) : Num.abs x = |x| := rfl
theorem num_max (x y : ℝ) : Num.max x y = max x y := rfl

/-! ## Units -/

/-- Two units are close when their factors differ by at most 1e-10 of the larger of the two and 1. -/
theorem m4_units_close (a b : UnitOfMeasure ℝ) : units_close (α := ℝ) a b = true ↔
    |a.factor - b.factor| ≤ 1.0e-10 * max (max |a.factor| |b.factor|) 1 := by
  simp only [units_close, decide_eq_true_eq, UnitOfMeasure.conversion_to_si, num_abs, num_max]
  norm_num

/-- A unit is close to itself, and closeness does not depend on the order. -/
theorem m4_units_close_symm (a b : UnitOfMeasure ℝ) :
    units_close (α := ℝ) a a = true ∧ units_close (α := ℝ) a b = units_close (α := ℝ) b a := by
  constructor
  · rw [m4_units_close, sub_self, abs_zero]
    positivity
  · rw [Bool.eq_iff_iff, m4_units_close, m4_units_close, abs_sub_comm, max_comm |a.factor|]

/-! ## Parameters -/

/-- "Is one" and "is not zero" look at the number written, whatever its unit, and only at measures. -/
theorem m4_is_one (p : Parameter ℝ) :
    (is_one_measure (α := ℝ) p = true ↔ ∃ m, p.value = .Measure m ∧ m.value = 1) ∧
    (non_zero_measure (α := ℝ) p = true ↔ ∃ m, p.value = .Measure m ∧ m.value ≠ 0) := by
  unfold is_one_measure non_zero_measure
  cases h : p.value <;> simp [num_eq]; norm_num

/-- A parameter that is one is not zero. -/
theorem m4_one_not_zero (p : Parameter ℝ) (h : is_one_measure (α := ℝ) p = true) :
    non_zero_measure (α := ℝ) p = true := by
  obtain ⟨m, hm, h1⟩ := (m4_is_one p).1.mp h
  exact (m4_is_one p).2.mpr ⟨m, hm, by rw [h1]; exact one_ne_zero⟩

/-- Only the latitude of origin of an equidistant cylindrical and the false origin of EPSG 9838 may be left out, and only
when their value is zero. -/
theorem m4_omitted_zero (c : Conversion ℝ) (p : Parameter ℝ) (h : omitted_zero_parameter (α := ℝ) c p = true) :
    (∃ m, p.value = .Measure m ∧ m.value * m.unit.factor = 0) ∧
      ((c.method.epsg_text = "1028" ∨ c.method.epsg_text = "1029") ∧ p.code = "8801" ∨
        c.method.epsg_text = "9838" ∧ (p.code = "8806" ∨ p.code = "8807")) := by
  have z : ∀ b : Bool, b = (match p.value with
      | .Measure m => if Num.eq (Measure.si_value (α := ℝ) m) (0.0 : ℝ) then true else false
      | _ => false) → b = true → ∃ m, p.value = .Measure m ∧ m.value * m.unit.factor = 0 := by
    intro b hb ht
    subst hb
    cases hv : p.value with
    | Measure m =>
      refine ⟨m, rfl, ?_⟩
      have := ht
      simp only [hv, Bool.ite_false_right, Bool.and_true, num_eq, Measure.si_value] at this
      norm_num at this ⊢
      exact this
    | _ => simp [hv] at ht
  unfold omitted_zero_parameter at h
  simp only at h
  split at h
  · rename_i e; simp only [Prod.mk.injEq] at e
    exact ⟨z _ (by cases p.value <;> rfl) h, .inl ⟨.inl e.1, e.2⟩⟩
  · rename_i e; simp only [Prod.mk.injEq] at e
    exact ⟨z _ (by cases p.value <;> rfl) h, .inl ⟨.inr e.1, e.2⟩⟩
  · rename_i e; simp only [Prod.mk.injEq] at e
    exact ⟨z _ (by cases p.value <;> rfl) h, .inr ⟨e.1, .inl e.2⟩⟩
  · rename_i e; simp only [Prod.mk.injEq] at e
    exact ⟨z _ (by cases p.value <;> rfl) h, .inr ⟨e.1, .inr e.2⟩⟩
  · cases h

/-- A parameter in degrees is read in degrees, one in metres in metres; a missing one is refused by its code. -/
theorem m4_parameter_number (c : Conversion ℝ) (code : String) :
    (∀ p m, c.parameters.find? (fun q => decide (q.code = code)) = some p → p.value = .Measure m →
      parameter_number (α := ℝ) c code = .ok (match m.unit.kind with
        | .Angular => Measure.convert_to (α := ℝ) m (UnitOfMeasure.degree (α := ℝ))
        | .Linear => m.value * m.unit.factor
        | _ => m.value)) ∧
    ((∀ p ∈ c.parameters, p.code ≠ code) →
      parameter_number (α := ℝ) c code = .error (.Format ("missing conversion parameter " ++ code))) := by
  constructor
  · intro p m hf hm
    simp only [parameter_number, hf, Option.bind_some, hm, Rs.okOr]
    rfl
  · intro h
    have : c.parameters.find? (fun q => decide (q.code = code)) = none := by
      simpa [Array.find?_eq_none] using h
    simp only [parameter_number, this, Option.bind_none, Rs.okOr]

/-- A latitude of origin in degrees is near a pole when it is within 1e-10 of 90 or of -90. -/
theorem m4_latitude_near_pole (l : Array (Parameter ℝ)) (p : Parameter ℝ) (m : Measure ℝ)
    (h : l.find? (fun q => ci_eq (α := ℝ) (Parameter.name' (α := ℝ) q) "latitude_of_origin") = some p)
    (hm : p.value = .Measure m) (hu : m.unit = UnitOfMeasure.degree (α := ℝ)) :
    latitude_near_pole (α := ℝ) l = true ↔ |(|m.value| - 90)| < 1.0e-10 := by
  have hpi : (Num.pi : ℝ) / (180.0 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Num.pi := Real.pi_pos
    positivity
  have hc : Measure.convert_to (α := ℝ) m (UnitOfMeasure.degree (α := ℝ)) = m.value := by
    have h0 : ¬ Num.eq (UnitOfMeasure.degree (α := ℝ)).factor (0.0 : ℝ) := by
      rw [num_eq, show (0.0 : ℝ) = 0 by norm_num]; exact hpi
    simp only [Measure.convert_to, Id.run, Measure.si_value, hu, pure]
    rw [ite_eq_right h0]
    exact mul_div_cancel_right₀ _ hpi
  simp only [latitude_near_pole, Id.run, pure, h, hm, hc, decide_eq_true_eq, num_abs]
  norm_num

/-- Without a latitude of origin, no pole. -/
theorem m4_latitude_absent (l : Array (Parameter ℝ))
    (h : l.find? (fun q => ci_eq (α := ℝ) (Parameter.name' (α := ℝ) q) "latitude_of_origin") = none) :
    latitude_near_pole (α := ℝ) l = false := by
  simp only [latitude_near_pole, Id.run, pure, h]

/-! ## The seven parameters of `TOWGS84` and of an abridged transformation -/

/-- The seven numbers of `TOWGS84` become the seven EPSG parameters 8605 to 8611, in that order, values kept: metres,
then arc-seconds, then parts per million. -/
theorem m4_helmert (x y z rx ry rz s : ℝ) :
    let l := helmert_parameters (α := ℝ) #[x, y, z, rx, ry, rz, s]
    l.map (fun p => p.code) = #["8605", "8606", "8607", "8608", "8609", "8610", "8611"] ∧
    l.map (fun p => match p.value with | .Measure m => some m.value | _ => none) =
      #[some x, some y, some z, some rx, some ry, some rz, some s] := by
  constructor <;> simp [helmert_parameters, Array.zip, Array.zipWith, Array.zipWithMAux, parameter]

/-- A `TOWGS84` of three numbers gives the three translations only. -/
theorem m4_helmert_three (x y z : ℝ) :
    (helmert_parameters (α := ℝ) #[x, y, z]).map (fun p => p.code) = #["8605", "8606", "8607"] := by
  simp [helmert_parameters, Array.zip, Array.zipWith, Array.zipWithMAux, parameter]

/-- An abridged scale is 1 plus the parts per million: it comes back to `(value - 1) * 1e6` ppm. -/
theorem m4_abridged (code : Int) (h : 8605 ≤ code ∧ code ≤ 8611) (value : ℝ) (name : String)
    (hn : ∀ w ∈ ["X-axis translation", "Y-axis translation", "Z-axis translation", "X-axis rotation", "Y-axis rotation",
      "Z-axis rotation", "Scale difference"], equiv.equivalent_name (α := ℝ) name w = false) :
    ∃ u, convert_from_abridged (α := ℝ) name value code =
      some (code, u, if code = 8611 then (value - 1) * 1000000 else value) ∧
      u.factor = (if code ≤ 8607 then 1 else if code = 8611 then 1.0e-6 else DEGREE_SI (α := ℝ) / 3600) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hn
  obtain ⟨a, b⟩ := h
  interval_cases code <;>
    simp [convert_from_abridged, h1, h2, h3, h4, h5, h6, h7, UnitOfMeasure.metre, UnitOfMeasure.new] <;> norm_num

/-! ## The unit of a parameter without one -/

/-- A parameter whose unit is not written has the scale unit, the angular one or the linear one, by its name, or none:
never any other. -/
theorem m4_guess_unit (name : String) (l a u : UnitOfMeasure ℝ)
    (h : guess_parameter_unit (α := ℝ) name l a = some u) :
    u = a ∨ u = l ∨ (u.factor = 1 ∧ u.kind = .Scale ∧
      (ci_contains (α := ℝ) name "scale" = true ∨ ci_contains (α := ℝ) name "scaling factor" = true)) := by
  unfold guess_parameter_unit at h
  simp only [Id.run, pure] at h
  split at h
  · rename_i hs
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr ⟨by norm_num, rfl, hs⟩)
  · split at h
    · exact .inl (Option.some.inj h).symm
    · split at h
      · exact .inr (.inl (Option.some.inj h).symm)
      · cases h

/-! ## Optional numbers of an axis -/

/-- `AXISMINVALUE` and the like: absent, no value and no error; present without exactly one child, refused. -/
theorem m4_optional_number (n c : WktNode) (k : String) :
    (WktNode.child (α := ℝ) n #[k] = none → optional_number (α := ℝ) n k = .ok none) ∧
    (WktNode.child (α := ℝ) n #[k] = some c → c.children.size ≠ 1 →
      ∃ e, optional_number (α := ℝ) n k = .error e) := by
  constructor
  · intro h
    simp only [optional_number, h]
    rfl
  · intro h hs
    have : ¬ ((Int.ofNat c.children.size) = 1) := by simpa using hs
    refine ⟨invalid (α := ℝ) ("not enough children in " ++ k ++ " node"), ?_⟩
    simp only [optional_number, h, ne_eq, this, not_false_eq_true, ite_true]
    rfl

/-- When a number is accepted, it is the one written in the only child, and it was not between quotes. -/
theorem m4_optional_number_some (n : WktNode) (k : String) (x : ℝ) (h : optional_number (α := ℝ) n k = .ok (some x)) :
    ∃ c, WktNode.child (α := ℝ) n #[k] = some c ∧ c.children.size = 1 ∧
      as_f64 (α := ℝ) (Rs.idx c.children 0) = .ok x ∧
      Rs.startsWith (Rs.idx c.children 0).value (Rs.pChar '"') = false := by
  unfold optional_number at h
  cases hc : WktNode.child (α := ℝ) n #[k] with
  | none => simp only [hc] at h; cases h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simp only [hc, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i v hv
          simp only [Except.ok.injEq, Option.some.injEq] at h
          subst h
          refine ⟨by simpa using h1, hv, ?_⟩
          simp only [not_or] at h2
          exact Bool.eq_false_iff.mpr h2.1

end ProjModel.M4Values
