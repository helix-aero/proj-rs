import ProjProofs.Iso.BuildReads
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.geodetic_ops.s04

/-! # The inverse of a change of vertical unit (EPSG 1069) -/

namespace ProjProofs.BuildK3

open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.buildop
open ProjProofs.BuildCode

set_option linter.unusedSimpArgs false

/-- `c` is a forward change of vertical unit whose factor, parameter 1051, is the measure `m`. -/
structure VerticalUnit (c : Conversion ℝ) (p : Parameter ℝ) (m : Measure ℝ) : Prop where
  forward : c.inverted = false
  space : c.method.code_space = "EPSG"
  code : c.method.code = "1069"
  factor : c.parameters.find? (fun q => decide (q.code' = "1051")) = some p
  value : p.value = ParameterValue.Measure m

private theorem code_1069 : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) "1069").toOption = some 1069 := by
  decide +kernel

private theorem number {c : Conversion ℝ} {p : Parameter ℝ} {m : Measure ℝ} (h : VerticalUnit c p m) : c.method.epsg_number = 1069 := by
  unfold OperationMethod.epsg_number
  simp only [Id.run, h.space, h.code, code_1069, ite_true, Option.getD_some]
  rfl

private theorem keeps (f : Identifier → Conversion ℝ → Option (ForInStep (Conversion ℝ)))
    (hf : ∀ i r, ∃ r', f i r = some (.yield r') ∧ r'.parameters = r.parameters ∧ r'.method = r.method)
    (l : List Identifier) (r : Conversion ℝ) :
    ∃ r', forIn l r f = some r' ∧ r'.parameters = r.parameters ∧ r'.method = r.method := by
  induction l generalizing r with
  | nil => exact ⟨r, rfl, rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨s, hs, p1, m1⟩ := hf i r
    obtain ⟨t, ht, p2, m2⟩ := ih s
    refine ⟨t, ?_, p2.trans p1, m2.trans m1⟩
    rw [List.forIn_cons, hs]
    exact ht

/-- The inverse is again a forward 1069, and its factor is the reciprocal of the SI factor. -/
theorem vertical_unit_inverse (c : Conversion ℝ) (p : Parameter ℝ) (m : Measure ℝ) (h : VerticalUnit c p m)
    (h0 : m.si_value ≠ 0) :
    ∃ inv, c.inverse_by_method = some inv ∧ inv.method.code = "1069" ∧
      inv.measure_of_code 1051 = some (Measure.scale (1 / m.si_value)) := by
  have props : ∀ q : OpProps, ∃ d, Conversion.create_change_vertical_unit q (1 / m.si_value) = .ok d ∧
      d.method.code = "1069" ∧ d.measure_of_code 1051 = some (Measure.scale (1 / m.si_value)) := by
    intro q
    have g := (create_oblique q 0 0 0 0 (1 / m.si_value) 0 0).2.2.2.2.2.2
    obtain ⟨d, hd, hc, hm⟩ := g
    exact ⟨d, hd, hc, hm (1051, num (1 / m.si_value)) (by simp)⟩
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  obtain ⟨d, hd, hc, hm⟩ := props (OpProps.name' (α := ℝ) (OpProps.new (α := ℝ))
    (Gen.iso19111.geodetic_ops.inverse_operation_name (α := ℝ) c.name c.source_crs c.target_crs
      Gen.iso19111.geodetic_ops.NamedOperationKind.Conversion))
  unfold Conversion.inverse_by_method
  have n1 : ¬ ((1069 : ℤ) = 9843 ∨ (1069 : ℤ) = 9844) := by decide
  simp only [h.forward, number h,
    Bool.false_eq_true, ne_eq, not_true, or_self, if_false, pure_bind,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some, if_neg n1]
  rw [h.factor]
  simp only [Option.bind_some, Parameter.value', h.value, num_eq, num_ofScientific, z, o, if_neg h0, hd, Except.toOption,
    ← Array.forIn_toList]
  generalize hr : ({ d with identified := { d.identified with domains := c.identified.domains } } :
    Conversion ℝ) = r
  have rp : r.parameters = d.parameters ∧ r.method = d.method := by subst hr; exact ⟨rfl, rfl⟩
  obtain ⟨t, ht, p1, m1⟩ := keeps (fun identifier s => some (ForInStep.yield { s with identified :=
      { s.identified with identifiers := (s.identified.identifiers.push
        ({ identifier with code_space := inverse_code_space (α := ℝ) identifier.code_space } : Identifier)) } }))
    (fun i s => ⟨_, rfl, rfl, rfl⟩) c.identified.identifiers.toList r
  rw [ht]
  have same : ∀ e : Conversion ℝ, e.parameters = d.parameters → e.method = d.method →
      e.method.code = "1069" ∧ e.measure_of_code 1051 = some (Measure.scale (1 / m.si_value)) := by
    intro e ep em
    refine ⟨by rw [em]; exact hc, ?_⟩
    rw [← hm]
    unfold Conversion.measure_of_code
    rw [ep]
  have s1 := p1.trans rp.1
  have s2 := m1.trans rp.2
  refine ⟨_, rfl, ?_⟩
  split
  · exact same _ (by simpa [Conversion.with_endpoints, Id.run] using s1)
      (by simpa [Conversion.with_endpoints, Id.run] using s2)
  · exact same _ s1 s2

/-- A zero factor has no inverse conversion of this method. -/
theorem vertical_unit_zero (c : Conversion ℝ) (p : Parameter ℝ) (m : Measure ℝ) (h : VerticalUnit c p m)
    (h0 : m.si_value = 0) : c.inverse_by_method = none := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold Conversion.inverse_by_method
  have n1 : ¬ ((1069 : ℤ) = 9843 ∨ (1069 : ℤ) = 9844) := by decide
  simp only [h.forward, number h,
    Bool.false_eq_true, ne_eq, not_true, or_self, if_false, pure_bind,
    Option.bind_eq_bind, Option.pure_def, if_neg n1]
  rw [h.factor]
  simp [Parameter.value', h.value, num_eq, num_ofScientific, z, h0]

end ProjProofs.BuildK3
