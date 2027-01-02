import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.transform_export.s03

/-! # `iso19111::transform_export`: the value of a parameter by its code -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2Measure

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- Where the measure given for a code comes from, for every answer: a parameter of the operation that holds this measure. It has the code
asked; or it has no code at all, no parameter with a measure has the code, and its name matches the one that the method of the
operation, found by its name, gives to this code. -/
theorem s2_measure_by_code (o : Transformation α) (code : ℤ) (m : Measure α) (h : transform_export.measure_by_code o code = some m) :
    ∃ p ∈ o.parameters, p.value = .Measure m ∧
      (p.epsg_code = code ∨
        (p.code'.isEmpty = true ∧ (∀ q ∈ o.parameters, q.epsg_code = code → ∀ v, q.value ≠ .Measure v) ∧
          ∃ method known, parammap.method_by_name (α := α) o.method.name' = some method ∧ known ∈ method.params ∧ known.epsg_code = code ∧
            buildop.names_match (α := α) p.name' known.wkt2_name = true)) := by
  unfold transform_export.measure_by_code transform_export.measure_of_method at h
  change (match transform_export.measure_in o.parameters code with | some measure => _ | _ => _) = _ at h
  have inside : ∀ v, transform_export.measure_in o.parameters code = some v → ∃ p ∈ o.parameters, p.value = .Measure v ∧ p.epsg_code = code := by
    intro v hv
    unfold transform_export.measure_in at hv
    obtain ⟨p, hp, e⟩ := Array.exists_of_findSome?_eq_some hv
    split at e
    · next c =>
      refine ⟨p, hp, ?_, c⟩
      change (match p.value with | .Measure measure => _ | _ => _) = _ at e
      split at e
      · next k => cases e; exact k
      · cases e
    · cases e
  cases hm : transform_export.measure_in o.parameters code with
  | some v =>
    rw [hm] at h
    cases h
    obtain ⟨p, hp, e, c⟩ := inside m hm
    exact ⟨p, hp, e, .inl c⟩
  | none =>
    rw [hm] at h
    obtain ⟨method, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨known, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, h3, h⟩ := Option.bind_eq_some_iff.1 h
    have k1 := Array.find?_some h2
    have k3 := Array.find?_some h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k1 k3
    refine ⟨p, Array.mem_of_find?_eq_some h3, ?_, .inr ⟨k3.1, ?_, method, known, h1, Array.mem_of_find?_eq_some h2, k1, k3.2⟩⟩
    · change (match p.value with | .Measure measure => _ | _ => _) = _ at h
      split at h
      · next k => cases h; exact k
      · cases h
    · intro q hq c v e
      have := Array.findSome?_eq_none_iff.1 hm q hq
      rw [ite_eq_left c] at this
      change (match q.value with | .Measure measure => _ | _ => _) = _ at this
      rw [e] at this
      cases this

/-- The refusal of a geographic/geocentric conversion is one error of format with one text. It is the answer, whatever was written before, when
an end is missing or has no geodetic part, and when the two ends are both geographic. -/
theorem s2_invalid_geographic_geocentric (s t : Option (Crs α)) (w : pipeline.PipelineFormatter) :
    let part := fun c : Option (Crs α) => (c.bind transform_export.bound_base).bind transform_export.geodetic_front
    transform_export.invalid_geographic_geocentric (α := α) =
        .Format "Invalid nature of source and/or targetCRS for Geographic/Geocentric conversion" ∧
      (part s = none ∨ part t = none ∨ (∃ a b, part s = some (.Geographic a) ∧ part t = some (.Geographic b)) →
        transform_export.geographic_geocentric s t w = .error (transform_export.invalid_geographic_geocentric (α := α))) := by
  intro part
  refine ⟨rfl, fun h => ?_⟩
  unfold transform_export.geographic_geocentric
  change (match (part s, part t) with | (some a, some b) => _ | _ => _) = _
  rcases h with h | h | ⟨a, b, ha, hb⟩
  · rw [h]; rfl
  · rw [h]; cases part s <;> rfl
  · rw [ha, hb]; rfl

end ProjModel.S2Measure
