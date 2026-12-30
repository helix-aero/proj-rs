import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.esri_parammap.s04

/-! # `iso19111::esri_parammap`: the Mercator 1SP to 2SP conversion, and the parameter list -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeEsri
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.esri_parammap
open Real

local notation "sv" => ProjModel.Gen.iso19111.esri_parammap.si_value (α := ℝ)

/-- The latitude whose parallel has scale `k0` on the equator of a 2SP Mercator satisfies the 2SP scale formula. -/
theorem standard_parallel (e2 k0 : ℝ) (he : 0 ≤ e2) (he1 : e2 < 1) (hk : 0 < k0) (hk1 : k0 ≤ 1) :
    let phi := arccos (√((1 - e2) / (1 / (k0 * k0) - e2)))
    0 ≤ phi ∧ phi ≤ π / 2 ∧ cos phi / √(1 - e2 * sin phi ^ 2) = k0 := by
  intro phi
  have hkk : 0 < k0 * k0 := mul_pos hk hk
  have h1 : 1 ≤ 1 / (k0 * k0) := by
    rw [le_div_iff₀ hkk]; nlinarith
  have hden : 0 < 1 / (k0 * k0) - e2 := by linarith
  set q := (1 - e2) / (1 / (k0 * k0) - e2) with hq
  have hq0 : 0 < q := div_pos (by linarith) hden
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hden]; linarith
  have hc : cos phi = √q := cos_arccos (le_trans (by norm_num) (sqrt_nonneg _)) (sqrt_le_one.mpr hq1)
  have hs : sin phi ^ 2 = 1 - q := by
    rw [sin_sq, hc, sq_sqrt hq0.le]
  refine ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (sqrt_nonneg _), ?_⟩
  have key : 1 - e2 * (1 - q) = q / (k0 * k0) := by
    have : q * (1 / (k0 * k0) - e2) = 1 - e2 := by rw [hq]; exact div_mul_cancel₀ _ hden.ne'
    have h2 : q * (1 / (k0 * k0)) = q / (k0 * k0) := by ring
    nlinarith
  rw [hc, hs, key, sqrt_div hq0.le, sqrt_mul_self hk.le]
  have : √q ≠ 0 := (sqrt_pos.mpr hq0).ne'
  field_simp

/-- **Mercator 1SP to 2SP**: for a variant A conversion with latitude of origin 0 and `0 < k0 ≤ 1`, the result is the
variant B conversion whose standard parallel `phi` (given in degrees) lies in `[0, π/2]` and has
`cos phi / sqrt (1 - e2 sin² phi) = k0`; longitude and false easting and northing are carried over. -/
theorem mercator_variant_b_parallel (c : Conversion ℝ) (e2 : ℝ) (hm : c.method.epsg_text = "9804") (he : 0 ≤ e2)
    (he1 : e2 < 1) (hlat : sv c 8801 = 0) (hk : 0 < sv c 8805) (hk1 : sv c 8805 ≤ 1) :
    ∃ phi, 0 ≤ phi ∧ phi ≤ π / 2 ∧ cos phi / √(1 - e2 * sin phi ^ 2) = sv c 8805 ∧
      mercator_variant_b (α := ℝ) c (some e2) =
        Except.map some (Conversion.create_mercator_variant_b (α := ℝ) (Gen.iso19111.buildop.OpProps.new (α := ℝ))
          (phi / (π / 180)) (numeric (α := ℝ) c 8802 (UnitOfMeasure.degree (α := ℝ))) (sv c 8806) (sv c 8807)) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have t : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
  have d : (180.0 : ℝ) = 180 := by norm_num
  have hdeg : (UnitOfMeasure.degree (α := ℝ)).factor = π / 180 := by
    show π / (180.0 : ℝ) = π / 180
    rw [d]
  obtain ⟨p0, p1, p2⟩ := standard_parallel e2 (sv c 8805) he he1 hk hk1
  have hphi : (if sv c 8805 ≥ 1 then (0 : ℝ) else arccos (√((1 - e2) / (1 / (sv c 8805 * sv c 8805) - e2)))) =
      arccos (√((1 - e2) / (1 / (sv c 8805 * sv c 8805) - e2))) := by
    split
    · next h =>
      have : sv c 8805 = 1 := le_antisymm hk1 h
      have e : (1 - e2) ≠ 0 := by intro h; linarith
      rw [this]
      simp [e]
    · rfl
  refine ⟨_, p0, p1, p2, ?_⟩
  unfold mercator_variant_b
  have hr : sv c 8805 > 0 ∧ sv c 8805 ≤ 1 + 1 / 10000000000 := ⟨hk, by linarith⟩
  simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, z, o, t, num_eq, hlat, hr, and_self, num_acos,
    num_sqrt, hdeg]
  rw [hphi]

/-- What is not converted: another method, no ellipsoid, a latitude of origin other than 0, or a scale factor
outside `(0, 1 + 1e-10]`. -/
theorem mercator_variant_b_none (c : Conversion ℝ) (e2 : Option ℝ)
    (h : c.method.epsg_text ≠ "9804" ∨ e2 = none ∨ sv c 8801 ≠ 0 ∨ sv c 8805 ≤ 0 ∨ 1 + 1 / 10000000000 < sv c 8805) :
    mercator_variant_b (α := ℝ) c e2 = .ok none := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  have t : (1.0e-10 : ℝ) = 1 / 10000000000 := by norm_num
  unfold mercator_variant_b
  by_cases hm : c.method.epsg_text = "9804"
  swap
  · simp only [ne_eq, hm, not_false_eq_true, ↓reduceIte]; rfl
  cases e2 with
  | none => simp only [ne_eq, hm, not_true_eq_false, ↓reduceIte]; rfl
  | some e =>
    by_cases hl : sv c 8801 = 0
    swap
    · simp only [ne_eq, hm, not_true_eq_false, ↓reduceIte, z, num_eq, hl, not_false_eq_true]; rfl
    have hk : ¬ (sv c 8805 > 0 ∧ sv c 8805 ≤ 1 + 1 / 10000000000) := by
      rcases h with h | h | h | h | h
      · exact absurd hm h
      · simp at h
      · exact absurd hl h
      · exact fun k => absurd k.1 (not_lt.mpr h)
      · exact fun k => absurd k.2 (not_le.mpr h)
    simp only [ne_eq, hm, not_true_eq_false, ↓reduceIte, z, o, t, num_eq, hl, hk, not_false_eq_true]
    rfl

/-! ## The parameter list -/

/-- **`set_param` then `param_text`** reads the value just set, whatever the case of the name. -/
theorem param_text_set_param (present : Array (String × String)) (name other value : String)
    (h : Rs.lower name = Rs.lower other) :
    param_text (α := ℝ) (set_param (α := ℝ) present name value) other = some value := by
  have eqv : ∀ got : String, Rs.eqIgnoreCase got other = Rs.eqIgnoreCase got name := fun got => by
    simp [Rs.eqIgnoreCase, h]
  have self : Rs.eqIgnoreCase name other = true := by simp [Rs.eqIgnoreCase, h]
  unfold set_param param_text position_ci
  simp only [Id.run, eqv]
  cases hf : present.findIdx? (fun x => Rs.eqIgnoreCase x.1 name) with
  | none =>
    have : (present.push (name, value)).findIdx? (fun x => Rs.eqIgnoreCase x.1 name) = some present.size := by
      have s : Rs.eqIgnoreCase name name = true := by simp [Rs.eqIgnoreCase]
      simp [Array.findIdx?_push, hf, s]
    simp [this, Rs.idx]
  | some i =>
    obtain ⟨hi, hp, hmin⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have : (present.set i (present[i].1, value) hi).findIdx? (fun x => Rs.eqIgnoreCase x.1 name) = some i := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨by simpa using hi, by simpa using hp, fun j hj => ?_⟩
      rw [Array.getElem_set_ne _ _ (by omega)]
      exact hmin j hj
    have e1 : Rs.idx present (Int.ofNat i) = present[i] := by simp [Rs.idx, hi]
    have e2 : Rs.setIdx present (Int.ofNat i) (present[i].1, value) = present.set i (present[i].1, value) hi := by
      simp [Rs.setIdx, Array.setIfInBounds_def, hi]
    simp only [Option.map_some, pure_bind, e1, e2]
    show Option.map _ (Option.map _ (Array.findIdx? _ (present.set i (present[i].1, value) hi))) = _
    rw [this]
    simp [Rs.idx, hi]

end ProjProofs.PipeEsri
