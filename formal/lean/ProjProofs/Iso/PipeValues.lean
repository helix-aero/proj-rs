import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.buildop.transformations.s04
import ProjModel.Gen.iso19111.model.s05

/-! # `iso19111::buildop::transformations`: units of the built Helmert values, negation, `+towgs84` refusals -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeValues
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.buildop.transformations LotC

/-- The number and the size of its unit, of a measured value. -/
def numberAndUnit : ParameterValue ℝ → Option (ℝ × ℝ)
  | .Measure m => some (m.value, m.unit.factor)
  | _ => none

/-- **Seven Helmert values**: in EPSG order, translations in metres, rotations in arc-seconds (π/648000, which is
π/180/3600), scale in parts per million. -/
theorem helmert_values_units (x y z rx ry rz s : ℝ) :
    (helmert_values (α := ℝ) #[x, y, z] #[rx, ry, rz] s).toList.map numberAndUnit =
      [some (x, 1), some (y, 1), some (z, 1), some (rx, Real.pi / 180 / 3600), some (ry, Real.pi / 180 / 3600),
       some (rz, Real.pi / 180 / 3600), some (s, 1 / 1000000)] := by
  have h1 : (648000.0 : ℝ) = 648000 := by norm_num
  have h2 : (1.0e-6 : ℝ) = 1 / 1000000 := by norm_num
  have h3 : (1.0 : ℝ) = 1 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  have ha : Real.pi / 648000 = Real.pi / 180 / 3600 := by ring
  unfold helmert_values
  simp [Id.run, numberAndUnit, ParameterValue.length, Measure.length, UnitOfMeasure.metre, arc_second,
    parts_per_million, UnitOfMeasure.new, hp, h1, h2, h3, ha]

/-- **The seven rates**: metres, arc-seconds and parts per million, each per year of 31 556 925.445 s. -/
theorem rate_values_units (a b c d e f g : ℝ) :
    (rate_values (α := ℝ) #[a, b, c, d, e, f, g]).toList.map numberAndUnit =
      [some (a, 1 / 31556925.445), some (b, 1 / 31556925.445), some (c, 1 / 31556925.445),
       some (d, Real.pi / 180 / 3600 / 31556925.445), some (e, Real.pi / 180 / 3600 / 31556925.445),
       some (f, Real.pi / 180 / 3600 / 31556925.445), some (g, 1 / 1000000 / 31556925.445)] := by
  have h1 : (648000.0 : ℝ) = 648000 := by norm_num
  have h2 : (1.0e-6 : ℝ) = 1 / 1000000 := by norm_num
  have h3 : (1.0 : ℝ) = 1 := by norm_num
  have hy : YEAR (α := ℝ) = 31556925.445 := rfl
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  have ha : Real.pi / 648000 = Real.pi / 180 / 3600 := by ring
  have hl : (#[a, b, c, d, e, f, g].mapIdx fun k x => ((k : Int), x)) =
      #[(0, a), (1, b), (2, c), (3, d), (4, e), (5, f), (6, g)] := by
    rfl
  unfold rate_values
  simp [Id.run, hl, ← Array.forIn_toList, List.forIn_cons, id_bind, numberAndUnit, UnitOfMeasure.new, hp, hy, h1,
    h2, h3, ha]

/-! ## `negate_values` -/

noncomputable def negated (p : Parameter ℝ) : Parameter ℝ :=
  match p.value with
  | .Measure m => { p with value := .Measure { m with value := 0 - m.value } }
  | _ => p

/-- **`negate_values`** negates every measured value, keeps its unit, and leaves file names, strings and the rest of the
operation as they were. -/
theorem negate_values_eq (t : Transformation ℝ) :
    Transformation.negate_values (α := ℝ) t = { t with parameters := t.parameters.map negated } := by
  unfold Transformation.negate_values
  simp only [id_bind, id_pure, Id.run]
  refine LotC.range_inv 0 (Int.ofNat t.parameters.size) (by simp) t _
    (fun i (r : Transformation ℝ) => ∃ ps : Array (Parameter ℝ), r = { t with parameters := ps } ∧
      ps.size = t.parameters.size ∧ ∀ (k : ℕ) (h : k < t.parameters.size) (h' : k < ps.size),
        ps[k] = if (k : ℤ) < i then negated t.parameters[k] else t.parameters[k])
    (fun r => r = { t with parameters := t.parameters.map negated })
    ⟨t.parameters, by cases t; rfl, rfl, fun k h h' => by simp⟩ ?_ ?_
  · rintro r ⟨ps, rfl, h1, h2⟩
    have : ps = t.parameters.map negated := by
      apply Array.ext
      · simpa using h1
      · intro k k1 k2
        have k3 : k < t.parameters.size := h1 ▸ k1
        rw [h2 k k3 k1, if_pos (by simpa using k3), Array.getElem_map]
    rw [this]
  · rintro i r i0 i1 ⟨ps, rfl, h1, h2⟩
    have i2 : i.toNat < ps.size := by rw [h1]; simp at i1; omega
    have i3 : i.toNat < t.parameters.size := h1 ▸ i2
    have hget : Rs.idx ps i = t.parameters[i.toNat] := by
      have := h2 i.toNat i3 i2
      rw [if_neg (by omega)] at this
      simp [Rs.idx, i2, this]
    have next : ∀ (v : Parameter ℝ), v = negated t.parameters[i.toNat] →
        (ps.set i.toNat v i2).size = t.parameters.size ∧
        ∀ (k : ℕ) (h : k < t.parameters.size) (h' : k < (ps.set i.toNat v i2).size),
          (ps.set i.toNat v i2)[k] = if (k : ℤ) < i + 1 then negated t.parameters[k] else t.parameters[k] := by
      intro v hv
      refine ⟨by simpa using h1, fun k k1 k2 => ?_⟩
      rw [Array.getElem_set]
      by_cases e : i.toNat = k
      · subst e
        rw [if_pos rfl, if_pos (by omega), hv]
      · rw [if_neg e, h2 k k1 (by simpa using k2)]
        by_cases c : (k : ℤ) < i
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
    right
    simp only [hget]
    cases hv : t.parameters[i.toNat].value with
    | Measure m =>
      have hset (v : Parameter ℝ) : Rs.setIdx ps i v = ps.set i.toNat v i2 := by
        simp [Rs.setIdx, Array.setIfInBounds_def, i2]
      have z : (0.0 : ℝ) = 0 := by norm_num
      refine ⟨_, rfl, _, ?_, next { t.parameters[i.toNat] with value := .Measure { m with value := 0 - m.value } }
        (by simp [negated, hv])⟩
      simp only [hset, z]
    | _ =>
      have same : negated t.parameters[i.toNat] = t.parameters[i.toNat] := by simp [negated, hv]
      have keep : ps.set i.toNat t.parameters[i.toNat] i2 = ps := by
        have := h2 i.toNat i3 i2
        rw [if_neg (by omega)] at this
        rw [← this, Array.set_getElem_self]
      have := next _ same.symm
      rw [keep] at this
      exact ⟨_, rfl, ps, rfl, this⟩

/-- Negating twice gives the operation back. -/
theorem negate_values_twice (t : Transformation ℝ) :
    Transformation.negate_values (α := ℝ) (Transformation.negate_values (α := ℝ) t) = t := by
  rw [negate_values_eq, negate_values_eq]
  have : negated ∘ negated = id := by
    funext p
    show negated (negated p) = p
    cases h : p.value with
    | Measure m =>
      have e : negated p = { p with value := .Measure { m with value := 0 - m.value } } := by simp [negated, h]
      rw [e]
      simp only [negated, zero_sub, neg_neg]
      cases p
      simp_all
    | _ => simp [negated, h]
  cases t
  simp [Array.map_map, this]

/-! ## `+towgs84` -/

/-- `create_towgs84` refuses any count other than 3 and 7, whatever the CRS. -/
theorem create_towgs84_count (source : Crs ℝ) (values : Array ℝ) (h3 : values.size ≠ 3) (h7 : values.size ≠ 7) :
    Transformation.create_towgs84 (α := ℝ) source values =
      .error (.Invalid "Invalid number of elements in TOWGS84Parameters") := by
  unfold Transformation.create_towgs84
  have a : (Int.ofNat values.size ≠ 3) ∧ (Int.ofNat values.size ≠ 7) := by
    constructor <;> simp <;> omega
  simp only [if_pos a]
  rfl

/-- With 3 or 7 values, a CRS without a geodetic CRS inside is refused. -/
theorem create_towgs84_no_geodetic (source : Crs ℝ) (values : Array ℝ) (h : values.size = 3 ∨ values.size = 7)
    (hg : towgs84_geodetic (α := ℝ) source = none) :
    Transformation.create_towgs84 (α := ℝ) source values =
      .error (.Invalid "Cannot find GeodeticCRS in sourceCRS of TOWGS84 transformation") := by
  unfold Transformation.create_towgs84
  have a : ¬ ((Int.ofNat values.size ≠ 3) ∧ (Int.ofNat values.size ≠ 7)) := by
    rcases h with h | h <;> simp [h]
  simp only [if_neg a, hg]
  rfl

end ProjProofs.PipeValues
