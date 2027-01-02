import ProjProofs.Iso.RcEquivSelf
import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.model.s20

/-! # `iso19111::equiv` and `model`: names of datums, and comparisons with a database -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Without a prefix `D_`, or with one on both sides, two datum names are aliases when they are the same or when one is `unknown`. -/
theorem m1_datum_alias (a b : String) (h : has_prefix_ci (α := ℝ) a "D_" = has_prefix_ci (α := ℝ) b "D_") :
    datum_alias_equivalent (α := ℝ) a b = true ↔ a = b ∨ a = "unknown" ∨ b = "unknown" := by
  unfold datum_alias_equivalent
  rw [← h]
  cases has_prefix_ci (α := ℝ) a "D_" <;> simp [or_assoc]

/-- The name `unknown` matches every datum name that has no prefix, on both sides, but not in the strict criterion. -/
theorem m1_datum_unknown (n : String) (c : Equivalence) (hc : c ≠ .Strict) (h : has_prefix_ci (α := ℝ) n "D_" = false) :
    datum_name_equivalent (α := ℝ) "unknown" n c = true ∧ datum_name_equivalent (α := ℝ) n "unknown" c = true := by
  have u : has_prefix_ci (α := ℝ) "unknown" "D_" = false := by simp [has_prefix_ci, Rs.getStr]; decide
  have a := (m1_datum_alias "unknown" n (by rw [h, u])).mpr (Or.inr (Or.inl rfl))
  have b := (m1_datum_alias n "unknown" (by rw [h, u])).mpr (Or.inr (Or.inr rfl))
  unfold datum_name_equivalent names_equivalent_with
  simp only [id_run, id_pure, hc, if_false, a, b, Bool.or_true, Bool.true_or, and_self]

private theorem takeBytes_long (l : List Char) (n : ℕ) (h : (l.map Char.utf8Size).sum < n) : Rs.takeBytes l n = none := by
  induction l generalizing n with
  | nil => cases n with
    | zero => simp at h
    | succ k => rfl
  | cons c s ih =>
    cases n with
    | zero => omega
    | succ k =>
      simp only [List.map_cons, List.sum_cons] at h
      unfold Rs.takeBytes
      split
      · rw [ih _ (by omega)]; rfl
      · rfl

/-- A text shorter than the prefix, in bytes, does not have it. -/
theorem m1_prefix_short (t p : String) (h : (t.toList.map Char.utf8Size).sum < (Rs.slen p).toNat) : has_prefix_ci (α := ℝ) t p = false := by
  unfold has_prefix_ci Rs.getStr
  split
  · rfl
  · rw [takeBytes_long _ _ h]; rfl

/-- An ellipsoid is loosely equivalent to another when their names, semi-major axes and flattenings are. -/
theorem m1_ellipsoid_loose (l r : Ellipsoid ℝ) (h : ellipsoid_equivalent_loose l r = true) :
    equivalent_name (α := ℝ) l.name r.name = true ∧ l.semi_major_axis.si_value = r.semi_major_axis.si_value ∧
      l.inverse_flattening' = r.inverse_flattening' ∧ l.semi_minor_axis.isSome = r.semi_minor_axis.isSome := by
  unfold ellipsoid_equivalent_loose ellipsoid_equivalent_by at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  refine ⟨a, of_decide_eq_true b, of_decide_eq_true c, ?_⟩
  cases hl : l.semi_minor_axis <;> cases hr : r.semi_minor_axis <;> simp [hl, hr] at d ⊢

/-- The conversions of two projected systems are compared strictly in the strict criterion; otherwise the direct comparison is enough. -/
theorem m1_projected_conversion (l r : ProjectedCRS ℝ) (c : Equivalence) :
    projected_conversion_equivalent l r .Strict = conversion_equivalent_for l.deriving_conversion r.deriving_conversion .Strict ∧
    (c ≠ .Strict → conversion_equivalent_for l.deriving_conversion r.deriving_conversion .Equivalent = true →
      projected_conversion_equivalent l r c = true) := by
  unfold projected_conversion_equivalent
  refine ⟨rfl, fun h k => ?_⟩
  simp only [id_run, id_pure, h, if_false, k, Bool.true_or]

/-- Two systems have the same geodetic datum only when both have a geodetic frame, both or none named `unknown`, on equivalent meridians. -/
theorem m1_same_geodetic_datum (l r : Crs ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) (h : same_geodetic_datum_with_database l r db = true) :
    ∃ a b, geodetic_frame l = some a ∧ geodetic_frame r = some b ∧ (a.name = "unknown" ↔ b.name = "unknown") ∧
      ellipsoid_equivalent_criterion a.ellipsoid' b.ellipsoid' .Equivalent = true ∧ meridian_equivalent_criterion a.prime_meridian' b.prime_meridian' .Equivalent = true ∧
      models_equivalent (α := ℝ) (geodetic_motion a) (geodetic_motion b) = true := by
  unfold same_geodetic_datum_with_database at h
  cases ha : geodetic_frame l with
  | none => simp only [ha] at h; cases h
  | some a =>
    cases hb : geodetic_frame r with
    | none => simp only [ha, hb] at h; cases h
    | some b =>
      simp only [ha, hb, id_run, id_pure, id_bind] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨k, h⟩ := h
      unfold frames_equivalent_with_database at h
      simp only [Bool.and_eq_true] at h
      refine ⟨a, b, rfl, rfl, ?_, h.1.1.1.2, h.1.1.2, h.2⟩
      show a.identified.name = "unknown" ↔ b.identified.name = "unknown"
      by_cases x : a.identified.name = "unknown" <;> by_cases y : b.identified.name = "unknown" <;> simp [x, y] at k ⊢

/-- That comparison never holds for a vertical or an engineering system. -/
theorem m1_same_geodetic_datum_vertical (v : VerticalCRS ℝ) (e : EngineeringCRS ℝ) (r : Crs ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) :
    same_geodetic_datum_with_database (.Vertical v) r db = false ∧ same_geodetic_datum_with_database (.Engineering e) r db = false := ⟨rfl, rfl⟩

/-- The database only adds: what is equivalent without it still is, and the strict criterion does not look at it. -/
theorem m1_with_database (g k : GeographicCRS ℝ) (p q : ProjectedCRS ℝ) (c : Equivalence) (db : Gen.iso19111.factory.DatabaseContext ℝ) :
    (g.is_equivalent_to_with k c = true → g.is_equivalent_to_with_database k c db = true) ∧
    (p.is_equivalent_to_with q c = true → p.is_equivalent_to_with_database q c db = true) ∧
    g.is_equivalent_to_with_database k .Strict db = g.is_equivalent_to_with k .Strict ∧
    p.is_equivalent_to_with_database q .Strict db = p.is_equivalent_to_with q .Strict := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · unfold GeographicCRS.is_equivalent_to_with_database; simp only [id_run, id_pure, h, if_true]
  · unfold ProjectedCRS.is_equivalent_to_with_database; simp only [id_run, id_pure, h, if_true]
  · unfold GeographicCRS.is_equivalent_to_with_database
    cases h : g.is_equivalent_to_with k .Strict <;> simp [id_run, id_pure]
  · unfold ProjectedCRS.is_equivalent_to_with_database
    cases h : p.is_equivalent_to_with q .Strict <;> simp [id_run, id_pure]

/-- Two frames of one name without prefix, or one of which is `unknown`, have equivalent names whatever the database holds. -/
theorem m1_frame_names_db (a b : GeodeticReferenceFrame ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ)
    (ha : starts_with_ci (α := ℝ) a.name "D_" = false) (hb : starts_with_ci (α := ℝ) b.name "D_" = false)
    (h : a.name = b.name ∨ a.name = "unknown" ∨ b.name = "unknown") : frame_names_equivalent_by_db a b db = true := by
  have h' : (a.name = b.name ∨ a.name = "unknown") ∨ b.name = "unknown" := by tauto
  unfold frame_names_equivalent_by_db
  simp only [ha, hb, Bool.false_eq_true, not_false_eq_true, and_true, and_false, false_and, if_false, id_run, id_pure, h', if_true]

/-- A vertical system with a datum answers with it, and the database is not read. -/
theorem m1_vertical_datum_non_null (v w : VerticalCRS ℝ) (f g : VerticalReferenceFrame ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ)
    (h : v.datum' = some f) (k : w.datum' = some g) : v.datum_non_null db = some f ∧ v.same_datum w db = vertical_equivalent f g .Equivalent := by
  have a : v.datum_non_null db = some f := by unfold VerticalCRS.datum_non_null; simp [h]
  have b : w.datum_non_null db = some g := by unfold VerticalCRS.datum_non_null; simp [k]
  refine ⟨a, ?_⟩
  unfold VerticalCRS.same_datum
  rw [a, b]

/-- With neither datum nor ensemble, it has none, and is on the datum of no other system. -/
theorem m1_vertical_no_datum (v w : VerticalCRS ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) (h : v.datum' = none) (k : v.datum_ensemble = none) :
    v.datum_non_null db = none ∧ v.same_datum w db = false := by
  have a : v.datum_non_null db = none := by unfold VerticalCRS.datum_non_null; simp [h, k]
  refine ⟨a, ?_⟩
  unfold VerticalCRS.same_datum
  rw [a]

/-- Spaces, underscores, dashes, slashes, parentheses, dots, ampersands and commas are dropped from a name before two names are compared. -/
theorem m1_folded_drop (a b : String) (c : Char) (h : c = ' ' ∨ c = '_' ∨ c = '-' ∨ c = '/' ∨ c = '(' ∨ c = ')' ∨ c = '.' ∨ c = '&' ∨ c = ',') :
    folded_name (α := ℝ) (a ++ String.singleton c ++ b) = folded_name (α := ℝ) (a ++ b) := by
  have k : (!decide (c = ' ' ∨ c = '_' ∨ c = '-' ∨ c = '/' ∨ c = '(' ∨ c = ')' ∨ c = '.' ∨ c = '&' ∨ c = ',')) = false := by simp only [h, decide_true, Bool.not_true]
  unfold folded_name Rs.chars
  have e : ∀ p : Char → Bool, p c = false → (a ++ String.singleton c ++ b).toList.toArray.filter p = (a ++ b).toList.toArray.filter p := by
    intro p hp
    simp [String.toList_append, List.filter_append, hp]
  rw [e _ k]

/-! ## `Crs` -/

/-- A geodetic or projected system is identified by the method of its kind, without a database; a vertical, compound or engineering one is never identified. -/
theorem m1_identify (d : GeodeticCRS ℝ) (p : ProjectedCRS ℝ) (v : VerticalCRS ℝ) (c : CompoundCRS ℝ) (e : EngineeringCRS ℝ) :
    (Crs.Geodetic d).identify = d.identify ∧ (Crs.Projected p).identify = p.identify_with none ∧ (Crs.Vertical v).identify = #[] ∧
      (Crs.Compound c).identify = #[] ∧ (Crs.Engineering e).identify = #[] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Without a database, the lax compound constructor is the one with none; a pair whose second part is not geographic is not a lax pair. -/
theorem m1_create_lax (n : String) (l : Array (Crs ℝ)) (f : Crs ℝ) (v : VerticalCRS ℝ) (p : ProjectedCRS ℝ) (db : Option (Gen.iso19111.factory.DatabaseContext ℝ)) :
    CompoundCRS.create_lax n l = CompoundCRS.create_lax_with_database n l none ∧ lax_geographic_pair f (.Vertical v) db = .ok none ∧
      lax_geographic_pair f (.Projected p) db = .ok none := ⟨rfl, rfl, rfl⟩

/-- An engineering or projected system is compared to one of its kind by the method of that kind. -/
theorem m1_crs_equivalent_kinds (a b : EngineeringCRS ℝ) (p q : ProjectedCRS ℝ) (c : Equivalence) :
    (Crs.Engineering a).is_equivalent_to_with (.Engineering b) c = a.is_equivalent_to_with b c ∧
    (Crs.Projected p).is_equivalent_to_with (.Projected q) c = p.is_equivalent_to_with q c := ⟨rfl, rfl⟩

/-- Out of the strict criterion, a geographic system is compared as such, however it is held; a projected one is never equivalent to it. -/
theorem m1_crs_geographic (g k : GeographicCRS ℝ) (c : Equivalence) (h : c ≠ .Strict) :
    (Crs.Geographic g).is_equivalent_to_with (.Geographic k) c = g.is_equivalent_to_with k c ∧
    (Crs.Geodetic (.Geographic g)).is_equivalent_to_with (.Geographic k) c = g.is_equivalent_to_with k c ∧
    (Crs.Geographic g).is_equivalent_to_with (.Geodetic (.Geographic k)) c = g.is_equivalent_to_with k c := by
  cases c
  · exact absurd rfl h
  all_goals exact ⟨rfl, rfl, rfl⟩

end ProjModel.Gen.iso19111.equiv
