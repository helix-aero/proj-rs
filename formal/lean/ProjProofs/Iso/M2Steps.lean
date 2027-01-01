import ProjProofs.LemmasC
import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the end points of the steps, and what is set on an operation -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory LotC

section any
variable {α : Type} [Num α]

/-- A step run in reverse starts where it ends. -/
theorem effective_endpoints_reverse (s : model.ConcatenatedStep α) :
    effective_endpoints { s with reverse := !s.reverse } = (effective_endpoints s).swap := by
  obtain ⟨o, r⟩ := s
  cases r <;> rfl

/-- The end points given to a step that is a conversion are the ones it then has, in the direction it runs. -/
theorem set_effective_endpoints_reads_back (s : model.ConcatenatedStep α) (c : model.Conversion α)
    (h : s.operation = .Conversion c) (a b : model.Crs α) :
    effective_endpoints (set_effective_endpoints s a b) = (some a, some b)
      ∧ (set_effective_endpoints s a b).reverse = s.reverse := by
  obtain ⟨o, r⟩ := s
  dsimp only at h
  subst h
  cases r <;> exact ⟨rfl, rfl⟩

/-- A step that is not a conversion keeps its end points: nothing is changed in it. -/
theorem set_effective_endpoints_other (s : model.ConcatenatedStep α) (h : ∀ c, s.operation ≠ .Conversion c)
    (a b : model.Crs α) : set_effective_endpoints s a b = s ∧ set_conversion_endpoints s a b = s := by
  obtain ⟨o, r⟩ := s
  cases o with
  | Conversion c => exact absurd rfl (h c)
  | Transformation _ => cases r <;> exact ⟨rfl, rfl⟩
  | Concatenated _ => cases r <;> exact ⟨rfl, rfl⟩

/-- Setting the end points twice is the same as setting the last ones. -/
theorem set_conversion_endpoints_twice (s : model.ConcatenatedStep α) (a b a' b' : model.Crs α) :
    set_conversion_endpoints (set_conversion_endpoints s a b) a' b' = set_conversion_endpoints s a' b' := by
  obtain ⟨o, r⟩ := s
  cases o <;> rfl

/-- The interpolation CRS set on an operation, of any kind, is the one read back. -/
theorem interpolation_reads_back (o : model.CoordinateOperation α) (c d : model.Crs α) :
    interpolation_of (set_interpolation_of o c) = some c
      ∧ set_interpolation_of (set_interpolation_of o c) d = set_interpolation_of o d := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Setting the epochs of an operation twice is the same as setting the last ones, and its interpolation CRS stays. -/
theorem with_epochs_twice (o : model.CoordinateOperation α) (a b a' b' : Option α) :
    with_epochs (with_epochs o a b) a' b' = with_epochs o a' b' ∧ interpolation_of (with_epochs o a b) = interpolation_of o := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- `with_identified` changes the identification of a geodetic CRS and not its kind. -/
theorem with_identified_class (c : model.GeodeticCRS α) (i j : model.Identified α) :
    geodetic_class (with_identified c i) = geodetic_class c ∧ model.GeodeticCRS.identifiers (with_identified c i) = i.identifiers
      ∧ with_identified (with_identified c i) j = with_identified c j := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- A geocentric CRS is a geodetic one; a geodetic CRS in the sense of `is_geodetic` always has a geodetic part. -/
theorem geodetic_kinds (c : model.Crs α) :
    (is_geocentric_crs c = true → is_geodetic c = true ∧ crs_qualifier c = " (geocentric)" ∧ axis_count c = 3)
      ∧ (is_geodetic c = true → (as_geodetic c).isSome = true) := by
  constructor
  · intro h
    cases c with
    | Geodetic g => cases g <;> first | (cases h; done) | exact ⟨rfl, rfl, rfl⟩
    | _ => cases h
  · intro h
    cases c <;> first | rfl | (cases h; done)

/-- A CRS that is not geodetic has no ensemble of its own, no axis counted and no qualifier. -/
theorem not_geodetic (c : model.Crs α) (h : as_geodetic c = none) :
    ensemble_of c = none ∧ is_geodetic c = false ∧ is_geocentric_crs c = false := by
  cases c <;> first | exact ⟨rfl, rfl, rfl⟩ | (cases h; done)

/-- `same_authority` holds when the first identifier of the source is among those of the base, code space and code. -/
theorem same_authority_iff (source : model.Crs α) (base : model.GeodeticCRS α) :
    same_authority source base = true ↔ ∃ i, Rs.getO (model.Crs.identifiers source) 0 = some i
      ∧ ∃ j ∈ model.GeodeticCRS.identifiers base, j.code_space' (α := α) = i.code_space' (α := α) ∧ j.code' (α := α) = i.code' (α := α) := by
  unfold same_authority
  cases h : Rs.getO (model.Crs.identifiers source) 0 with
  | none => simp [h]
  | some i =>
    simp only [Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, exists_eq_left', id_run, id_pure]

/-- An operation that is not a chain counts for one step, a conversion too. -/
theorem step_count_single (o : model.CoordinateOperation α) (h : ∀ c, o ≠ .Concatenated c) :
    transformation_step_count o = 1 := by
  cases o with
  | Concatenated c => exact absurd rfl (h c)
  | _ => rfl

/-- A chain never counts more steps than it has, except when it is written as a PROJ string: it then counts for one. -/
theorem step_count_chain (c : model.ConcatenatedOperation α) :
    (c.proj_based.isNone = true → 0 ≤ transformation_step_count (.Concatenated c)
        ∧ transformation_step_count (.Concatenated c) ≤ c.steps'.size)
      ∧ (c.proj_based.isNone = false → transformation_step_count (.Concatenated c) = 1) := by
  constructor
  · intro h
    simp only [transformation_step_count, h, ite_true]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr Array.size_filter_le⟩
  · intro h
    simp [transformation_step_count, h]

/-- A single operation is never a useless pivot, nor a result with a PROJ step in it. -/
theorem useless_pivot_single (o : model.CoordinateOperation α) (h : ∀ c, o ≠ .Concatenated c) (s t : String × String) :
    useless_pivot o s t = false ∧ only_results_with_proj_step #[o] = false := by
  cases o with
  | Concatenated c => exact absurd rfl (h c)
  | _ => constructor <;> simp [useless_pivot, only_results_with_proj_step]

/-- The key of an identifier of a transformation tells the row: two rows with the same key are the same row. -/
theorem trfm_key_iff (a b : DatumTrfm α) : a.key = b.key ↔ a.table = b.table ∧ a.auth = b.auth ∧ a.code = b.code := by
  simp [DatumTrfm.key]

/-- An extent without a box limits nothing: it holds every other, and every other holds it. -/
theorem extent_contains_no_box (a b : model.ObjectDomain α) (h : a.bounding_box = none) :
    extent_contains a b = true ∧ extent_contains b a = true := by
  unfold extent_contains
  rw [h]
  cases b.bounding_box <;> exact ⟨rfl, rfl⟩

/-- When one box holds the other, the smaller extent is kept, as it was, with its name. -/
theorem intersect_extents_inner (a b : model.ObjectDomain α) (l r : model.BoundingBox α) (ha : a.bounding_box = some l)
    (hb : b.bounding_box = some r) :
    (l.contains r = true → intersect_extents a b = some b)
      ∧ (l.contains r = false → r.contains l = true → intersect_extents a b = some a) := by
  unfold intersect_extents
  rw [ha, hb]
  constructor
  · intro h; simp [h]
  · intro h k; simp [h, k]

/-- An extent without a box does not limit the one read so far. -/
theorem intersect_extents_no_box (a b : model.ObjectDomain α) (h : a.bounding_box = none ∨ b.bounding_box = none) :
    intersect_extents a b = some a := by
  unfold intersect_extents
  rcases h with h | h
  · rw [h]
  · rw [h]
    cases model.ObjectDomain.bounding_box a <;> rfl

/-- The EPSG code of a parameter is zero when the parameter comes from another authority. -/
theorem epsg_code_of_parameter_spec (p : model.Parameter α) :
    (p.code_space' ≠ "EPSG" → epsg_code_of_parameter p = 0) := by
  intro h; simp [epsg_code_of_parameter, h]

/-- An empty value is zero in its own unit; one that is not a number is refused; the unit is kept unless it is 9110, the
sexagesimal degrees, which become degrees. -/
theorem normalize_measure_spec (u v : String) (r : α × String) (h : normalize_measure u v = .ok r) :
    (u = "9110" → r.2 = "9102") ∧ (u ≠ "9110" → r.2 = u
      ∧ (v = "" → r.1 = 0.0) ∧ (v ≠ "" → (Rs.parseF v : Except Unit α) = .ok r.1)) := by
  unfold normalize_measure at h
  by_cases hu : u = "9110"
  · refine ⟨fun _ => ?_, fun k => absurd hu k⟩
    simp only [hu, ite_true] at h
    obtain ⟨n, _, h⟩ := LotC.bind_eq_ok h
    cases h; rfl
  · refine ⟨fun k => absurd k hu, fun _ => ?_⟩
    simp only [hu, ite_false] at h
    by_cases hv : v = ""
    · subst hv
      cases h
      exact ⟨rfl, fun _ => rfl, fun k => absurd rfl k⟩
    · have hv' : ¬ v.isEmpty = true := by simpa [String.isEmpty_iff] using hv
      simp only [hv', ite_false] at h
      cases hp : (Rs.parseF v : Except Unit α) with
      | error e => rw [hp] at h; cases h
      | ok n => rw [hp] at h; cases h; exact ⟨rfl, fun k => absurd k hv, fun _ => rfl⟩

end any

/-- Over the reals, `same_unit` tells apart two units of different kinds, and takes a unit for itself. -/
theorem same_unit_real (a b : model.UnitOfMeasure ℝ) :
    same_unit a a = true ∧ (same_unit a b = true → a.kind' = b.kind') := by
  constructor
  · simp only [same_unit, equiv.close_si_refl _ _ (show (0 : ℝ) ≤ 1.0e-15 by norm_num), decide_true, Bool.and_self]
  · intro h
    simp only [same_unit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

end ProjModel.Gen.iso19111.factory.M2
