import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s09
import ProjModel.Gen.iso19111.factory.s10

/-! # `iso19111::factory`: the context of a search for operations, and what it lets through -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

variable {α : Type} [Num α]

/-- A setter of the context answers the context it leaves behind, and the value set is the one read. -/
theorem context_setters (c : CoordinateOperationContext α) (g : GridAvailabilityUse) (n : AlternativeGridNames)
    (u : CrsExtentUse) (b : BallparkUse) (p : SpatialCriterion) (i : IntermediateCrsUse) (o : SupersededOperations) (a : α) :
    (c.set_grid_availability_use g).1 = (c.set_grid_availability_use g).2 ∧ (c.set_grid_availability_use g).1.grid_availability = g
      ∧ (c.set_alternative_grid_names n).1.uses_proj_grid_names = decide (n = .Proj)
      ∧ (c.set_crs_extent_use u).1.disallows_empty_intersection = decide (u ≠ .Ignore)
      ∧ (c.set_ballpark_use b).1.ballpark = b ∧ (c.set_spatial_criterion p).1.spatial_criterion = p
      ∧ (c.set_intermediate_crs_use i).1.intermediate_use = i ∧ (c.set_superseded_operations o).1.superseded = o
      ∧ (c.set_desired_accuracy a).1.desired_accuracy = a := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  cases u <;> rfl

/-- Grids that are missing discard an operation under two policies only. -/
theorem discards_missing_grids_iff (c : CoordinateOperationContext α) :
    c.discards_missing_grids = true ↔ c.grid_availability = .KnownAvailable ∨ c.grid_availability = .DiscardIfMissing := by
  unfold CoordinateOperationContext.discards_missing_grids
  cases c.grid_availability <;> simp

/-- When the extents of the CRSs are ignored none is read, even one that was inherited. -/
theorem crs_extents_ignored (c : CoordinateOperationContext α) (a b : model.Crs α) (h : c.crs_extent_use = .Ignore) :
    crs_extents_of c a b = (none, none) := by
  unfold crs_extents_of
  rw [h]

/-- The extents a context inherited are the ones used, whatever the CRSs; and they are inherited only once. -/
theorem inherited_extents_used (c : CoordinateOperationContext α) (a b x y : model.Crs α) (h : c.crs_extent_use ≠ .Ignore) :
    crs_extents_of (c.with_inherited_extents a b) x y = crs_extents_of c a b ∨ c.inherited_extents.isSome = true := by
  cases hi : c.inherited_extents with
  | some _ => right; rfl
  | none =>
    left
    unfold crs_extents_of CoordinateOperationContext.with_inherited_extents
    simp only [hi, Option.isNone_none, ite_true]
    show (match (some (crs_extent a, crs_extent b), c.crs_extent_use) with
      | (_, .Ignore) => (none, none)
      | (some (s, t), _) => (s, t)
      | _ => _) = _
    cases hu : c.crs_extent_use <;> first | rfl | exact absurd hu h

theorem with_inherited_extents_once (c : CoordinateOperationContext α) (a b x y : model.Crs α) :
    (c.with_inherited_extents a b).with_inherited_extents x y = c.with_inherited_extents a b := by
  have e : ∀ (c : CoordinateOperationContext α) (a b : model.Crs α), c.with_inherited_extents a b
      = if c.inherited_extents.isNone = true then { c with inherited_extents := some (crs_extent a, crs_extent b) } else c := by
    intro c a b
    unfold CoordinateOperationContext.with_inherited_extents
    split_ifs <;> simp_all <;> rfl
  rw [e c, e]
  split_ifs with h k <;> simp_all

/-- An authority named by the caller is the only candidate, and the database is not asked; `any` is no restriction. -/
theorem candidate_authorities_named (db : DatabaseContext α) (authority source target : String) (h : authority ≠ "") :
    candidate_authorities db authority source target = .ok #[if authority = "any" then "" else authority] := by
  unfold candidate_authorities
  have : ¬ authority.isEmpty = true := by simpa [String.isEmpty_iff] using h
  simp only [this]
  rfl

/-- An authority named in the context leaves no other for the pivots. -/
theorem pivot_authorities_named (c : CoordinateOperationContext α) (source target : String) (h : c.authority ≠ "") :
    pivot_authorities c source target = .ok #[] := by
  unfold pivot_authorities
  have : ¬ c.authority.isEmpty = true := by simpa [String.isEmpty_iff] using h
  simp only [this]
  rfl

/-- When there are several candidates for the pivots, there are at least two: a single one restricts nothing. -/
theorem pivot_authorities_size (c : CoordinateOperationContext α) (source target : String) (r : Array String)
    (h : pivot_authorities c source target = .ok r) : r.size ≠ 1 := by
  unfold pivot_authorities at h
  by_cases e : c.authority.isEmpty = true
  · simp only [e, not_true_eq_false, ite_false] at h
    obtain ⟨l, _, h⟩ := LotC.bind_eq_ok h
    cases h
    split_ifs with k
    · simp only [Int.ofNat_eq_natCast] at k; omega
    · simp
  · simp only [e] at h
    cases h; simp

/-- OGC defines three temporal CRSs, and the one found carries the identifier asked for. -/
theorem ogc_temporal_crs_iff (code : String) :
    ((ogc_temporal_crs (α := α) code).isSome = true ↔ code = "AnsiDate" ∨ code = "JulianDate" ∨ code = "UnixTime")
      ∧ ∀ c, ogc_temporal_crs (α := α) code = some c → c.identifiers = #[model.Identifier.new (α := α) "OGC" code] := by
  unfold ogc_temporal_crs
  split
  · exact ⟨⟨fun _ => .inl rfl, fun _ => rfl⟩, by rintro c h; cases h; rfl⟩
  · exact ⟨⟨fun _ => .inr (.inl rfl), fun _ => rfl⟩, by rintro c h; cases h; rfl⟩
  · exact ⟨⟨fun _ => .inr (.inr rfl), fun _ => rfl⟩, by rintro c h; cases h; rfl⟩
  · rename_i a b c
    refine ⟨⟨fun h => (by cases h), fun h => ?_⟩, fun c h => (by cases h)⟩
    rcases h with h | h | h
    · exact absurd h a
    · exact absurd h b
    · exact absurd h c

/-- No area is called too small when there is no operation, or ten and more. -/
theorem has_too_small_areas_count (ops : Array (model.CoordinateOperation α)) (s t : model.Crs α)
    (c : CoordinateOperationContext α) (h : ops = #[] ∨ 10 ≤ ops.size) : has_too_small_areas ops s t c = false := by
  unfold has_too_small_areas
  have : (ops.isEmpty = true) ∨ (Int.ofNat ops.size) ≥ (10 : Int) := by
    rcases h with rfl | h
    · left; rfl
    · right; simp only [Int.ofNat_eq_natCast]; omega
  rw [ite_eq_left this]
  rfl

/-- Two CRSs with the same first identifier are the same CRS, and the order of the two does not matter then. -/
theorem same_registered_crs_of_id (a b : model.Crs α) (i j : model.Identifier) (ha : Rs.getO (model.Crs.identifiers a) 0 = some i)
    (hb : Rs.getO (model.Crs.identifiers b) 0 = some j)
    (hs : Rs.eqIgnoreCase (i.code_space' (α := α)) (j.code_space' (α := α)) = true) (hc : i.code' (α := α) = j.code' (α := α)) :
    same_registered_crs a b = true ∧ same_registered_crs b a = true := by
  have hs' : Rs.eqIgnoreCase (j.code_space' (α := α)) (i.code_space' (α := α)) = true := by
    simp only [Rs.eqIgnoreCase, beq_iff_eq] at hs ⊢; exact hs.symm
  constructor
  · simp only [same_registered_crs, ha, hb]; simp [hs, hc]
  · simp only [same_registered_crs, ha, hb]; simp [hs', hc]

/-- A link between a geographic and a geocentric CRS needs the same name on both sides, and one CRS of each kind. -/
theorem link_needs_same_name (a b : model.Crs α) (c : model.Conversion α) (h : geographic_geocentric_link a b = some c) :
    a.name = b.name ∧ (((geographic_of a).isSome = true ∧ is_geocentric_crs b = true)
      ∨ (is_geocentric_crs a = true ∧ (geographic_of b).isSome = true)) := by
  unfold geographic_geocentric_link at h
  by_cases n : a.name ≠ b.name
  · rw [ite_eq_left n] at h; cases h
  · rw [ite_eq_right n] at h
    refine ⟨not_not.mp n, ?_⟩
    dsimp only at h
    by_cases k : ((geographic_of a).isSome = true ∧ is_geocentric_crs b = true)
      ∨ (is_geocentric_crs a = true ∧ (geographic_of b).isSome = true)
    · exact k
    · rw [ite_eq_right k] at h; cases h

/-- With fewer than two steps there is no direction to mend: the steps stay. -/
theorem fix_directions_short (steps : Array (model.ConcatenatedStep α)) (a b : model.Crs α) (h : steps.size < 2) :
    fix_unspecified_step_directions steps a b = steps := by
  unfold fix_unspecified_step_directions
  have : (Int.ofNat steps.size) < (2 : Int) := by simp only [Int.ofNat_eq_natCast]; omega
  simp only [this]
  rfl

end ProjModel.Gen.iso19111.factory.M2
