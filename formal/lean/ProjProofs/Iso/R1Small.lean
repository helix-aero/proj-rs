import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.iso19111.factory.s18

/-! # `iso19111::factory`: the extent of a compound CRS, the operation suggested for a point, the file of a grid -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel.R1Small

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem r1exact (p : buildop.OpProps) : ∃ c : Conversion ℝ, Conversion.create_geographic_geocentric p = .ok c ∧ c.method.code_space = "EPSG"
    ∧ c.method.code = "9602" ∧ c.parameters = #[] := ⟨_, rfl, rfl, rfl, by simp⟩

/-- Between a geographic and a geocentric CRS there is always an exact way, over the reals: the conversion EPSG:9602, without a parameter, that goes from the
source to the target in the order they are given. -/
theorem r1_geographic_geocentric (source target : Crs ℝ) :
    ∃ c, geographic_geocentric source target = some c ∧ c.source = some source ∧ c.target = some target
      ∧ c.method.code_space = "EPSG" ∧ c.method.code = "9602" ∧ c.parameters = #[] := by
  obtain ⟨c, h, a, b, d⟩ := r1exact (buildop.OpProps.name' (α := ℝ) (buildop.OpProps.new (α := ℝ)) (operation_crs_name "Conversion" source target))
  refine ⟨c.with_endpoints source target, ?_, rfl, rfl, a, b, d⟩
  unfold geographic_geocentric
  dsimp only
  rw [h]
  rfl

/-- The height given with a point changes the operation suggested only for a geocentric source: for any other, the suggestion for a longitude and a latitude,
or an easting and a northing, is the one for the same point at any height. A single operation is suggested wherever the point is, and an empty list
never gives any. -/
theorem r1_suggested_operation (f : CoordinateOperationFactory) (operations : Array (CoordinateOperation α)) (source : Crs α) (x y z : α) :
    ((∀ g, suggest.source_kind source ≠ .ok (some (.Geocentric g))) →
        f.suggested_operation operations source (x, y) = f.suggested_operation_xyz operations source (x, y, z))
      ∧ (operations.size = 1 → f.suggested_operation_xyz operations source (x, y, z) = .ok (some 0))
      ∧ (operations = #[] → ∀ i, f.suggested_operation_xyz operations source (x, y, z) ≠ .ok (some i)) := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · show suggest.suggested_forward operations source (x, y, 0.0) = suggest.suggested_forward operations source (x, y, z)
    unfold suggest.suggested_forward
    cases k : suggest.source_kind source with
    | error e => rfl
    | ok kind =>
      cases kind with
      | none => rfl
      | some kind =>
        cases kind with
        | Geocentric g => exact absurd k (h g)
        | Geographic _ => rfl
        | Projected _ => rfl
  · show suggest.suggested_forward operations source (x, y, z) = _
    unfold suggest.suggested_forward
    rw [ite_eq_left (by rw [h]; rfl)]
    rfl
  · rintro rfl i h
    replace h : suggest.suggested_forward #[] source (x, y, z) = .ok (some i) := h
    unfold suggest.suggested_forward at h
    rw [ite_eq_right (by simp)] at h
    obtain ⟨kind, _, h⟩ := LotC.bind_eq_ok h
    cases kind with
    | none => cases h
    | some kind => cases h

private def r1meet : Option (ObjectDomain α) → ObjectDomain α → Option (Option (ObjectDomain α))
  | none, p => some (some p)
  | some s, p => (intersect_extents s p).map some

private theorem r1parts (rec' : Crs α → Option (ObjectDomain α)) (f : Crs α → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))))
    (hn : ∀ c s, rec' c = none → f c s = some (.yield s)) (h0 : ∀ c p, rec' c = some p → f c none = some (.yield (some p)))
    (h1 : ∀ c p s, rec' c = some p → f c (some s) = (intersect_extents s p).map (fun e => .yield (some e))) :
    ∀ (l : List (Crs α)) (init : Option (ObjectDomain α)), forIn l init f
      = (l.filterMap rec').foldlM r1meet init := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons c l ih =>
    intro init
    rw [List.forIn_cons]
    cases hc : rec' c with
    | none => rw [hn c init hc, List.filterMap_cons_none hc]; exact ih init
    | some p =>
      rw [List.filterMap_cons_some hc, List.foldlM_cons]
      cases init with
      | none => rw [h0 c p hc]; exact ih (some p)
      | some s =>
        rw [h1 c p s hc]
        cases hq : intersect_extents s p with
        | none => simp [r1meet, hq]
        | some e =>
          have := ih (some e)
          simpa [r1meet, hq] using this

private theorem r1array (rec' : Crs α → Option (ObjectDomain α)) (f : Crs α → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))))
    (hn : ∀ c s, rec' c = none → f c s = some (.yield s)) (h0 : ∀ c p, rec' c = some p → f c none = some (.yield (some p)))
    (h1 : ∀ c p s, rec' c = some p → f c (some s) = (intersect_extents s p).map (fun e => .yield (some e))) (a : Array (Crs α)) (init : Option (ObjectDomain α)) :
    forIn a init f = (a.toList.filterMap rec').foldlM r1meet init := by
  rw [← Array.forIn_toList]
  exact r1parts rec' f hn h0 h1 a.toList init

/-- The extent of a compound CRS that has no domain of its own comes from its parts, those without an extent left out: the extent of the only part that has
one (a projected CRS with a vertical one without a domain), or what two parts have in common, which is nothing when they do not meet. -/
theorem r1_crs_extent_compound (rec' : Crs α → Option (ObjectDomain α)) (c : CompoundCRS α) (own : (Crs.Compound c).domains[0]? = none) :
    (∀ p, c.components'.toList.filterMap rec' = [p] → crs_extent.once rec' (.Compound c) = some p)
      ∧ (∀ p q, c.components'.toList.filterMap rec' = [p, q] → crs_extent.once rec' (.Compound c) = intersect_extents p q)
      ∧ (c.components'.toList.filterMap rec' = [] → crs_extent.once rec' (.Compound c) = none) := by
  have own' : Rs.getO (Crs.Compound c).domains 0 = none := own
  have key : crs_extent.once rec' (.Compound c)
      = ((c.components'.toList.filterMap rec').foldlM (m := Option) r1meet none).bind id := by
    unfold crs_extent.once
    dsimp only
    rw [own']
    dsimp only
    rw [r1array rec' _ ?_ ?_ ?_]
    · generalize List.foldlM (m := Option) (r1meet (α := α)) none _ = x
      cases x with
      | none => rfl
      | some e => cases e <;> rfl
    · intro c s h; rw [h]; rfl
    · intro c p h; rw [h]; rfl
    · intro c p s h
      simp only [h]
      cases intersect_extents s p <;> simp <;> rfl
  refine ⟨fun p h => ?_, fun p q h => ?_, fun h => ?_⟩
  · rw [key, h]; rfl
  · rw [key, h]
    cases hq : intersect_extents p q <;> simp [r1meet, hq]
  · rw [key, h]; rfl

/-- The file of a grid: one found on the disk is always taken, also with the network on, and with the network off nothing else is: a name that is nowhere
on the disk then gives no file. -/
theorem r1_open_resource_file (db : DatabaseContext α) (name : String) :
    (∀ path, Gen.gridpath.resolve (α := α) name = some path → db.open_resource_file name = some path)
      ∧ ((Gen.network.context (α := α)).enabled = false → db.open_resource_file name = Gen.gridpath.resolve (α := α) name) := by
  have found : ∀ path, Gen.gridpath.resolve (α := α) name = some path → db.open_resource_file name = some path := by
    intro path h
    unfold DatabaseContext.open_resource_file DatabaseContext.open_resource_file.once
    rw [h]; rfl
  refine ⟨found, fun off => ?_⟩
  cases h : Gen.gridpath.resolve (α := α) name with
  | some path => exact found path h
  | none =>
    have no : Gen.network.decide_download (α := α) name = none := by
      unfold Gen.network.decide_download
      dsimp only
      rw [ite_eq_left (Or.inl (by rw [off]; exact Bool.false_ne_true))]
    have shut : ∀ f, Gen.network.open_remote_grid_with (α := α) name f = none := by
      intro f
      unfold Gen.network.open_remote_grid_with
      rw [no]; rfl
    unfold DatabaseContext.open_resource_file DatabaseContext.open_resource_file.once
    rw [h]
    dsimp only [Id.run, pure, bind]
    rw [shut]

/-- The two ways to write in a database accept and refuse the same statements: only the words of the error change. -/
theorem r1_execute (db : DatabaseContext α) (sql : String) : db.execute_sql sql = .ok () ↔ db.execute_batch sql = .ok () := by
  unfold DatabaseContext.execute_sql DatabaseContext.execute_batch
  cases db.write_batch sql with
  | error e => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | ok x =>
    cases x with
    | error e => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | ok u => exact ⟨fun _ => rfl, fun _ => rfl⟩

end ProjModel.R1Small
