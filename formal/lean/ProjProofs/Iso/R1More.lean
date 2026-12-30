import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s16

/-! # `iso19111::factory`: the extent of a chain, the null operations of an ensemble, the datum name of a WKT 1 text -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1More

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private def r1meet : Option (ObjectDomain α) → ObjectDomain α → Option (Option (ObjectDomain α))
  | none, p => some (some p)
  | some s, p => (intersect_extents s p).map some

private theorem r1parts {γ : Type} (rec' : γ → Option (ObjectDomain α)) (f : γ → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))))
    (hn : ∀ c s, rec' c = none → f c s = some (.yield s)) (h0 : ∀ c p, rec' c = some p → f c none = some (.yield (some p)))
    (h1 : ∀ c p s, rec' c = some p → f c (some s) = (intersect_extents s p).map (fun e => .yield (some e))) :
    ∀ (l : List γ) (init : Option (ObjectDomain α)), forIn l init f = (l.filterMap rec').foldlM r1meet init := by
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

private theorem r1array {γ : Type} (rec' : γ → Option (ObjectDomain α)) (f : γ → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))))
    (hn : ∀ c s, rec' c = none → f c s = some (.yield s)) (h0 : ∀ c p, rec' c = some p → f c none = some (.yield (some p)))
    (h1 : ∀ c p s, rec' c = some p → f c (some s) = (intersect_extents s p).map (fun e => .yield (some e))) (a : Array γ) (init : Option (ObjectDomain α)) :
    forIn a init f = (a.toList.filterMap rec').foldlM r1meet init := by
  rw [← Array.forIn_toList]
  exact r1parts rec' f hn h0 h1 a.toList init

/-- The extent of a chain without a domain of its own comes from its steps, those without an extent left out: the extent of the only step that has one,
what two steps have in common, which is nothing when they do not meet, and nothing when no step has any. -/
theorem r1_operation_extent_chain (rec' : CoordinateOperation α → Option (ObjectDomain α)) (c : ConcatenatedOperation α)
    (own : (CoordinateOperation.Concatenated c).domains[0]? = none) :
    let parts := c.steps.toList.filterMap fun step => rec' step.operation
    (∀ p, parts = [p] → operation_extent.once rec' (.Concatenated c) = some p)
      ∧ (∀ p q, parts = [p, q] → operation_extent.once rec' (.Concatenated c) = intersect_extents p q)
      ∧ (parts = [] → operation_extent.once rec' (.Concatenated c) = none) := by
  intro parts
  have own' : Rs.getO (CoordinateOperation.Concatenated c).domains 0 = none := own
  have key : operation_extent.once rec' (.Concatenated c) = (parts.foldlM (m := Option) r1meet none).bind id := by
    unfold operation_extent.once
    dsimp only
    rw [ite_eq_right (by simp), own']
    dsimp only
    rw [r1array (fun step : ConcatenatedStep α => rec' step.operation) _ ?_ ?_ ?_]
    · show (List.foldlM (m := Option) (r1meet (α := α)) none parts).bind _ = _
      generalize List.foldlM (m := Option) (r1meet (α := α)) none parts = x
      cases x with
      | none => rfl
      | some e => cases e <;> rfl
    · intro c s h; simp [h]
    · intro c p h; simp [h]
    · intro c p s h
      simp only [h]
      cases intersect_extents s p <;> simp <;> rfl
  refine ⟨fun p h => ?_, fun p q h => ?_, fun h => ?_⟩
  · rw [key, h]; rfl
  · rw [key, h]
    cases hq : intersect_extents p q <;> simp [r1meet, hq]
  · rw [key, h]; rfl

/-- A step of PROJ between an ensemble and one of its members, in one direction or the other. -/
def R1Null (o : CoordinateOperation α) : Prop :=
  (∀ c, o ≠ .Concatenated c) ∧ (∃ i ∈ o.identifiers, Rs.contains (i.code_space' (α := α)) (Rs.pStr "PROJ") = true)
    ∧ ∃ s t, o.source_crs = some s ∧ o.target_crs = some t ∧ (member_of_ensemble s t = true ∨ member_of_ensemble t s = true)

/-- A search has found nothing but the null operation of an ensemble exactly when it has found something, everything found is a chain, and each chain
has a step of PROJ between an ensemble and one of its members. -/
theorem r1_only_ensemble_null_operations (operations : Array (CoordinateOperation α)) :
    only_ensemble_null_operations operations = true
      ↔ operations ≠ #[] ∧ ∀ o ∈ operations, ∃ c, o = .Concatenated c ∧ ∃ step ∈ c.steps, R1Null step.operation := by
  unfold only_ensemble_null_operations
  rw [Bool.and_eq_true, Array.all_eq_true']
  refine and_congr (by simp) (forall_congr' fun o => forall_congr' fun _ => ?_)
  cases o with
  | Conversion c => exact ⟨fun h => (by cases h), fun ⟨c, h, _⟩ => (by cases h)⟩
  | Transformation t => exact ⟨fun h => (by cases h), fun ⟨c, h, _⟩ => (by cases h)⟩
  | Concatenated c =>
    rw [show (∃ c', CoordinateOperation.Concatenated c = .Concatenated c' ∧ ∃ step ∈ c'.steps, R1Null step.operation) ↔ ∃ step ∈ c.steps, R1Null step.operation
      from ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨c, rfl, h⟩⟩]
    show Array.any _ _ = true ↔ _
    rw [Array.any_eq_true']
    refine exists_congr fun step => and_congr_right fun _ => ?_
    generalize step.operation = o
    have ends : ∀ x y : Option (Crs α), (Id.run (match (x, y) with
        | (some source, some target) => (pure (member_of_ensemble source target || member_of_ensemble target source) : Id Bool)
        | _ => pure false)) = true ↔ ∃ s t, x = some s ∧ y = some t ∧ (member_of_ensemble s t = true ∨ member_of_ensemble t s = true) := by
      intro x y
      cases x <;> cases y <;> simp [Id.run, pure]
    cases o with
    | Conversion c =>
      by_cases k : (c.identifiers.any fun i => Rs.contains (i.code_space' (α := α)) (Rs.pStr "PROJ")) = true
      · refine Iff.trans ?_ ((ends c.source_crs c.target_crs).trans ⟨fun h => ⟨fun _ h => (by cases h), Array.any_eq_true'.mp k, h⟩, fun h => h.2.2⟩)
        dsimp only
        rw [ite_eq_right (by simpa using k)]
        rfl
      · refine ⟨fun h => ?_, fun h => absurd (Array.any_eq_true'.mpr h.2.1) k⟩
        dsimp only at h
        rw [ite_eq_left k] at h
        cases h
    | Transformation c =>
      by_cases k : (c.identifiers.any fun i => Rs.contains (i.code_space' (α := α)) (Rs.pStr "PROJ")) = true
      · refine Iff.trans ?_ ((ends c.source_crs c.target_crs).trans ⟨fun h => ⟨fun _ h => (by cases h), Array.any_eq_true'.mp k, h⟩, fun h => h.2.2⟩)
        dsimp only
        rw [ite_eq_right (by simpa using k)]
        rfl
      · refine ⟨fun h => ?_, fun h => absurd (Array.any_eq_true'.mpr h.2.1) k⟩
        dsimp only at h
        rw [ite_eq_left k] at h
        cases h
    | Concatenated c => exact ⟨fun h => (by revert h; simp [Id.run, pure]), fun h => absurd rfl (h.1 c)⟩

/-- The datum name written for a WKT 1 text is never made up: `World Geodetic System 1984` for `WGS_1984`, and for any other name that has an underscore, the name of
the first frame of a search in the registry when the text is that name or one of its aliases, or the official name of an alias. In every
other case the text comes back as it is. -/
theorem r1_wkt1_datum_name (db : DatabaseContext α) (datum : Option String) :
    let n := datum.getD "unnamed"
    let f := AuthorityFactory.create db ""
    let r := db.wkt1_datum_name datum
    r = n ∨ (n = "WGS_1984" ∧ r = "World Geodetic System 1984")
      ∨ (Rs.contains n (Rs.pChar '_') = true
        ∧ ((∃ found frame, f.create_objects_from_name n #[.GeodeticReferenceFrame] .Approximate 1 = .ok found
            ∧ found[0]? = some (.Datum (.Geodetic frame)) ∧ r = frame.name
            ∧ (equiv.equivalent_name (α := α) n frame.name = true ∨ ∃ i, frame.identifiers[0]? = some i
              ∧ ∃ other ∈ db.get_aliases (i.code_space' (α := α)) (i.code' (α := α)) frame.name "geodetic_datum" "", equiv.equivalent_name (α := α) n other = true))
          ∨ ∃ official, f.official_name_from_alias n (some "geodetic_datum") none .Equivalent = .ok (some official) ∧ r = official.name)) := by
  intro n f r
  have last : ∀ v, v = (match f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
      | .ok (some official) => official.name | _ => n) → Rs.contains n (Rs.pChar '_') = true →
        v = n ∨ ∃ official, f.official_name_from_alias n (some "geodetic_datum") none .Equivalent = .ok (some official) ∧ v = official.name := by
    rintro v rfl _
    split
    · rename_i official h; exact Or.inr ⟨official, h, rfl⟩
    · exact Or.inl rfl
  subst r
  unfold DatabaseContext.wkt1_datum_name
  dsimp only
  by_cases a : n = "WGS_1984"
  · rw [ite_eq_left a]; exact Or.inr (Or.inl ⟨a, rfl⟩)
  rw [ite_eq_right a]
  by_cases b : Rs.contains n (Rs.pChar '_') = true
  swap
  · rw [ite_eq_left b]; exact Or.inl rfl
  rw [ite_eq_right (by simpa using b)]
  have tail : ∀ v, v = (match f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
      | .ok (some official) => official.name | _ => n) →
        v = n ∨ (n = "WGS_1984" ∧ v = "World Geodetic System 1984")
      ∨ (Rs.contains n (Rs.pChar '_') = true
        ∧ ((∃ found frame, f.create_objects_from_name n #[.GeodeticReferenceFrame] .Approximate 1 = .ok found
            ∧ found[0]? = some (.Datum (.Geodetic frame)) ∧ v = frame.name
            ∧ (equiv.equivalent_name (α := α) n frame.name = true ∨ ∃ i, frame.identifiers[0]? = some i
              ∧ ∃ other ∈ db.get_aliases (i.code_space' (α := α)) (i.code' (α := α)) frame.name "geodetic_datum" "", equiv.equivalent_name (α := α) n other = true))
          ∨ ∃ official, f.official_name_from_alias n (some "geodetic_datum") none .Equivalent = .ok (some official) ∧ v = official.name)) := by
    intro v h
    rcases last v h b with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨b, Or.inr h⟩)
  split
  · rename_i found hf
    split
    · rename_i frame hg
      split
      · rename_i eq
        exact Or.inr (Or.inr ⟨b, Or.inl ⟨found, frame, hf, hg, rfl, Or.inl eq⟩⟩)
      · split
        · rename_i i hi
          split
          · rename_i any
            obtain ⟨other, ho, he⟩ := Array.any_eq_true'.mp any
            exact Or.inr (Or.inr ⟨b, Or.inl ⟨found, frame, hf, hg, rfl, Or.inr ⟨i, hi, other, ho, he⟩⟩⟩)
          · refine tail _ ?_
            cases f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
            | error e => rfl
            | ok o => cases o <;> rfl
        · refine tail _ ?_
          cases f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
          | error e => rfl
          | ok o => cases o <;> rfl
    · refine tail _ ?_
      cases f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
      | error e => rfl
      | ok o => cases o <;> rfl
  · refine tail _ ?_
    cases f.official_name_from_alias n (some "geodetic_datum") none .Equivalent with
    | error e => rfl
    | ok o => cases o <;> rfl

end ProjModel.R1More
