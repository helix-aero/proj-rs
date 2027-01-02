import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s00

/-! # `iso19111::factory`: the tables that a search by name goes through -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Tables

open ProjModel Gen.iso19111 Gen.iso19111.factory

/-- The tables where the objects of a kind are, with the rows of the table when they are not all of this kind. A name that starts with `D_` is one of a
geodetic datum of ESRI. -/
def R1In (esri : Bool) : ObjectType → List String
  | .PrimeMeridian => ["prime_meridian"]
  | .Ellipsoid => ["ellipsoid"]
  | .Datum => if esri then ["geodetic_datum"] else ["geodetic_datum", "vertical_datum", "engineering_datum"]
  | .GeodeticReferenceFrame => ["geodetic_datum"]
  | .DynamicGeodeticReferenceFrame => ["geodetic_datum:frame"]
  | .VerticalReferenceFrame => ["vertical_datum"]
  | .DynamicVerticalReferenceFrame => ["vertical_datum:frame"]
  | .EngineeringDatum => ["engineering_datum"]
  | .DatumEnsemble => ["geodetic_datum:ensemble", "vertical_datum:ensemble"]
  | .Crs => ["geodetic_crs", "projected_crs", "vertical_crs", "compound_crs", "engineering_crs", "derived_projected_crs"]
  | .GeodeticCrs => ["geodetic_crs"]
  | .GeocentricCrs => ["geodetic_crs:geocentric"]
  | .GeographicCrs => ["geodetic_crs:geographic 2D", "geodetic_crs:geographic 3D"]
  | .Geographic2dCrs => ["geodetic_crs:geographic 2D"]
  | .Geographic3dCrs => ["geodetic_crs:geographic 3D"]
  | .ProjectedCrs => ["projected_crs"]
  | .DerivedProjectedCrs => ["derived_projected_crs"]
  | .VerticalCrs => ["vertical_crs"]
  | .CompoundCrs => ["compound_crs"]
  | .EngineeringCrs => ["engineering_crs"]
  | .CoordinateOperation => ["conversion", "helmert_transformation", "grid_transformation", "other_transformation", "concatenated_operation"]
  | .Conversion => ["conversion"]
  | .Transformation => ["helmert_transformation", "grid_transformation", "other_transformation"]
  | .ConcatenatedOperation => ["concatenated_operation"]

private def R1Has (esri : Bool) (types : Array ObjectType) (done : List ObjectType) (keys : Array String) : Prop :=
  keys.toList.Nodup ∧ ∀ k, k ∈ keys ↔ ∃ t ∈ done, t ∈ types ∧ k ∈ R1In esri t

private theorem r1loop (found keys : Array String) (h : keys.toList.Nodup) :
    let s : Array String := Id.run (forIn found keys fun key s =>
      if ¬ (s.contains key) = true then (pure (ForInStep.yield (s.push key)) : Id (ForInStep (Array String))) else pure (ForInStep.yield s))
    s.toList.Nodup ∧ ∀ k, k ∈ s ↔ k ∈ keys ∨ k ∈ found := by
  refine LotC.array_inv found keys _ (fun n s => s.toList.Nodup ∧ ∀ k, k ∈ s ↔ k ∈ keys ∨ k ∈ found.toList.take n)
    (fun s => s.toList.Nodup ∧ ∀ k, k ∈ s ↔ k ∈ keys ∨ k ∈ found) ⟨h, by simp⟩ ?_ ?_
  · rintro s ⟨a, b⟩
    refine ⟨a, fun k => ?_⟩
    rw [b, List.take_of_length_le (by simp)]; simp
  · rintro i hi s ⟨a, b⟩
    refine Or.inr ?_
    have tk : ∀ k, k ∈ found.toList.take (i + 1) ↔ k ∈ found.toList.take i ∨ k = found[i] := by
      intro k
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    by_cases c : found[i] ∈ s
    · refine ⟨s, by simp [c], a, fun k => ?_⟩
      rw [tk, b]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h | rfl)
        · exact Or.inl h
        · exact Or.inr h
        · exact (b _).mp c
    · refine ⟨s.push found[i], by simp [c], ?_, fun k => ?_⟩
      · rw [Array.toList_push]
        refine List.nodup_append.mpr ⟨a, by simp, ?_⟩
        intro x hx y hy e
        rw [List.mem_singleton.mp hy] at e
        rw [e] at hx
        exact c (Array.mem_toList_iff.mp hx)
      · rw [tk, Array.mem_push, b, or_assoc]

private theorem r1grow {esri : Bool} {types : Array ObjectType} {done : List ObjectType} {kind : ObjectType} {found keys : Array String}
    (h : R1Has esri types done keys) (hf : found.toList = R1In esri kind) :
    (types.contains kind = true → R1Has esri types (kind :: done) (Id.run (forIn found keys fun key s =>
      if ¬ (s.contains key) = true then (pure (ForInStep.yield (s.push key)) : Id (ForInStep (Array String))) else pure (ForInStep.yield s))))
      ∧ (¬ types.contains kind = true → R1Has esri types (kind :: done) keys) := by
  obtain ⟨a, b⟩ := h
  constructor
  · intro c
    have l := r1loop found keys a
    refine ⟨l.1, fun k => ?_⟩
    have mem : k ∈ found ↔ k ∈ R1In esri kind := by rw [← hf]; simp
    refine (l.2 k).trans ?_
    rw [b, mem]
    simp only [List.mem_cons, exists_eq_or_imp]
    have k' : kind ∈ types := by simpa using c
    exact ⟨fun h => h.elim Or.inr fun h => Or.inl ⟨k', h⟩, fun h => h.elim (fun h => Or.inr h.2) Or.inl⟩
  · intro c
    refine ⟨a, fun k => ?_⟩
    rw [b]
    have k' : kind ∉ types := by simpa using c
    simp only [List.mem_cons, exists_eq_or_imp]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd h.1 k') id⟩

private theorem r1step {esri : Bool} {types : Array ObjectType} {all done : List ObjectType} {kind : ObjectType} {found keys : Array String}
    {jp : Unit → Array String → Id (Array String)} (h : R1Has esri types done keys) (hf : found.toList = R1In esri kind)
    (next : ∀ keys', R1Has esri types (kind :: done) keys' → R1Has esri types all (Id.run (jp () keys'))) :
    R1Has esri types all (Id.run (
      if True then
        have kind' := kind
        have found' := found
        if True then
          if types.contains kind' = true then do
            let s ← forIn found' keys fun key s =>
              have ks := s
              if ¬ (ks.contains key) = true then
                have ks := ks.push key
                (pure (ForInStep.yield ks) : Id (ForInStep (Array String)))
              else pure (ForInStep.yield ks)
            have ks : Array String := s
            jp () ks
          else jp () keys
        else jp () keys
      else jp () keys)) := by
  have g := r1grow h hf
  dsimp only
  rw [ite_eq_left trivial, ite_eq_left trivial]
  by_cases c : types.contains kind = true
  · rw [ite_eq_left c]; exact next _ (g.1 c)
  · rw [ite_eq_right c]; exact next _ (g.2 c)

/-- A search by name for given kinds goes through every table where objects of these kinds are, through no other, and once only through each: a name that
starts with `D_` is looked for among the geodetic datums only when any datum is asked for. -/
theorem r1_name_keys {α : Type} [Num α] (types : Array ObjectType) (name : String) (some' : types ≠ #[]) :
    (name_keys (α := α) types name).toList.Nodup
      ∧ ∀ k, k ∈ name_keys (α := α) types name ↔ ∃ t ∈ types, k ∈ R1In (Rs.startsWith name (Rs.pStr "D_")) t := by
  suffices h : R1Has (Rs.startsWith name (Rs.pStr "D_")) types [.ConcatenatedOperation, .Transformation, .Conversion, .CoordinateOperation, .EngineeringCrs, .CompoundCrs, .VerticalCrs, .DerivedProjectedCrs, .ProjectedCrs, .Geographic3dCrs, .Geographic2dCrs, .GeographicCrs, .GeocentricCrs, .GeodeticCrs, .Crs, .DatumEnsemble, .EngineeringDatum, .DynamicVerticalReferenceFrame, .VerticalReferenceFrame, .DynamicGeodeticReferenceFrame, .GeodeticReferenceFrame, .Datum, .Ellipsoid, .PrimeMeridian]
      (name_keys (α := α) types name) from
    ⟨h.1, fun k => (h.2 k).trans ⟨fun ⟨t, _, a, b⟩ => ⟨t, a, b⟩, fun ⟨t, a, b⟩ => ⟨t, by cases t <;> decide, a, b⟩⟩⟩
  have no : ¬ types.isEmpty = true := by simpa using some'
  unfold name_keys
  generalize Rs.startsWith name (Rs.pStr "D_") = esri
  extract_lets +onlyGivenNames -underBinder hide
  rw [ite_eq_right no]
  extract_lets +onlyGivenNames -underBinder v
  have h : R1Has esri types [] v := ⟨List.nodup_nil, by simp [v]⟩
  clear_value v
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .PrimeMeridian) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Ellipsoid) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Datum) (jp := jp) h (by cases esri <;> rfl) fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .GeodeticReferenceFrame) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .DynamicGeodeticReferenceFrame) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .VerticalReferenceFrame) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .DynamicVerticalReferenceFrame) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .EngineeringDatum) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .DatumEnsemble) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Crs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .GeodeticCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .GeocentricCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .GeographicCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Geographic2dCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Geographic3dCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .ProjectedCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .DerivedProjectedCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .VerticalCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .CompoundCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .EngineeringCrs) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .CoordinateOperation) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Conversion) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .Transformation) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  extract_lets +onlyGivenNames -underBinder jp
  refine r1step (kind := .ConcatenatedOperation) (jp := jp) h rfl fun keys h => ?_
  dsimp -zeta only [jp]
  clear jp
  exact h

end ProjModel.R1Tables
