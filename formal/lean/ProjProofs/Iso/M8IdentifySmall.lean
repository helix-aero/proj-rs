import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s19
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.identify.s03
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.identify.s06
import ProjModel.Gen.iso19111.identify.s09
import ProjModel.Gen.iso19111.identify.s16
import ProjModel.Gen.iso19111.identify.s17

/-! # Identification: when names, frames and codes match -/

namespace ProjModel.M8IdentifySmall

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

open Gen.iso19111.identify

/-- Two equal names, or an `unknown` on one side, are the same datum, whatever the database says. -/
theorem m8_names_alias (l r : GeodeticReferenceFrame α) (a b : String) (db : factory.DatabaseContext α)
    (h : a = b ∨ a = "unknown" ∨ b = "unknown") : names_alias l a r b db = true := by
  unfold names_alias
  rw [ite_eq_left (by tauto)]; rfl

/-- Two datums with the same name match, whatever the database says. -/
theorem m8_datum_names_match (l r : GeodeticReferenceFrame α) (db : factory.DatabaseContext α) (h : l.name = r.name) :
    datum_names_match l r db = true := by
  unfold datum_names_match
  simp only []
  rw [ite_eq_right (by rw [h]; tauto), ite_eq_right (by rw [h]; tauto)]
  exact m8_names_alias l r _ _ db (Or.inl h)

/-- Without a datum on one side nothing matches. -/
theorem m8_no_frame_db (c d : GeodeticCRS α) (o : equiv.IdentifyAxisOrder) (db : factory.DatabaseContext α)
    (f : Option (GeodeticReferenceFrame α)) (h : owning_frame d = none) :
    db_equivalent c d o db = false ∧ db_equivalent d c o db = false ∧ frame_matches f d db = false
      ∧ ellipsoid_name_is_crs_name d = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold db_equivalent; simp only [h]
    cases owning_frame c <;> rfl
  · unfold db_equivalent; simp only [h]
    generalize owning_frame c = y
    cases y <;> rfl
  · unfold frame_matches; simp only [h]
  · unfold ellipsoid_name_is_crs_name; rw [h]; rfl

/-- `compatible_authority`: at least one identifier, and the authority asked for among them, or no authority asked for. -/
theorem m8_compatible_authority (l : Array Identifier) (f : factory.AuthorityFactory α) :
    compatible_authority l f = true ↔ l ≠ #[] ∧ (f.authority' = "" ∨ ∃ i ∈ l, i.code_space = f.authority') := by
  unfold compatible_authority
  by_cases h : l.isEmpty = true
  · rw [ite_eq_left h]
    refine ⟨fun k => (by cases k), fun k => absurd (by simpa using h) k.1⟩
  · rw [ite_eq_right h]
    have h' : l ≠ #[] := by simpa using h
    change (f.authority'.isEmpty || l.any fun i => decide (i.code_space = f.authority')) = true ↔ _
    rw [Bool.or_eq_true, Array.any_eq_true']
    simp [h']

/-- Without an identifier, a datum has no alias found by code. -/
theorem m8_alias_from_identifier (f : GeodeticReferenceFrame α) (a b : String) (db : factory.DatabaseContext α)
    (h : f.identified.identifiers = #[]) : alias_from_identifier f a b db = false := by
  have e : Rs.getO (GeodeticReferenceFrame.identifiers f) 0 = none := by
    change Rs.getO f.identified.identifiers 0 = none
    rw [h]; rfl
  unfold alias_from_identifier
  rw [e]; rfl

theorem code_loop (c : GeodeticCRS α) (f : factory.AuthorityFactory α) (db : factory.DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (l : List Identifier) (i : Array Identifier) (hi : i = l.toArray)
    (k : GeodeticCRS α) (hk : k.identifiers = i) (hq : ∀ x, db_equivalent k x o db = db_equivalent c x o db)
    (x : Crs α) (n : ℤ) (h : identify_by_code k f db o = some (x, n)) : n = 100 ∨ n = 25 := by
  subst hi
  unfold identify_by_code at h
  rw [hk] at h
  simp only [List.forIn_toArray, hq] at h
  clear hk
  induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.forIn_cons] at h
    split at h
    · exact ih h
    · split at h
      · cases h
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact ih h

/-- An answer found by its code has confidence 100 or 25, nothing else. -/
theorem m8_identify_by_code (c : GeodeticCRS α) (f : factory.AuthorityFactory α) (db : factory.DatabaseContext α)
    (o : equiv.IdentifyAxisOrder) (x : Crs α) (n : ℤ) (h : identify_by_code c f db o = some (x, n)) : n = 100 ∨ n = 25 :=
  code_loop c f db o c.identifiers.toList _ (by simp) c rfl (fun _ => rfl) x n h

/-- The built-in answers are EPSG 4326, 4267 and 4269, with the exact name, and confidence 100. -/
theorem m8_hardcoded_match (c : GeodeticCRS α) (o : equiv.IdentifyAxisOrder) (db : factory.DatabaseContext α) (x : Crs α) (n : ℤ)
    (h : hardcoded_match c o db = some (x, n)) :
    n = 100 ∧ ∃ g : GeographicCRS α, (g = .epsg_4326 ∨ g = .epsg_4267 ∨ g = .epsg_4269) ∧ x = .Geographic g ∧ c.name = g.name := by
  unfold hardcoded_match at h
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil] at h
  split at h
  · rename_i k; cases h
    exact ⟨rfl, _, Or.inl rfl, rfl, of_decide_eq_true k.2⟩
  · split at h
    · rename_i k; cases h
      exact ⟨rfl, _, Or.inr (Or.inl rfl), rfl, of_decide_eq_true k.2⟩
    · split at h
      · rename_i k; cases h
        exact ⟨rfl, _, Or.inr (Or.inr rfl), rfl, of_decide_eq_true k.2⟩
      · cases h

/-- A bound CRS made for the identification has the name of its source, and its hub and its transformation as given; a
conversion gives no PROJ string to look for. -/
theorem m8_to_bound (s h : Crs α) (t : CoordinateOperation α) (c : Conversion α) :
    to_bound s h t = .Bound ⟨.named s.name, s, h, t⟩ ∧ to_bound_with s h t = to_bound s h t
      ∧ identify_proj_string (.Conversion c) = none := ⟨rfl, rfl, rfl⟩

/-- `frames_match` asks for everything at once: names, epochs, motion models, ellipsoids and prime meridians. -/
theorem m8_frames_match (l r : GeodeticReferenceFrame α) (db : factory.DatabaseContext α) :
    frames_match l r db = true ↔ datum_names_match l r db = true
      ∧ equiv.same_epoch (α := α) l.frame_reference_epoch r.frame_reference_epoch = true
      ∧ equiv.models_equivalent (α := α) (equiv.geodetic_motion l) (equiv.geodetic_motion r) = true
      ∧ equiv.ellipsoid_parameters_match l.ellipsoid r.ellipsoid = true
      ∧ equiv.meridian_equivalent l.prime_meridian r.prime_meridian = true := by
  unfold frames_match
  simp only [Bool.and_eq_true, and_assoc]
  rfl

/-- `identify_utm_zone` builds the EPSG code of the zone only for a factory without authority or of EPSG, and only when exactly one
base CRS was identified. -/
theorem m8_identify_utm_zone (p : ProjectedCRS α) (b : Array (Crs α × ℤ)) (f : factory.AuthorityFactory α) :
    (f.authority' ≠ "" → f.authority' ≠ "EPSG" → identify_utm_zone p b (some f) = none)
      ∧ (b.size ≠ 1 → identify_utm_zone p b (some f) = none) := by
  constructor
  · intro h k
    unfold identify_utm_zone
    rw [ite_eq_left (by simp [h, k])]
    try rfl
  · intro h
    unfold identify_utm_zone
    split
    · rfl
    · cases p.conversion.utm_zone with
      | none => rfl
      | some z => simp only [h, false_and, not_false_eq_true, ite_true]; rfl

/-- Without a database, a compound CRS and a bound CRS are not identified; an engineering CRS never is. -/
theorem m8_identify_without_database (c : CompoundCRS α) (b : BoundCRS α) (e : EngineeringCRS α)
    (f : Option (factory.AuthorityFactory α)) :
    c.identify_with none = #[] ∧ b.identify_with none = #[] ∧ Crs.identify_with (.Engineering e) f = #[] := by
  unfold CompoundCRS.identify_with BoundCRS.identify_with Crs.identify_with
  generalize factory.AuthorityFactory.create_compound_crs_from_existing.deep (α := α) Rs.loopFuel = r
  exact ⟨rfl, rfl, rfl⟩

end ProjModel.M8IdentifySmall
