import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: lookups, units, bodies and the order of identifiers -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- A lookup by code answers the first row found, and an error that names the authority and the code when there is none. -/
theorem one_spec (f : AuthorityFactory α) (sql code : String) (rows : Array (Array (Cell α)))
    (h : f.db.query sql #[f.authority, code] = .ok rows) :
    f.one sql code = match Rs.getO rows 0 with
      | some row => .ok row
      | none => .error (model.FactoryError.missing (α := α) "object" f.authority code) := by
  unfold AuthorityFactory.one
  rw [h]
  simp only [LotC.except_bind_ok]
  cases Rs.getO rows 0 <;> rfl

/-- An error of the database is passed on as it is. -/
theorem one_error (f : AuthorityFactory α) (sql code : String) (e : model.FactoryError)
    (h : f.db.query sql #[f.authority, code] = .error e) : f.one sql code = .error e := by
  unfold AuthorityFactory.one; rw [h]; rfl

/-- A unit without a name is the degree or the metre; the names of these two are read in any case, whatever the factor. -/
theorem default_units (f : α) :
    angular_unit none f = model.UnitOfMeasure.degree ∧ linear_unit none f = model.UnitOfMeasure.metre
      ∧ (∀ n, Rs.eqIgnoreCase n "degree" = true → angular_unit (some n) f = model.UnitOfMeasure.degree)
      ∧ (∀ n, Rs.eqIgnoreCase n "metre" = true ∨ Rs.eqIgnoreCase n "meter" = true
          → linear_unit (some n) f = model.UnitOfMeasure.metre) := by
  refine ⟨rfl, rfl, fun n h => ?_, fun n h => ?_⟩
  · simp [angular_unit, h]
  · simp only [linear_unit, h, ite_true]

/-- Any other name of a linear unit is kept with its factor. -/
theorem linear_unit_other (n : String) (f : α) (h1 : ¬ Rs.eqIgnoreCase n "metre" = true) (h2 : ¬ Rs.eqIgnoreCase n "meter" = true) :
    linear_unit (some n) f = model.UnitOfMeasure.new n f .Linear := by
  simp [linear_unit, h1, h2]

theorem cmpS_self (s : String) : Rs.cmpS s s = .eq := by
  simp [Rs.cmpS]

/-- A list of identifiers is at the same place as itself. -/
theorem order_of_identifiers_self (a : Array model.Identifier) : order_of_identifiers (α := α) a a = .eq := by
  have z : ∀ p ∈ (a.zip a).toList, p.1 = p.2 := by
    intro p hp
    rw [Array.toList_zip] at hp
    have : ∀ (l : List model.Identifier), ∀ p ∈ l.zip l, p.1 = p.2 := by
      intro l
      induction l with
      | nil => intro p hp; cases hp
      | cons x l ih =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact ih p hp
    exact this _ p hp
  unfold order_of_identifiers
  rw [← Array.forIn_toList]
  generalize (a.zip a).toList = l at z
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e := z p (by simp)
    obtain ⟨x, y⟩ := p
    dsimp only at e
    subst e
    simp only [List.forIn_cons, cmpS_self, ne_eq, not_true_eq_false, ite_false]
    exact ih fun q hq => z q (by simp [hq])

/-- Two CRSs on the same body are never refused, and neither is a CRS without an ellipsoid. -/
theorem same_body_accepted (s t : model.Crs α) :
    (base_ellipsoid s = none ∨ base_ellipsoid t = none → check_same_celestial_body s t = .ok ())
      ∧ ∀ a b, base_ellipsoid s = some a → base_ellipsoid t = some b → a.celestial_body = b.celestial_body
        → a.celestial_body ≠ "Non-Earth body" → check_same_celestial_body s t = .ok () := by
  constructor
  · intro h
    unfold check_same_celestial_body
    dsimp only
    rcases h with h | h
    · rw [h]; rfl
    · rw [h]; cases base_ellipsoid s <;> rfl
  · intro a b ha hb e n
    unfold check_same_celestial_body
    dsimp only
    rw [ha, hb]
    dsimp only
    rw [ite_eq_left ⟨e, n⟩]
    rfl

/-- Only operations that say what replaced them: true of the empty list, and of a list when it is true of its parts. -/
theorem use_only_replaced_append (a b : Array (model.CoordinateOperation α)) :
    use_only_replaced_operations (a ++ b) = (use_only_replaced_operations a && use_only_replaced_operations b) := by
  simp [use_only_replaced_operations, Array.all_append]

/-- A code of another authority than EPSG is not read as an EPSG code. -/
theorem epsg_code_of_identifiers_none (ids : Array model.Identifier) (h : ∀ i ∈ ids, i.code_space' (α := α) ≠ "EPSG") :
    epsg_code_of_identifiers (α := α) ids = 0 := by
  unfold epsg_code_of_identifiers
  have : ids.find? (fun i => decide (i.code_space' (α := α) = "EPSG")) = none := by
    rw [Array.find?_eq_none]; intro i hi; simpa using h i hi
  rw [this]; rfl

/-- A CRS of IGNF is told by its first identifier. -/
theorem is_ignf_iff (c : model.Crs α) :
    is_ignf c = true ↔ ∃ i, Rs.getO c.identifiers 0 = some i ∧ i.code_space' (α := α) = "IGNF" := by
  unfold is_ignf
  cases Rs.getO c.identifiers 0 <;> simp

end any

end ProjModel.Gen.iso19111.factory.M2
