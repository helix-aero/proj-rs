import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert

/-! # `iso19111::insert`: the codes given to the objects, and the tables they go to -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.insert.M2

open Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

theorem clamp_bounds (v : ℤ) : -(2 ^ 31) ≤ Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) v)
    ∧ Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) v) ≤ 2 ^ 31 - 1 := by
  unfold Rs.imax Rs.imin
  constructor <;> omega

/-- `atoi` answers a 32-bit number for any text: too many digits saturate, they never wrap. -/
theorem atoi_bounds (text : String) : -(2 ^ 31) ≤ atoi (α := α) text ∧ atoi (α := α) text ≤ 2 ^ 31 := by
  have fold : ∀ (l : List ℤ) (v : ℤ), -(2 ^ 31) ≤ v → v ≤ 2 ^ 31 - 1 →
      -(2 ^ 31) ≤ l.foldl (fun (value digit : ℤ) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1)
          ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * 10))) + (digit - 48)))) v
      ∧ l.foldl (fun (value digit : ℤ) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1)
          ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * 10))) + (digit - 48)))) v ≤ 2 ^ 31 - 1 := by
    intro l
    induction l with
    | nil => intro v a b; exact ⟨a, b⟩
    | cons d l ih => intro v _ _; exact ih _ (clamp_bounds _).1 (clamp_bounds _).2
  unfold atoi
  dsimp only
  rw [← Array.foldl_toList]
  generalize (Rs.takeWhileA _ _).toList = l
  have := fold l 0 (by norm_num) (by norm_num)
  split_ifs
  · constructor
    · exact Int.neg_le_neg (this.2.trans (by norm_num))
    · exact Int.neg_le_of_neg_le this.1
  · exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- A free code is the prototype, or the prototype with a number from 2 to 9, and the database answered that no row of the
table has it for this authority. -/
theorem find_free_code_ok (db : factory.DatabaseContext α) (table auth prototype code : String)
    (h : find_free_code db table auth prototype = .ok code) :
    (code = prototype ∨ ∃ n : ℤ, 2 ≤ n ∧ n ≤ 9 ∧ code = prototype ++ "_" ++ toString n)
      ∧ factory.DatabaseContext.text_rows db ("SELECT 1 FROM " ++ table ++ " WHERE auth_name = ? AND code = ?") #[auth, code]
        = .ok #[] := by
  unfold find_free_code at h
  obtain ⟨r, hr, h⟩ := LotC.bind_eq_ok h
  have key : ∀ c, r.1 = some c → (c = prototype ∨ ∃ n : ℤ, 2 ≤ n ∧ n ≤ 9 ∧ c = prototype ++ "_" ++ toString n)
      ∧ factory.DatabaseContext.text_rows db ("SELECT 1 FROM " ++ table ++ " WHERE auth_name = ? AND code = ?") #[auth, c]
        = .ok #[] := by
    refine LotC.range_inv_e 1 10 (by norm_num) _ r _ (fun _ s => s.1 = none)
      (fun r => ∀ c, r.1 = some c → (c = prototype ∨ ∃ n : ℤ, 2 ≤ n ∧ n ≤ 9 ∧ c = prototype ++ "_" ++ toString n)
        ∧ factory.DatabaseContext.text_rows db ("SELECT 1 FROM " ++ table ++ " WHERE auth_name = ? AND code = ?") #[auth, c]
          = .ok #[]) rfl ?_ ?_ hr
    · intro s hs c hc; rw [hs] at hc; cases hc
    · intro i s t h1 h2 _ ht
      dsimp only at ht
      obtain ⟨rows, hrows, ht⟩ := LotC.bind_eq_ok ht
      by_cases e : rows.isEmpty = true
      · simp only [e, Bool.not_true, Bool.false_eq_true, not_false_eq_true, ite_true] at ht
        cases ht
        intro c hc
        cases hc
        have : rows = #[] := by simpa using e
        subst this
        refine ⟨?_, hrows⟩
        by_cases i1 : i = 1
        · left; simp [i1]
        · right; exact ⟨i, by omega, by omega, by simp [i1]⟩
      · simp only [e] at ht
        cases ht; rfl
  dsimp only at h
  cases hc : r.1 with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; cases h; exact key _ hc

/-- An object gets a table only when it can be written: a prime meridian, an ellipsoid, a geodetic or vertical datum, an
ensemble, a CRS or a conversion. -/
theorem suggested_table_refuses (object : factory.AuthorityObject α) :
    (∀ d, object = .Datum (.Engineering d) → suggested_table object = .error (unsupported (α := α) "a code suggestion for this object"))
      ∧ (∀ t, object = .Operation (.Transformation t) → suggested_table object
          = .error (unsupported (α := α) "a code suggestion for this object"))
      ∧ (∀ c, object = .Operation (.Concatenated c) → suggested_table object
          = .error (unsupported (α := α) "a code suggestion for this object")) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ rfl <;> rfl

/-- A datum and the ensemble whose first member is that datum go to the same table. -/
theorem suggested_table_ensemble (e : model.DatumEnsemble α) (d : model.GeodeticReferenceFrame α)
    (h : Rs.getO e.members' 0 = some (.Geodetic d)) :
    suggested_table (.DatumEnsemble e) = suggested_table (.Datum (.Geodetic d)) := by
  simp only [suggested_table, h]

/-- A parent code gives the derived code at once, without asking the database. -/
theorem part_code_from_parent (w : Writer α) (o : factory.AuthorityObject α) (auth : String) (derived : Unit → String)
    (h : w.components = .FromParentCode) : w.part_code o auth derived = .ok (derived ()) := by
  unfold Writer.part_code; rw [h]

/-- The authorities looked at are the ones allowed, and then the parent: it is always among them. -/
theorem authorities_spec (w : Writer α) (parent a : String) :
    a ∈ w.authorities parent ↔ a ∈ w.allowed ∨ a = parent := by
  show a ∈ w.allowed.push parent ↔ _
  simp

/-- The types of unit that the database knows have distinct names; a unit without a kind has none. -/
theorem unit_database_type_injective (a b : model.UnitKind) (t : String)
    (ha : unit_database_type (α := α) a = some t) (hb : unit_database_type (α := α) b = some t) : a = b := by
  have h := ha.trans hb.symm
  cases a <;> cases b <;> first | rfl | (cases ha; done) | (cases hb; done) | (simp [unit_database_type] at h; done)

theorem unit_database_type_none (a : model.UnitKind) :
    unit_database_type (α := α) a = none ↔ a = .None ∨ a = .Unknown := by
  cases a <;> simp [unit_database_type]

/-- Objects of two different kinds are never equivalent. -/
theorem equivalent_kinds (e : model.Ellipsoid α) (m : model.PrimeMeridian α) :
    equivalent (.Ellipsoid e) (.PrimeMeridian m) = false ∧ equivalent (.PrimeMeridian m) (.Ellipsoid e) = false :=
  ⟨rfl, rfl⟩

end ProjModel.Gen.iso19111.insert.M2
