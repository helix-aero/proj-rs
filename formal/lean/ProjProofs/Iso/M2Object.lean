import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.factory.s18

/-! # `iso19111::factory` and `iso19111::insert`: an object from its code, and a code for an object -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

variable {α : Type} [Num α]

/-- A code that no object has is an error that names it; a code that several objects have is refused, never settled by the
order of the rows. -/
theorem create_object_refuses (f : AuthorityFactory α) (code : String) (rows : Array (Array (Cell α)))
    (h : f.db.query "SELECT table_name, type FROM object_view WHERE auth_name = ? AND code = ?" #[f.authority, code]
      = .ok rows) :
    (rows.size = 0 → f.create_object code = .error (model.FactoryError.missing (α := α) "object" f.authority code))
      ∧ (2 ≤ rows.size → f.create_object code
          = .error (model.FactoryError.wrap (α := α) "object" f.authority code "more than one object matches this code")) := by
  unfold AuthorityFactory.create_object
  rw [h]
  simp only [LotC.except_bind_ok]
  constructor
  · intro e
    rw [ite_eq_left (by simpa [Array.isEmpty] using e)]
    rfl
  · intro e
    rw [ite_eq_right (by simp [Array.isEmpty]; intro k; simp [k] at e),
      ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)]
    rfl

end ProjModel.Gen.iso19111.factory.M2

namespace ProjModel.Gen.iso19111.insert.M2

open Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

/-- A numeric code is one more than the largest of the table for the authority, and 1 when there is none. -/
theorem suggests_code_numeric (db : factory.DatabaseContext α) (o : factory.AuthorityObject α) (auth table : String)
    (rows : Array (Array String)) (hb : ∀ b, o ≠ .Crs (.Bound b)) (ht : suggested_table o = .ok table)
    (h : db.text_rows ("SELECT MAX(code) FROM " ++ table ++ " WHERE auth_name = ? AND code >= '1' AND code <= '999999999' AND upper(code) = lower(code)")
      #[auth] = .ok rows) :
    suggests_code_for db o auth .Numeric
      = .ok (toString ((((Rs.getO rows 0).bind fun row => Rs.getO row 0).map fun text => atoi (α := α) text).getD 0 + 1)) := by
  unfold suggests_code_for suggests_code_for.once
  split
  · rename_i b; exact absurd rfl (hb b)
  · simp only [ht, LotC.except_bind_ok, LotC.except_pure, h, ite_true]

/-- An object without a table gets no code, whatever the form of the code. -/
theorem suggests_code_refused (db : factory.DatabaseContext α) (o : factory.AuthorityObject α) (auth : String) (form : CodeForm)
    (e : model.FactoryError) (hb : ∀ b, o ≠ .Crs (.Bound b)) (ht : suggested_table o = .error e) :
    suggests_code_for db o auth form = .error e := by
  unfold suggests_code_for suggests_code_for.once
  split
  · rename_i b; exact absurd rfl (hb b)
  · simp only [ht]; rfl

end ProjModel.Gen.iso19111.insert.M2
