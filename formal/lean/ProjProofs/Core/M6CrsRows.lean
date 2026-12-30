import ProjProofs.LemmasC
import ProjModel.Gen.crs.s01

/-! # `crs`: what is read from the rows of the database

The answers of the database itself are not in the model: a statement here holds for every answer. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsRows

open Gen.crs LotC

variable {α : Type} [Num α]

theorem ok_bind' {ε β γ : Type} (a : β) (k : β → Except ε γ) : ((Except.ok a : Except ε β) >>= k) = k a := rfl
theorem pure_ok {ε β : Type} (a : β) : (pure a : Except ε β) = .ok a := rfl
theorem throw_error {ε β : Type} (e : ε) : (throw e : Except ε β) = .error e := rfl

/-- A cell with nothing in it, or with bytes that are no text, has no value, whatever is asked for; asked for as
compulsory it is an error. -/
theorem m6_column_null (row : Gen.outside.Row α) (i : Int) (b : Array Int)
    (h : Gen.outside.Row.get_ref (α := α) row i = .ok .Null ∨ Gen.outside.Row.get_ref (α := α) row i = .ok (.Blob b)) :
    column_text_opt row i = .ok none ∧ column_f64_opt row i = .ok none ∧ column_i64_opt row i = .ok none ∧
      (∃ e, column_text row i = .error e) ∧ (∃ e, column_f64 row i = .error e) ∧ (∃ e, column_i64 row i = .error e) := by
  have h1 : column_text_opt row i = .ok none := by unfold column_text_opt; rcases h with h | h <;> rw [h] <;> rfl
  have h2 : column_f64_opt row i = .ok none := by unfold column_f64_opt; rcases h with h | h <;> rw [h] <;> rfl
  have h3 : column_i64_opt row i = .ok none := by unfold column_i64_opt; rcases h with h | h <;> rw [h] <;> rfl
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · unfold column_text; rw [h1]; exact ⟨_, rfl⟩
  · unfold column_f64; rw [h2]; exact ⟨_, rfl⟩
  · unfold column_i64; rw [h3]; exact ⟨_, rfl⟩

/-- A whole number is read as it is, as a whole number and as a text; a real one is read as it is, as a real. -/
theorem m6_column_exact (row : Gen.outside.Row α) (i n : Int) (x : α) :
    (Gen.outside.Row.get_ref (α := α) row i = .ok (.Integer n) → column_i64 row i = .ok n ∧ column_text row i = .ok (toString n)) ∧
    (Gen.outside.Row.get_ref (α := α) row i = .ok (.Real x) → column_f64 row i = .ok x) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · unfold column_i64 column_i64_opt; rw [h]; rfl
    · unfold column_text column_text_opt; rw [h]; rfl
  · intro h; unfold column_f64 column_f64_opt; rw [h]; rfl

/-- A real number is only read as a whole one when it has no fraction. -/
theorem m6_column_i64_real (row : Gen.outside.Row α) (i : Int) (x : α) (h : Gen.outside.Row.get_ref (α := α) row i = .ok (.Real x)) :
    (∃ n, column_i64 row i = .ok n) ↔ Num.eq (x - Num.trunc x) (0.0 : α) := by
  unfold column_i64 column_i64_opt
  rw [h]
  simp only [ok_bind']
  by_cases c : Num.eq (x - Num.trunc x) (0.0 : α)
  · rw [ite_eq_right (not_not.2 c)]
    exact ⟨fun _ => c, fun _ => ⟨_, rfl⟩⟩
  · rw [ite_eq_left c]
    exact ⟨fun ⟨n, h⟩ => (nomatch h), fun h => absurd h c⟩

/-- A code is accepted exactly when it fits in 32 bits, and is kept as it is. -/
theorem m6_u32_code (c : Int) : (0 ≤ c ∧ c < 2 ^ 32 → u32_code (α := α) c = .ok c) ∧
    (¬ (0 ≤ c ∧ c < 2 ^ 32) → ∃ e, u32_code (α := α) c = .error e) := by
  unfold u32_code
  constructor
  · intro h; rw [ite_eq_left (by omega)]; rfl
  · intro h; rw [ite_eq_right (by omega)]; exact ⟨_, rfl⟩

/-- A definition that tells its unit, when it is not the metre, is left as it is. -/
theorem m6_with_linear_unit (c : Gen.outside.Connection α) (code : Int) (d : String)
    (h : Rs.contains (Rs.replace d (Rs.pStr " +units=m") "") (Rs.pStr "units=") = true ∨
      Rs.contains (Rs.replace d (Rs.pStr " +units=m") "") (Rs.pStr "to_meter=") = true) : with_linear_unit c code d = .ok d := by
  unfold with_linear_unit
  dsimp only
  rw [ite_eq_left h]; rfl

end ProjModel.M6CrsRows
