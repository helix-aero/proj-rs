import ProjProofs.LemmasB
import ProjModel.Gen.projections.models.json

/-! # `models/json`: the cursor of the parser -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.json

/-- Skipping white space never goes back and never changes the text. -/
theorem Parser.skip_spec (self : Parser) :
    (Parser.skip (α := ℝ) self).bytes = self.bytes ∧ self.index ≤ (Parser.skip (α := ℝ) self).index := by
  unfold Parser.skip
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn_eq_forIn_range']
  refine LemmasB.forIn_rule_id _ (fun _ (b : Parser) => b.bytes = self.bytes ∧ self.index ≤ b.index)
    (fun b : Parser => b.bytes = self.bytes ∧ self.index ≤ b.index) ?_ ?_ (fun _ h => h) _ _ ⟨rfl, le_rfl⟩
  · intro n a b b' hb h
    split_ifs at h <;> injection h
    rename_i e
    subst e
    exact ⟨hb.1, by have := hb.2; simp only; omega⟩
  · intro n a b b' hb h
    split_ifs at h <;> injection h
    rename_i e
    subst e
    exact hb

/-- `eat` succeeds exactly when the byte after white space is the expected one. -/
theorem Parser.eat_iff (self : Parser) (expected : ℤ) :
    (Parser.eat (α := ℝ) self expected).1 = some () ↔
      Rs.getO self.bytes (Parser.skip (α := ℝ) self).index = some expected := by
  have a := (Parser.skip_spec self).1
  simp only [Parser.eat, Parser.peek, Id.run, bind, pure]
  rw [a]
  cases h : Rs.getO self.bytes (Parser.skip (α := ℝ) self).index with
  | none => simp
  | some v =>
    simp only
    split_ifs with e
    · simp [e]
    · simp [e]

/-- `eat` keeps the text, never goes back, and passes at least one byte when it succeeds. -/
theorem Parser.eat_advances (self : Parser) (expected : ℤ) :
    let r := Parser.eat (α := ℝ) self expected
    r.2.bytes = self.bytes ∧ self.index ≤ r.2.index ∧ (r.1 = some () → self.index < r.2.index) := by
  intro r
  have a := Parser.skip_spec self
  have key : r.2.bytes = (Parser.skip (α := ℝ) self).bytes ∧ (Parser.skip (α := ℝ) self).index ≤ r.2.index ∧
      (r.1 = some () → (Parser.skip (α := ℝ) self).index < r.2.index) := by
    simp only [r, Parser.eat, Parser.peek, Id.run, bind, pure]
    cases h : Rs.getO (Parser.skip (α := ℝ) self).bytes (Parser.skip (α := ℝ) self).index with
    | none => exact ⟨rfl, le_rfl, fun e => by simp at e⟩
    | some v =>
      simp only
      split_ifs
      · exact ⟨rfl, by simp only; omega, fun _ => by simp only; omega⟩
      · exact ⟨rfl, le_rfl, fun e => by simp at e⟩
  obtain ⟨k1, k2, k3⟩ := key
  exact ⟨k1.trans a.1, le_trans a.2 k2, fun e => lt_of_le_of_lt a.2 (k3 e)⟩

/-- `literal` gives the value it was passed, only when the text after white space starts with the literal, and passes
exactly the literal. -/
theorem Parser.literal_spec (self : Parser) (text : Array ℤ) (value v : Value ℝ)
    (h : (Parser.literal self text value).1 = some v) :
    let p := Parser.skip (α := ℝ) self
    v = value ∧ text.toList <+: (Rs.slice self.bytes p.index (self.bytes.size : ℤ)).toList ∧
      (Parser.literal self text value).2.index = p.index + (text.size : ℤ) := by
  intro p
  have a := Parser.skip_spec self
  unfold Parser.literal at h ⊢
  simp only [Id.run, bind, pure] at h ⊢
  rw [show Parser.skip (α := ℝ) self = p from rfl] at h ⊢
  rw [show p.bytes = self.bytes from a.1] at h ⊢
  by_cases c : p.index ≤ Int.ofNat self.bytes.size ∧ Int.ofNat self.bytes.size ≤ Int.ofNat self.bytes.size
  · rw [ite_eq_left c] at h ⊢
    simp only at h ⊢
    split_ifs at h ⊢ with pre
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, List.isPrefixOf_iff_prefix.mp pre, rfl⟩
  · rw [ite_eq_right c] at h
    simp at h

end ProjModel.Gen.projections.models.json
