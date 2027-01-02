import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert
import ProjModel.Gen.iso19111.pipeline.s01

/-! # A number as `insert` and the pipelines write it -/

set_option linter.unusedSectionVars false

namespace ProjModel.U8Numbers

open ProjModel LotC Gen.iso19111

variable {α : Type} [Num α]

private theorem u8_locate : ∀ (s : List Char) (n m : ℕ),
    (Rs.locate (Rs.pStr "9999999999") s n).isSome = (Rs.locate (Rs.pStr "9999999999") s m).isSome := by
  intro s
  induction s with
  | nil =>
    intro n m
    rw [Rs.locate, Rs.locate]
    cases Rs.pStr "9999999999" [] <;> rfl
  | cons a l ih =>
    intro n m
    rw [Rs.locate, Rs.locate]
    cases Rs.pStr "9999999999" (a :: l) with
    | some k => rfl
    | none => exact ih _ _

private theorem u8_minus (s : String) : Rs.contains ("-" ++ s) (Rs.pStr "9999999999") = Rs.contains s (Rs.pStr "9999999999") := by
  unfold Rs.contains
  rw [show ("-" ++ s).toList = '-' :: s.toList from by simp]
  rw [Rs.locate]
  have : Rs.pStr "9999999999" ('-' :: s.toList) = none := by
    unfold Rs.pStr
    rw [show "9999999999".toList = ['9', '9', '9', '9', '9', '9', '9', '9', '9', '9'] from by decide]
    rfl
  rw [this]
  exact u8_locate _ _ _

private theorem u8_sign (v w : α) (a : Num.abs v = Num.abs w) (hw : Num.isSignNegative w = false) (p : ℤ) :
    wkt.format_g (α := α) v p = (if Num.isSignNegative v = true then "-" else "") ++ wkt.format_g (α := α) w p := by
  unfold wkt.format_g
  cases Num.isSignNegative v <;> simp [a, hw, Id.run, pure]

/-- Every number, with or without a sign. The statement that adds an object to a database and the step of a pipeline write it alike. It is written with
its sign and then as the number of the same size without a sign. It has 15 significant digits, except when these hold ten nines in a row; then it has
14, so a run of ten nines is left only when both hold one. -/
theorem u8_number (v : α) :
    insert.number v = pipeline.g15 v ∧
    (∀ w, Num.abs v = Num.abs w → Num.isSignNegative w = false →
      insert.number v = (if Num.isSignNegative v = true then "-" else "") ++ insert.number w) ∧
    (insert.number v = wkt.format_g v 15 ∨ (Rs.contains (wkt.format_g v 15) (Rs.pStr "9999999999") = true ∧ insert.number v = wkt.format_g v 14)) ∧
    (Rs.contains (insert.number v) (Rs.pStr "9999999999") = true ↔
      Rs.contains (wkt.format_g v 15) (Rs.pStr "9999999999") = true ∧ Rs.contains (wkt.format_g v 14) (Rs.pStr "9999999999") = true) := by
  refine ⟨rfl, fun w a hw => ?_, ?_, ?_⟩
  · unfold insert.number
    dsimp only
    rw [u8_sign v w a hw 15, u8_sign v w a hw 14]
    cases Num.isSignNegative v
    · simp
    · simp only [ite_true, u8_minus]
      split <;> rfl
  · unfold insert.number
    dsimp only
    split
    · next h => exact Or.inr ⟨h, rfl⟩
    · exact Or.inl rfl
  · unfold insert.number
    dsimp only
    split
    · next h => simp [h]
    · next h => simp [h]

/-- Over the reals: the text of the opposite of a number above zero is its text after a `-`. -/
theorem u8_number_opposite (v : ℝ) (h : 0 < v) : insert.number (-v) = "-" ++ insert.number v ∧ pipeline.g15 (-v) = "-" ++ pipeline.g15 v := by
  have k := (u8_number (-v)).2.1 v (abs_neg v) (by show decide (v < 0) = false; simp [h.le])
  rw [show Num.isSignNegative (-v) = true from by show decide (-v < 0) = true; simp [h]] at k
  exact ⟨k, k⟩

end ProjModel.U8Numbers
