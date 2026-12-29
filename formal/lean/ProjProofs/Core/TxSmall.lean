import ProjProofs.Reals
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s00

/-! # Small functions of `dms` and of the creation errors -/

namespace ProjModel.TxSmall

open ProjModel

/-- `c_int` is the cast to a C `int`: the whole part, toward zero, when it holds in 32 bits, and the least `int`
for every other value. -/
theorem tx_c_int_exact (value : ℝ) :
    Gen.dms.c_int (α := ℝ) value
      = if -2 ^ 31 ≤ Num.toInt value ∧ Num.toInt value ≤ 2 ^ 31 - 1 then Num.toInt value else -2 ^ 31 := by
  have h1 : (Num.trunc value : ℝ) = ((Num.toInt value : ℤ) : ℝ) := by
    change (if 0 ≤ value then (⌊value⌋ : ℝ) else (⌈value⌉ : ℝ)) = ((if 0 ≤ value then ⌊value⌋ else ⌈value⌉ : ℤ) : ℝ)
    split <;> rfl
  have h2 : ∀ i : ℤ, Num.toInt (i : ℝ) = i := by
    intro i
    change (if 0 ≤ (i : ℝ) then ⌊(i : ℝ)⌋ else ⌈(i : ℝ)⌉) = i
    split <;> simp
  unfold Gen.dms.c_int
  dsimp only
  rw [h1]
  generalize Num.toInt value = i
  have h3 : ((-2147483648.0 : ℝ) ≤ (i : ℝ)) ↔ -2 ^ 31 ≤ i := by
    rw [show (-2147483648.0 : ℝ) = ((-2 ^ 31 : ℤ) : ℝ) by norm_num]; exact Int.cast_le
  have h4 : ((i : ℝ) ≤ (2147483647.0 : ℝ)) ↔ i ≤ 2 ^ 31 - 1 := by
    rw [show (2147483647.0 : ℝ) = ((2 ^ 31 - 1 : ℤ) : ℝ) by norm_num]; exact Int.cast_le
  by_cases h : -2 ^ 31 ≤ i ∧ i ≤ 2 ^ 31 - 1
  · rw [ite_eq_left h, ite_eq_left (by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨h3.2 h.1, h4.2 h.2⟩)]
    unfold Rs.satInt
    rw [h2]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact fun k => h ⟨h3.1 k.1, h4.1 k.2⟩)]

/-- What `cut` keeps: the first `room` bytes, or the whole text when it holds. -/
theorem tx_cut_prefix (text : String) (room : ℕ) :
    (Gen.dms.cut (α := ℝ) text room).toList = (Rs.bytes text).toList.take room := by
  unfold Gen.dms.cut Rs.slice
  simp

/-- The errors that say a file is missing are the unbuilt grid and the code of PROJ for a file not found: no other
code is taken for one. -/
theorem tx_missing_file_iff (e : Gen.engine.CreateError) :
    Gen.engine.CreateError.is_missing_file (α := ℝ) e = true
      ↔ e = .Unsupported "grid" ∨ ∃ text, e = Gen.engine.CreateError.file (α := ℝ) text := by
  unfold Gen.engine.CreateError.is_missing_file Gen.engine.CreateError.file Gen.engine.CreateError.rejected
  cases e <;> simp

/-- A missing argument and an illegal value are never taken for a missing file. -/
theorem tx_not_missing_file (text : String) :
    Gen.engine.CreateError.is_missing_file (α := ℝ) (Gen.engine.CreateError.missing (α := ℝ) text) = false
      ∧ Gen.engine.CreateError.is_missing_file (α := ℝ) (Gen.engine.CreateError.illegal (α := ℝ) text) = false :=
  ⟨rfl, rfl⟩

end ProjModel.TxSmall
