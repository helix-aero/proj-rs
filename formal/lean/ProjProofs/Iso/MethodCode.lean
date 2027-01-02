import ProjProofs.Reals
import ProjModel.Gen.iso19111.model.s02

/-! # The EPSG code of an operation method, by its identifier or by its name -/

namespace ProjModel.MethodCode

open ProjModel Gen.iso19111.model Gen.iso19111

variable {α : Type} [Num α]

attribute [local irreducible] parammap.method_code_by_name

/-- An identifier wins over the name; without one the name gives the code. -/
theorem epsg_text_cases (m : OperationMethod α) :
    (m.code ≠ "" → m.epsg_text = m.code) ∧ (m.code = "" → m.epsg_text = parammap.method_code_by_name (α := α) m.name) := by
  unfold OperationMethod.epsg_text
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by simpa using h)]
  · rw [ite_eq_left (by simp [h])]

/-- Two methods of one name, one with its EPSG identifier and one without, have one number when the table of names knows the
identifier. -/
theorem epsg_number_by_name (m : OperationMethod α) (n : Int) (h0 : n ≠ 0)
    (k : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (parammap.method_code_by_name (α := α) m.name)).toOption = some n) :
    (m.code_space ≠ "EPSG" → m.epsg_number = n) ∧
      (m.code_space = "EPSG" → (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) m.code).toOption = some n → m.epsg_number = n) := by
  unfold OperationMethod.epsg_number
  simp only [Id.run, k]
  refine ⟨fun h => ?_, fun h e => ?_⟩
  · simp only [ite_eq_right h]; rfl
  · simp only [ite_eq_left h, e, Option.getD_some, ne_eq, h0, not_false_eq_true, ite_true]; rfl

end ProjModel.MethodCode
