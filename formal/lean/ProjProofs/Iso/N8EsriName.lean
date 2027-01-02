import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.esri_parammap.s02

/-! # The ESRI name of a method -/

namespace ProjModel.N8EsriName

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- Every ESRI choice: the parameters written are those of a row of the table, and unless the method is one of the few that
have two ESRI names, the name is the one of the row found for the method. -/
theorem n8_esri_method (c : model.Conversion α) (name : String) (code : ℤ) (target : Option String) (x : esri_parammap.EsriChoice)
    (h : esri_parammap.esri_method c name code target = some x) :
    ∃ row, esri_parammap.first_mapping (α := α) name code = some row ∧
      (row.epsg_code ∉ [1028, 1029, 9807, 9812, 9815, 9810, 9829, 9834, 9835] → x = ⟨row.esri_name, row.params⟩) ∧
      (row.epsg_code ∉ [1028, 1029, 9807, 9812, 9815] → x.params = row.params) := by
  unfold esri_parammap.esri_method at h
  obtain ⟨row, h1, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨row, h1, ?_⟩
  clear h1
  extract_lets mapping has ups choice at h
  have h := Option.some.inj h
  clear_value has
  rw [← h]
  clear h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    simp only [choice]
    split
    all_goals first | (exfalso; first | exact g1 ‹_› | exact g2 ‹_› | exact g3 ‹_› | exact g4 ‹_› | exact g5 ‹_› | exact g6 ‹_› | exact g7 ‹_› | exact g8 ‹_› | exact g9 ‹_›) | rfl
  · rintro ⟨g1, g2, g3, g4, g5⟩
    simp only [choice]
    split
    all_goals first | (exfalso; first | exact g1 ‹_› | exact g2 ‹_› | exact g3 ‹_› | exact g4 ‹_› | exact g5 ‹_›) | rfl

end ProjModel.N8EsriName
