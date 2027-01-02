import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s13

/-! # `defmodel::build`: the models that are accepted -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

theorem n7_err {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

theorem n7_go_e {ε β : Type} {c : Prop} [Decidable c] {x y : Except ε β} {r : β} {e : ε} (h : (if c then x else y) = .ok r) (hx : x = .error e) : ¬ c ∧ y = .ok r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- A deformation model is used only when its file is named and there, is at most 10 MiB of UTF-8, reads as a master file of the right type
in version 1.0, and each of its components moves nothing or keeps its grid in a GeoTIFF; the step then has the axes of the evaluator
of that file and the ellipsoid of the frame. -/
theorem n7_build (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ) (h : build params frame = .ok step) :
    ∃ file bytes text master ev, Gen.engine.Params.text (α := ℝ) params "model" = some file ∧ file ≠ "" ∧
      read_resource (α := ℝ) file = .ok bytes ∧ (bytes.size : ℤ) ≤ 10485760 ∧ Rs.fromUtf8 bytes = .ok text ∧
      MasterFile.parse (α := ℝ) text = .ok master ∧ master.file_type = "deformation_model_master_file" ∧ master.format_version = "1.0" ∧
      (∀ c ∈ master.components, c.displacement = .None ∨ c.spatial_model.model_type = "GeoTIFF") ∧
      step = Model.toStep ⟨ev.geographic, Gen.ellipsoid.Ellipsoid.a' frame.earth, Gen.ellipsoid.Ellipsoid.es' frame.earth, ev⟩ := by
  unfold build at h
  cases hf : (Gen.engine.Params.text (α := ℝ) params "model").filter (fun (file : String) => !file.isEmpty) with
  | none => rw [hf] at h; cases h
  | some file =>
    rw [hf] at h
    obtain ⟨f1, f2⟩ := Option.filter_eq_some_iff.mp hf
    obtain ⟨bytes, h1, h⟩ := bind_eq_ok h
    obtain ⟨h2, h⟩ := n7_go_e h rfl
    obtain ⟨text, h3, h⟩ := bind_eq_ok h
    obtain ⟨master, h4, h⟩ := bind_eq_ok h
    obtain ⟨h5, h⟩ := n7_go_e h rfl
    obtain ⟨h6, h⟩ := n7_go_e h rfl
    obtain ⟨ev, h7, h⟩ := bind_eq_ok h
    cases h
    simp only [not_or, not_not] at h5
    refine ⟨file, bytes, text, master, ev, f1, by simpa using f2, n7_err h1, by simpa using h2, n7_err h3, n7_err h4, h5.1, h5.2, ?_, rfl⟩
    intro c hc
    by_contra k
    push Not at k
    exact h6 (by rw [Array.any_eq_true']; exact ⟨c, hc, by simp [k.1, k.2]⟩)

end ProjModel.Gen.projections.models.defmodel
