import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s02

/-! # `defmodel`: what opening a model guarantees -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

/-- An opened model keeps the master file, takes `es = 1 - (b/a)²`, and on a projected CRS only ever adds offsets in the
CRS units: the degree unit and the geocentric method are refused there. -/
theorem new_ok (model : MasterFile ℝ) (provider : GridProvider ℝ) (a b : ℝ) (e : Evaluator ℝ)
    (h : Evaluator.new model provider a b = .ok e) :
    e.model = model ∧ e.es = 1 - (b * b) / (a * a) ∧ e.a = a ∧ e.b = b ∧
    (e.geographic = false → e.addition = true ∧ e.horizontal_degree = false) := by
  unfold Evaluator.new at h
  simp only [] at h
  split_ifs at h with h1 h2
  all_goals try (simp only [eval_error, except_bind_error, except_pure, pure_bind, reduceCtorEq] at h; done)
  all_goals try (cases h; done)
  obtain ⟨st, hl, h⟩ := bind_eq_ok h
  have h0 : st.1 = none := by
    refine array_inv_e _ _ _ _ (fun _ s => s.1 = none) (fun s => s.1 = none) rfl (fun _ hs => hs) ?_ hl
    intro i hi s t _ hf
    split_ifs at hf with c1 c2
    · cases hf
    · cases hf; rfl
    · obtain ⟨g, -, hf⟩ := bind_eq_ok hf
      cases hf; rfl
  simp only [h0, except_pure, Except.ok.injEq] at h
  subst h
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · simp only [num_sub, num_mul, num_div]; norm_num
  · intro hg
    simp only [] at hg
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact h2 ⟨by simp [hg], hc⟩
    · by_contra hc
      exact h1 ⟨by simp [hg], by simpa using hc⟩

end ProjModel.Gen.projections.models.defmodel
