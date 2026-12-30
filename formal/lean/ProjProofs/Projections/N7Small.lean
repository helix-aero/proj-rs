import ProjProofs.LemmasC
import ProjModel.Gen.projections.spilhaus.s00
import ProjModel.Gen.projections.models.grid_tiff.s00

/-! # `spilhaus::ell_int_5` and the metadata of a GDAL TIFF -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen

open LotC

/-- The elliptic integral of `spilhaus` is odd. -/
theorem n7_spilhaus_odd (t : ℝ) : projections.spilhaus.ell_int_5 (-t) = -projections.spilhaus.ell_int_5 t := by
  unfold projections.spilhaus.ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

theorem n7_keep {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : σ → Prop)
    (hf : ∀ a s t, P s → f a s = t → (match t with | .yield s' => P s' | .done s' => P s')) : ∀ s, P s → P (forIn (m := Id) l s f) := by
  induction l with
  | nil => intro s h; exact h
  | cons a l ih =>
    intro s h
    have h1 := hf a s _ h rfl
    rw [List.forIn_cons]
    cases e : f a s with
    | done s' => rw [e] at h1; exact h1
    | yield s' => rw [e] at h1; exact ih s' h1

/-- Whatever the text of the GDAL metadata says, there is one description, one unit, one scale and one offset per band: an item for a band
that the file does not have is left aside. -/
theorem n7_gdal_bands (entries : Array projections.models.grid_tiff.Entry) (bytes : Array ℤ) (samples : ℤ) (h : 0 ≤ samples) :
    let b := projections.models.grid_tiff.gdal_bands (α := ℝ) entries bytes samples
    (b.desc.size : ℤ) = samples ∧ (b.unit.size : ℤ) = samples ∧ (b.scale.size : ℤ) = samples ∧ (b.offset.size : ℤ) = samples := by
  suffices key : (fun b : projections.models.grid_tiff.Bands ℝ => (b.desc.size : ℤ) = samples ∧ (b.unit.size : ℤ) = samples ∧ (b.scale.size : ℤ) = samples ∧
      (b.offset.size : ℤ) = samples) (projections.models.grid_tiff.gdal_bands (α := ℝ) entries bytes samples) from key
  unfold projections.models.grid_tiff.gdal_bands
  simp only [id_run, id_pure, id_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  refine n7_keep _ _ (fun (s : projections.models.grid_tiff.Bands ℝ × String) => (s.1.desc.size : ℤ) = samples ∧ (s.1.unit.size : ℤ) = samples ∧
    (s.1.scale.size : ℤ) = samples ∧ (s.1.offset.size : ℤ) = samples) ?_ _ ?_
  · rintro a ⟨s, rest⟩ t hs e
    simp only at e hs
    repeat' split at e
    all_goals (subst e; simpa using hs)
  · simp [h]

end ProjModel.Gen
