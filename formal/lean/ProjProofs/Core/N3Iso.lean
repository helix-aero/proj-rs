import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.proj_iso.s17
import ProjModel.Gen.crs.s15

/-! # `proj_iso`: the pair made of two datums, and what a pair answers -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N3Iso
open ProjModel ProjModel.Gen.proj_iso ProjModel.Gen.iso19111 LotC

variable {α : Type} [Num α]

/-- `null_offset_pipeline`: the pair goes from the source to the target the null operation was found for, both horizontal, and in no
other order; it runs the very text it reports, which is that of the null operation, or the same between two steps that set the years. -/
theorem n3_null_offset (a b : String) (e : Option α × Option α) (p : IsoPipeline α) (h : null_offset_pipeline a b e = some p) :
    ∃ choice hs ht op r, (select.same_datum_noop (α := α) a b).toOption = some choice ∧
      horizontal_part choice.source = some hs ∧ is_horizontal hs = true ∧ horizontal_part choice.target = some ht ∧ is_horizontal ht = true ∧
      p.source = Side.of hs ∧ p.target = Side.of ht ∧ p.chosen = factory.with_epochs choice.operation e.1 e.2 ∧
      p.reported = some r ∧ r.operation = p.chosen ∧ p.route = .Single op ∧ (Gen.engine.Operation.create r.definition).toOption = some op ∧
      (r.definition = choice.definition ∨ ∃ y, r.definition = with_epoch_steps (α := α) choice.definition y) := by
  unfold null_offset_pipeline at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at h
  obtain ⟨choice, h1, hs, ⟨h2, h3⟩, ht, ⟨h4, h5⟩, op, h6, h7⟩ := h
  cases h7
  refine ⟨choice, hs, ht, op, _, h1, h2, h3, h4, h5, rfl, rfl, rfl, rfl, rfl, rfl, h6, ?_⟩
  dsimp only
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- `saves_horizontal_coordinates`: the longitude and the latitude are saved around the operation only when its horizontal part is a
transformation, when a last operation follows, and when the first starts from a geographic CRS and the last ends on one. -/
theorem n3_saves_horizontal (p : model.ProjBased α) (h : transform_export.saves_horizontal_coordinates p = true) :
    ∃ t l s g s' g', p.horizontal = .Transformation t ∧ p.last = some l ∧ t.source_crs = some s ∧ bound_ops.operation_target l = some g ∧
      transform_export.extract_geographic s = some s' ∧ transform_export.extract_geographic g = some g' := by
  unfold transform_export.saves_horizontal_coordinates at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  unfold transform_export.saves_horizontal_coordinates.once at h
  simp only [id_run, id_pure, id_bind] at h
  split at h
  · rename_i t ht
    split at h
    · rename_i l hl
      split at h
      · rename_i s g e
        simp only [Prod.mk.injEq] at e
        split at h
        · rename_i s' g' e'
          simp only [Prod.mk.injEq] at e'
          exact ⟨t, l, s, g, s', g', ht, hl, e.1, e.2, e'.1, e'.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

end ProjModel.N3Iso
