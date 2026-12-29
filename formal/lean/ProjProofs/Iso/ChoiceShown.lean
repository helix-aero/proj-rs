import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.iso19111.alternatives.s03

/-! # `proj_iso`: comparing lists of candidates and pipelines -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- Comparing two lists gives the same answer in both orders. -/
theorem is_equivalent_to_symm (a b : Alternatives ℝ) : a.is_equivalent_to b = b.is_equivalent_to a := by
  have e : ∀ x y : ℝ, Num.eq x y ↔ x = y := fun _ _ => Iff.rfl
  have bq : ∀ x y : Bounds ℝ, Bounds.beq x y = true ↔ x = y := by
    intro x y
    obtain ⟨a1, a2, a3, a4⟩ := x
    obtain ⟨b1, b2, b3, b4⟩ := y
    simp [Bounds.beq, e, and_assoc]
  have key : ∀ x y : Alternatives ℝ, x.is_equivalent_to y = true → y.is_equivalent_to x = true := by
    intro x y h
    unfold Alternatives.is_equivalent_to at h ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at h ⊢
    obtain ⟨hs, h⟩ := h
    refine ⟨hs.symm, fun i hi => ?_⟩
    have hs' : x.items.size = y.items.size := by simpa using hs
    have hi' : i < (x.items.zip y.items).size := by
      simp at hi ⊢
      omega
    have := h i hi'
    rw [Array.getElem_zip] at this ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, bq, e] at this ⊢
    exact ⟨⟨⟨⟨this.1.1.1.1.symm, this.1.1.1.2.symm⟩, this.1.1.2.symm⟩, this.1.2.symm⟩, this.2.symm⟩
  exact Bool.eq_iff_iff.mpr ⟨key a b, key b a⟩

end ProjModel.Gen.iso19111.alternatives

namespace ProjModel.Gen.proj_iso

open LotC

/-- Comparing two pipelines gives the same answer in both orders, and one with alternatives never equals a single
one. -/
theorem pipeline_is_equivalent_to_spec (a b : IsoPipeline ℝ) :
    a.is_equivalent_to b = b.is_equivalent_to a ∧
      (a.is_equivalent_to b = true →
        ((∃ x y, a.route = .Alternatives x ∧ b.route = .Alternatives y) ∨
          (∃ x y, a.route = .Single x ∧ b.route = .Single y))) := by
  unfold IsoPipeline.is_equivalent_to
  cases ha : a.route <;> cases hb : b.route <;> dsimp only
  · exact ⟨by simp only [eq_comm], fun _ => Or.inr ⟨_, _, rfl, rfl⟩⟩
  · exact ⟨rfl, fun h => by cases h⟩
  · exact ⟨rfl, fun h => by cases h⟩
  · exact ⟨Gen.iso19111.alternatives.is_equivalent_to_symm _ _, fun _ => Or.inl ⟨_, _, rfl, rfl⟩⟩

end ProjModel.Gen.proj_iso
