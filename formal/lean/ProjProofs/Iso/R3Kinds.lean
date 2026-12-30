import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s05

/-! # The kind of the object that a reader of WKT gives -/

set_option maxRecDepth 100000

namespace ProjModel.R3Kinds

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

/-- `P` holds of the result, if there is one. -/
def Yes {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

section
variable {ε β γ : Type} {P : β → Prop}

private theorem r3_pure {x : β} (h : P x) : Yes (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
private theorem r3_throw {e : ε} : Yes P (MonadExcept.throw e : Except ε β) := by rintro _ ⟨⟩
private theorem r3_throwBind {e : ε} {k : γ → Except ε β} : Yes P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
private theorem r3_bind {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, x = .ok r → Yes P (k r)) : Yes P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r rfl g e
private theorem r3_ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Yes P x) (hy : ¬p → Yes P y) :
    Yes P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
end

local macro "r3_go" : tactic => `(tactic| repeat' (first
  | with_reducible exact r3_throw
  | with_reducible exact r3_throwBind
  | (with_reducible apply r3_ite <;> intro _)
  | with_reducible apply r3_pure
  | (with_reducible apply r3_bind; intro _ _)
  | split))

/-- What is read from an engineering node is an engineering CRS; its datum may be missing only for LOCAL_CS, and is then the unknown one. -/
theorem r3_engineering (p q : WktParser ℝ) (n : WktNode) (o : WktObject ℝ) (h : p.build_engineering n = .ok (o, q)) :
    ∃ c, o = .Crs (.Engineering c) ∧ (n.child (α := ℝ) #["EDATUM", "ENGINEERINGDATUM", "LOCAL_DATUM"] = none →
      ci_eq (α := ℝ) n.value "LOCAL_CS" = true ∧ c.datum.identified.name = "Unknown engineering datum") := by
  revert h
  suffices g : Yes (fun r : WktObject ℝ × WktParser ℝ => ∃ c, r.1 = .Crs (.Engineering c) ∧
      (n.child (α := ℝ) #["EDATUM", "ENGINEERINGDATUM", "LOCAL_DATUM"] = none →
        ci_eq (α := ℝ) n.value "LOCAL_CS" = true ∧ c.datum.identified.name = "Unknown engineering datum")) (p.build_engineering n) from g _
  unfold WktParser.build_engineering
  dsimp only
  r3_go
  all_goals (
    refine ⟨_, rfl, fun h => ?_⟩
    first
      | exact ⟨by with_reducible assumption, rfl⟩
      | (exfalso; simp_all))

end ProjModel.R3Kinds
