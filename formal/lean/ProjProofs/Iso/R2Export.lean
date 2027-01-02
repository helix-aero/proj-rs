import ProjModel.Gen.iso19111.conversion_export.s10
import Mathlib.Tactic

/-! # `iso19111::conversion_export`: which conversions have steps of their own -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Export

open ProjModel Gen.iso19111 Gen.iso19111.conversion_export Gen.iso19111.pipeline

variable {α : Type} [Num α]

private def R2Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem r2i_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : R2Ens x P)
    (hk : ∀ a, P a → R2Ens (k a) Q) : R2Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem r2i_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, R2Ens (k a) Q) :
    R2Ens (x >>= k) Q := r2i_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem r2i_pure {a : β} {Q : β → Prop} (h : Q a) : R2Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem r2i_throw {e : ε} {Q : β → Prop} : R2Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem r2i_let {A : Type} {B : A} {F : A → Except ε β} {Q : β → Prop} (P : A → Prop) (hB : P B) (h : ∀ j, P j → R2Ens (F j) Q) :
    R2Ens (let j := B; F j) Q := h B hB

private theorem r2i_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : R2Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem r2i_self {x : Except ε β} : R2Ens x fun r => x = .ok r := fun _ h => h

private theorem r2i_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → R2Ens a Q) (hb : ¬c → R2Ens b Q) :
    R2Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

end ens

/-- The methods that are not projections: affine and similarity, axis order and sign, units and offsets of heights, geocentric. -/
def r2_own_codes : List String := ["9621", "9624", "1068", "1104", "9843", "9844", "9616", "1046", "9602", "1069"]

/-- The conversion `c` is one of these methods, by its EPSG code or by the name of the 3D affine one. -/
def R2Own (c : model.Conversion α) : Prop :=
  c.method'.epsg_text ∈ r2_own_codes ∨ c.method'.name' = transform_export.METHOD_AFFINE_3D (α := α)

/-- Every answer: `true` exactly for the methods that have steps of their own; else the formatter is given back untouched. -/
theorem r2_export_body (c : model.Conversion α) (source target : Option (model.Crs α)) (f g : PipelineFormatter) (b : Bool)
    (h : export_body c source target f = .ok (b, g)) : (b = true ↔ R2Own c) ∧ (b = false → g = f) := by
  revert h
  suffices hh : R2Ens (export_body c source target f) fun r => (r.1 = true ↔ R2Own c) ∧ (r.1 = false → r.2 = f) from fun h => hh _ h
  delta export_body
  unfold R2Own
  generalize c.method'.epsg_text = e
  dsimp only
  have yes : ∀ g : PipelineFormatter, e ∈ r2_own_codes → R2Ens (ε := model.FactoryError) (pure (true, g))
      fun r => (r.1 = true ↔ e ∈ r2_own_codes ∨ c.method'.name' = transform_export.METHOD_AFFINE_3D (α := α)) ∧ (r.1 = false → r.2 = f) :=
    fun g he => r2i_pure ⟨⟨fun _ => .inl he, fun _ => rfl⟩, fun k => by cases k⟩
  split
  all_goals first
    | exact yes _ (by simp [r2_own_codes])
    | (refine r2i_any fun _ => ?_; exact yes _ (by simp [r2_own_codes]))
    | skip
  refine r2i_ite (fun hn => ?_) (fun hn => ?_)
  · exact r2i_pure ⟨⟨fun _ => .inr hn, fun _ => rfl⟩, fun k => by cases k⟩
  · refine r2i_pure ⟨⟨fun k => (by cases k), fun k => ?_⟩, fun _ => rfl⟩
    rcases k with k | k
    · simp only [r2_own_codes, List.mem_cons, List.not_mem_nil, or_false] at k
      simp_all
    · exact absurd k hn

/-- A projection is never refused here: it is left to the caller, nothing written. -/
theorem r2_export_body_projection (c : model.Conversion α) (source target : Option (model.Crs α)) (f : PipelineFormatter)
    (h : ¬ R2Own c) : export_body c source target f = .ok (false, f) := by
  unfold R2Own at h
  delta export_body
  generalize c.method'.epsg_text = e at h ⊢
  dsimp only
  split
  all_goals first
    | (refine absurd (.inl ?_) h; simp [r2_own_codes]; done)
    | skip
  rw [ite_eq_right fun k => h (.inr k)]
  rfl

/-- A change of vertical unit (EPSG:1104) needs two vertical CRSs. -/
theorem r2_export_body_vertical (c : model.Conversion α) (source target : Option (model.Crs α)) (f : PipelineFormatter)
    (r : Bool × PipelineFormatter) (hc : c.method'.epsg_text = "1104") (h : export_body c source target f = .ok r) :
    ∃ s t, source = some (.Vertical s) ∧ target = some (.Vertical t) := by
  revert h
  delta export_body
  rw [hc]
  dsimp only
  intro h
  have : ∃ x, vertical_unit_factor source target = .ok x := by
    cases hx : vertical_unit_factor source target with
    | ok x => exact ⟨x, rfl⟩
    | error e => rw [hx] at h; cases h
  obtain ⟨x, hx⟩ := this
  unfold vertical_unit_factor at hx
  revert hx
  split
  · rename_i s t hq
    intro _
    exact ⟨s, t, congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  · intro hx; cases hx

end ProjModel.R2Export
