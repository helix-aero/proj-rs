import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.model.s03
import Mathlib.Tactic

/-! # The axes of a PROJJSON system, and the PROJ text kept in a WKT1 -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Axes

open ProjModel Gen.iso19111 Gen.iso19111.json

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

private theorem r2i_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (d : List ι) (s : σ)
    (h0 : I d s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I (d ++ l)) := by
  induction l generalizing s d with
  | nil => simpa using r2i_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine r2i_bind (step i List.mem_cons_self d s h0) ?_
    rintro _ ⟨t, rfl, ht⟩
    have := ih (d ++ [i]) t ht fun j hj => step j (List.mem_cons_of_mem _ hj)
    simpa using this

private theorem r2i_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (s : σ)
    (h0 : I [] s) (step : ∀ i ∈ l, ∀ d s, I d s → R2Ens (f i s) fun r => ∃ t, r = .yield t ∧ I (d ++ [i]) t) :
    R2Ens (forIn l s f) (I l.toList) := by
  rw [← Array.forIn_toList]
  exact r2i_list l.toList f I [] s h0 fun i hi => step i (Array.mem_toList_iff.1 hi)

private theorem r2i_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → R2Ens a Q) (hb : ¬c → R2Ens b Q) :
    R2Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

end ens

private theorem r2_suffix (w p r : String) (h : Rs.stripSuffix w (Rs.pStr p) = some r) : r ++ p = w := by
  unfold Rs.stripSuffix at h
  obtain ⟨k, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have hk := List.mem_range.1 (List.mem_of_find?_eq_some h1)
  have h2 := List.find?_some h1
  unfold Rs.pStr at h2
  split at h2
  · rename_i hp
    have hl : p.length = w.length - k := by simpa using h2
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
    have e := congrArg List.length ht
    rw [List.length_append, List.length_drop, String.length_toList, String.length_toList] at e
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this, List.append_nil] at ht
    apply String.toList_inj.1
    rw [String.toList_append, String.toList_ofList, ht, List.take_append_drop]
  · simp at h2

/-- The PROJ text a WKT1 keeps for a projected CRS is, with ` +type=crs` put back, the text of the web Mercator, or the PROJ string of a
geostationary satellite of sweep axis x; the other CRSs keep none. -/
theorem r2_wkt1_extension (c : model.ProjectedCRS α) (t : String) (h : c.wkt1_extension_proj4 = some t) :
    c.pseudo_mercator_proj = some (t ++ " +type=crs") ∨
    (c.pseudo_mercator_proj = none ∧ c.deriving_conversion.method'.name' = "Geostationary Satellite (Sweep X)" ∧
      c.export_to_proj_string = .ok (t ++ " +type=crs")) := by
  unfold model.ProjectedCRS.wkt1_extension_proj4 at h
  dsimp only at h
  cases hp : c.pseudo_mercator_proj with
  | some text =>
    rw [hp] at h
    replace h : Rs.stripSuffix text (Rs.pStr " +type=crs") = some t := by simpa using h
    exact .inl (by rw [r2_suffix _ _ _ h])
  | none =>
    rw [hp] at h
    dsimp only at h
    split at h
    · rename_i hn
      refine .inr ⟨rfl, hn, ?_⟩
      unfold model.ProjectedCRS.export_to_proj_string
      cases he : c.export_with default with
      | error e => rw [he] at h; cases h
      | ok text =>
        rw [he] at h
        replace h : Rs.stripSuffix text (Rs.pStr " +type=crs") = some t := by simpa [Except.toOption] using h
        rw [r2_suffix _ _ _ h]
    · cases h

end ProjModel.R2Axes
