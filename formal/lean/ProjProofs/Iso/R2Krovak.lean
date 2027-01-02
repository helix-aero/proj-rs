import ProjModel.Gen.iso19111.projstring.s06
import Mathlib.Tactic
import Lean.Elab.Tactic

/-! # `iso19111::projstring`: a pipeline that is a Krovak projection -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Krovak

open ProjModel Gen.iso19111 Gen.iso19111.projstring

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

private theorem r2k_mem {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → R2Ens (f i s) fun r => I r.value) : R2Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact r2i_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine r2i_bind (step i List.mem_cons_self s h0) ?_
    rintro (b | b) hb
    · exact r2i_pure hb
    · exact ih b hb fun i hi => step i (List.mem_cons_of_mem _ hi)

private theorem r2k_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → R2Ens (f i s) fun r => I r.value) : R2Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact r2k_mem l.toList f I s h0 fun i hi => step i (Array.mem_toList_iff.1 hi)

end ens

private def r2_split (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  match e.consumeMData with
  | .app (.app f x) q => some (f, x.consumeMData, q)
  | _ => none

open Lean Meta Elab Tactic in
local elab "r2_let" x:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, y, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE _ t v b _ := y | throwError "not a let"
  let rest ← withLocalDeclD x.getId t fun j => do
    withLocalDeclD h.getId (← mkEq j v) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let next ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 next v (← mkEqRefl v))
  let (_, m) ← next.mvarId!.introNP 2
  replaceMainGoal [m]

open Lean Meta Elab Tactic in
local elab "r2_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  replaceMainGoal [← g.change (mkApp2 f x.headBeta q) (checkDefEq := false)]

open Lean Meta Elab Tactic in
local elab "r2_jp" p:(ppSpace colGt term:max)? : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE n t v b _ := x | throwError "not a let"
  let given ← p.mapM fun s => do elabTermEnsuringType s (← mkArrow t (mkSort .zero))
  let all (j : Expr) : MetaM Expr := match given with
    | some p => return (mkApp p j).headBeta
    | none => forallTelescope t fun xs _ => do
      if xs.isEmpty then throwError "not a function"
      mkForallFVars xs (mkApp2 f (mkAppN j xs).headBeta q)
  let first ← mkFreshExprSyntheticOpaqueMVar (← all v)
  let rest ← withLocalDeclD n t fun j => do
    withLocalDeclD `keep (← all j) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let second ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 second v first)
  replaceMainGoal [first.mvarId!, second.mvarId!]

open Lean Meta Elab Tactic in
local elab "r2_match" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  match ← reduceMatcher? x with
  | .reduced z => replaceMainGoal [← g.change (mkApp2 f z.headBeta q) (checkDefEq := false)]
  | _ => throwError "stuck"

/-- The CRS `c` is the one of a single Krovak step of the pipeline, read as a PROJ string; `+axis=swu` is added when the step has no axis
of its own (the pipeline then ends by the swap to south and west). -/
def R2Step (tokens : Array (String × String)) (c : model.Crs α) : Prop :=
  ∃ step : Array (String × String), (∀ kv ∈ step, kv ∈ tokens ∧ kv.1 ≠ "step") ∧
    (token (α := α) step "proj" = "krovak" ∨ token (α := α) step "proj" = "mod_krovak") ∧
    (projected_from_proj_string step = .ok c ∨
      token (α := α) step "axis" = "" ∧ projected_from_proj_string (step.push ("axis", "swu")) = .ok c)

private theorem r2_krovak (tokens : Array (String × String)) :
    R2Ens (krovak_from_pipeline (α := α) tokens) fun r => ∀ c, r = some c → R2Step tokens c := by
  let good (st : Array (String × String)) : Prop := ∀ kv ∈ st, kv ∈ tokens ∧ kv.1 ≠ "step"
  let own (st : Array (String × String)) : Prop := token (α := α) st "proj" = "krovak" ∨ token (α := α) st "proj" = "mod_krovak"
  delta krovak_from_pipeline
  dsimp only
  have push : ∀ (a : Array (Array (String × String))) (x : Array (String × String)), (∀ st ∈ a, good st) → good x → ∀ st ∈ a.push x, good st := by
    intro a x ha hx st hst
    rcases Array.mem_push.1 hst with hst | rfl
    · exact ha st hst
    · exact hx
  have nil : good #[] := by intro kv hkv; simp at hkv
  refine r2i_bind (r2k_array tokens _ (fun s => (∀ st ∈ s.1, good st) ∧ ∀ st, s.2 = some st → good st) _ ⟨by simp, by simp⟩ ?_) ?_
  · rintro ⟨key, value⟩ hm ⟨steps, current⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    refine r2i_ite (fun hk => ?_) (fun hk => ?_)
    · cases current with
      | none => exact r2i_pure ⟨h1, by rintro st ⟨⟩; exact nil⟩
      | some c => exact r2i_pure ⟨push _ _ h1 (h2 c rfl), by rintro st ⟨⟩; exact nil⟩
    · cases current with
      | none => exact r2i_pure ⟨h1, h2⟩
      | some c =>
        refine r2i_pure ⟨h1, ?_⟩
        rintro st ⟨⟩ kv hkv
        rcases Array.mem_push.1 hkv with hkv | rfl
        · exact h2 c rfl kv hkv
        · exact ⟨hm, hk⟩
  · rintro ⟨steps, current⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    cases current
    case some c =>
      dsimp only
      have harr := push _ _ h1 (h2 c rfl)
      generalize steps.push c = arr at harr ⊢
      refine r2i_ite (fun _ => r2i_pure (by simp)) (fun _ => ?_)
      refine r2i_bind (r2k_array _ _ (fun s => (∀ r, s.1 = some r → r = none) ∧ ∀ st, s.2.1 = some st → good st ∧ own st) _ ⟨by simp, by simp⟩ ?_) ?_
      · rintro st hst ⟨o, p, b⟩ ⟨g1, g2⟩
        dsimp only at g1 g2 ⊢
        refine r2i_ite (fun _ => r2i_pure ⟨by simp, g2⟩) (fun _ => ?_)
        refine r2i_ite (fun _ => ?_) (fun _ => ?_)
        · exact r2i_ite (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩) (fun _ => r2i_pure ⟨by simp, g2⟩)
        · refine r2i_ite (fun hp => ?_) (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩)
          refine r2i_ite (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩) (fun _ => r2i_pure ⟨by simp, ?_⟩)
          rintro q ⟨⟩
          refine ⟨harr st hst, ?_⟩
          split at hp
          · exact .inl (by assumption)
          · exact .inr (by assumption)
          · cases hp
      · rintro ⟨o, p, b⟩ ⟨g1, g2⟩
        dsimp only at g1 g2 ⊢
        cases o with
        | some r => exact r2i_pure (by rw [g1 r rfl]; simp)
        | none =>
          cases p with
          | none => exact r2i_pure (by simp)
          | some q =>
            obtain ⟨k1, k2⟩ := g2 q rfl
            dsimp only
            refine r2i_ite (fun hb => ?_) (fun _ => ?_)
            · refine r2i_bind r2i_self ?_
              intro c hc
              refine r2i_pure ?_
              rintro d ⟨⟩
              exact ⟨q, k1, k2, .inr ⟨String.isEmpty_iff.1 hb.2, hc⟩⟩
            · refine r2i_bind r2i_self ?_
              intro c hc
              refine r2i_pure ?_
              rintro d ⟨⟩
              exact ⟨q, k1, k2, .inl hc⟩
    case none =>
      dsimp only
      have harr := h1
      refine r2i_ite (fun _ => r2i_pure (by simp)) (fun _ => ?_)
      refine r2i_bind (r2k_array _ _ (fun s => (∀ r, s.1 = some r → r = none) ∧ ∀ st, s.2.1 = some st → good st ∧ own st) _ ⟨by simp, by simp⟩ ?_) ?_
      · rintro st hst ⟨o, p, b⟩ ⟨g1, g2⟩
        dsimp only at g1 g2 ⊢
        refine r2i_ite (fun _ => r2i_pure ⟨by simp, g2⟩) (fun _ => ?_)
        refine r2i_ite (fun _ => ?_) (fun _ => ?_)
        · exact r2i_ite (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩) (fun _ => r2i_pure ⟨by simp, g2⟩)
        · refine r2i_ite (fun hp => ?_) (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩)
          refine r2i_ite (fun _ => r2i_pure ⟨by rintro r ⟨⟩; rfl, g2⟩) (fun _ => r2i_pure ⟨by simp, ?_⟩)
          rintro q ⟨⟩
          refine ⟨harr st hst, ?_⟩
          split at hp
          · exact .inl (by assumption)
          · exact .inr (by assumption)
          · cases hp
      · rintro ⟨o, p, b⟩ ⟨g1, g2⟩
        dsimp only at g1 g2 ⊢
        cases o with
        | some r => exact r2i_pure (by rw [g1 r rfl]; simp)
        | none =>
          cases p with
          | none => exact r2i_pure (by simp)
          | some q =>
            obtain ⟨k1, k2⟩ := g2 q rfl
            dsimp only
            refine r2i_ite (fun hb => ?_) (fun _ => ?_)
            · refine r2i_bind r2i_self ?_
              intro c hc
              refine r2i_pure ?_
              rintro d ⟨⟩
              exact ⟨q, k1, k2, .inr ⟨String.isEmpty_iff.1 hb.2, hc⟩⟩
            · refine r2i_bind r2i_self ?_
              intro c hc
              refine r2i_pure ?_
              rintro d ⟨⟩
              exact ⟨q, k1, k2, .inl hc⟩

/-- A pipeline read as a Krovak CRS: the CRS is the one of its only Krovak step, all of whose keys stand in the pipeline, with
`+axis=swu` when the pipeline swaps to south and west and the step has no axis. -/
theorem r2_krovak_from_pipeline (tokens : Array (String × String)) (c : model.Crs α)
    (h : krovak_from_pipeline (α := α) tokens = .ok (some c)) : R2Step tokens c := r2_krovak tokens _ h c rfl

end ProjModel.R2Krovak
